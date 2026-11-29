// Compare two recursive turn orders using exact integer arithmetic.
// go run compare.go -players 4 -turns 1000 -p 1/10 -csv > moves.csv
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math/big"
	"os"
)

type schedule struct {
	n         int
	factorial []int
	full      bool
}

// Cap factorials at the largest requested turn index plus one.
// No index in this run can distinguish a larger radix.
func makeSchedule(n, limit int, full bool) schedule {
	s := schedule{n: n, full: full}
	if !full {
		return s
	}
	s.factorial = make([]int, n+1)
	s.factorial[0] = 1
	for i := 1; i <= n; i++ {
		v := s.factorial[i-1]
		if v > limit/i {
			s.factorial[i] = limit
		} else {
			s.factorial[i] = v * i
		}
	}
	return s
}

// Image of letter a in lexicographic permutation rank r.
// Leading fixed positions can be skipped when the rank is small.
func (s schedule) image(r, a int) int {
	if r == 0 {
		return a
	}
	start := 0
	for start < s.n-1 && s.factorial[s.n-1-start] > r {
		if a == start {
			return a
		}
		start++
	}
	pool := make([]int, s.n-start)
	for i := range pool {
		pool[i] = i + start
	}
	for pos := start; ; pos++ {
		f := s.factorial[s.n-1-pos]
		j := r / f
		r %= f
		if pos == a {
			return pool[j]
		}
		pool = append(pool[:j], pool[j+1:]...)
	}
}
func (s schedule) player(t int) int {
	a := t % s.n
	t /= s.n
	for t > 0 {
		if s.full {
			b := s.factorial[s.n]
			a = s.image(t%b, a)
			t /= b
		} else {
			d := t % s.n
			if a >= s.n-d {
				a -= s.n - d
			} else {
				a += d
			}
			t /= s.n
		}
	}
	return a
}
func pct(num, den *big.Int) *big.Rat {
	if den.Sign() == 0 {
		return nil
	}
	r := new(big.Rat).SetFrac(num, den)
	return r.Mul(r, big.NewRat(100, 1))
}

func format(v *big.Rat) string {
	if v == nil {
		return "NA"
	}
	return new(big.Float).SetPrec(128).SetRat(v).Text('g', 6)
}

func difference(x, y *big.Rat) string {
	if x == nil || y == nil {
		return "NA"
	}
	d := new(big.Rat).Sub(x, y)
	value := format(d)
	if d.Sign() > 0 {
		return "+" + value
	}
	return value
}

type game struct {
	s       schedule
	credits []big.Int
}

func (g *game) add(t int, credit, den *big.Int) int {
	w := g.s.player(t)
	for i := range g.credits {
		g.credits[i].Mul(&g.credits[i], den)
	}
	g.credits[w].Add(&g.credits[w], credit)
	return w
}
func (g *game) stats(rem *big.Int) (current, lower, upper *big.Rat) {
	lo, hi := &g.credits[0], &g.credits[0]
	for i := range g.credits {
		v := &g.credits[i]
		if v.Cmp(lo) < 0 {
			lo = v
		}
		if v.Cmp(hi) > 0 {
			hi = v
		}
	}
	gap := new(big.Int).Sub(hi, lo)
	lb := new(big.Int).Sub(gap, rem)
	if lb.Sign() < 0 {
		lb.SetInt64(0)
	}
	return pct(gap, lo), pct(lb, new(big.Int).Add(lo, rem)), pct(new(big.Int).Add(gap, rem), lo)
}
func main() {
	n := flag.Int("players", 3, "number of players")
	turns := flag.Int("turns", 512, "number of moves")
	prob := flag.String("p", "0.1", "common success probability")
	csv := flag.Bool("csv", false, "print both players (zero-based) and relative advantages at every move")
	table := flag.Bool("table", false, "print an aligned per-move comparison")
	flag.Parse()
	if *table && *csv {
		fmt.Fprintln(os.Stderr, "Choose either -table or -csv.")
		os.Exit(2)
	}
	p, ok := new(big.Rat).SetString(*prob)
	if !ok || p.Sign() <= 0 || p.Cmp(big.NewRat(1, 1)) >= 0 || *n < 2 || *turns < 1 || *n == int(^uint(0)>>1) {
		fmt.Fprintln(os.Stderr, "Require players >= 2, turns >= 1 and 0 < p < 1.")
		os.Exit(2)
	}
	games := []game{{makeSchedule(*n, *turns, true), make([]big.Int, *n)}, {makeSchedule(*n, *turns, false), make([]big.Int, *n)}}
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	if *csv {
		fmt.Fprintln(out, "move,permutation_player,digit_sum_player,permutation_advantage_pct,digit_sum_advantage_pct,difference_pp")
	} else if *table {
		fmt.Fprintf(out, "%8s  %11s  %10s  %15s  %15s  %15s\n", "Move", "Perm player", "Sum player", "Permutation %", "Digit sum %", "Difference pp")
	}
	rem := big.NewInt(1)
	miss := new(big.Int).Sub(p.Denom(), p.Num())
	credit := new(big.Int)
	for t := 0; t < *turns; t++ {
		credit.Mul(rem, p.Num())
		rem.Mul(rem, miss)
		a := games[0].add(t, credit, p.Denom())
		b := games[1].add(t, credit, p.Denom())
		if *csv || *table {
			x, _, _ := games[0].stats(rem)
			y, _, _ := games[1].stats(rem)
			row := "%8d  %11d  %10d  %15s  %15s  %15s\n"
			if *csv {
				row = "%d,%d,%d,%s,%s,%s\n"
			}
			fmt.Fprintf(out, row, t+1, a, b, format(x), format(y), difference(x, y))
		}
	}
	if !*csv && !*table {
		var cutoff [2]*big.Rat
		for i, g := range games {
			c, l, u := g.stats(rem)
			cutoff[i] = c
			fmt.Fprintf(out, "%s: cutoff %s%%; eventual bounds [%s, %s]%% (rounded)\n", []string{"All permutations", "Digit sum"}[i], format(c), format(l), format(u))
		}
		fmt.Fprintf(out, "Cutoff difference (permutation minus digit sum): %s pp\n", difference(cutoff[0], cutoff[1]))
	}
}
