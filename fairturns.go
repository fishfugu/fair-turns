// fairturns generates greedy first-success schedules. Ties go to the lowest ID.
package main

import (
	"flag"
	"fmt"
	"math/big"
	"os"
	"strings"
	"text/tabwriter"
)

type moments struct {
	history [][]int
	// rows[d][i] is the unsigned binomial moment of order d for player i.
	rows [][]big.Int
}

func newMoments(n int) *moments {
	return &moments{history: make([][]int, n), rows: [][]big.Int{make([]big.Int, n)}}
}
func coeff(t, d int) *big.Int { return new(big.Int).Binomial(int64(t), int64(d)) }
func (m *moments) ensure(d int) {
	for len(m.rows) <= d {
		j := len(m.rows)
		row := make([]big.Int, len(m.history))
		for i, ts := range m.history {
			for _, t := range ts {
				row[i].Add(&row[i], coeff(t, j))
			}
		}
		m.rows = append(m.rows, row)
	}
}
func (m *moments) less(i, j int) bool {
	if len(m.history[i])+len(m.history[j]) == 0 {
		return i < j
	}
	for d := 0; ; d++ {
		m.ensure(d)
		r := m.rows[d]
		c := r[i].Cmp(&r[j])
		if c != 0 {
			return (c < 0) == (d%2 == 0)
		}
	}
}
func (m *moments) add(i, t int) {
	m.history[i] = append(m.history[i], t)
	for d, r := range m.rows {
		r[i].Add(&r[i], coeff(t, d))
	}
}
func limit(n, length int) []int {
	m := newMoments(n)
	s := make([]int, length)
	for t := range s {
		w := 0
		for i := 1; i < n; i++ {
			if m.less(i, w) {
				w = i
			}
		}
		s[t] = w
		m.add(w, t)
	}
	return s
}
func fixed(p []*big.Rat, length int) ([]int, []big.Rat, *big.Rat) {
	scores := make([]big.Rat, len(p))
	rem := big.NewRat(1, 1)
	s := make([]int, length)
	for t := range s {
		w := 0
		for i := 1; i < len(p); i++ {
			if scores[i].Cmp(&scores[w]) < 0 {
				w = i
			}
		}
		s[t] = w
		credit := new(big.Rat).Mul(rem, p[w])
		scores[w].Add(&scores[w], credit)
		rem.Sub(rem, credit)
	}
	return s, scores, rem
}

// Find the longest suffix with at least four whole copies; prefer shorter periods on ties.
func candidate(s []int) (int, int) {
	best, period := len(s), 0
	for p := 1; p <= len(s)/4; p++ {
		j := len(s) - 1
		for j >= p && s[j] == s[j-p] {
			j--
		}
		start := j + 1 - p
		if len(s)-start >= 4*p && start < best {
			best, period = start, p
		}
	}
	return best, period
}

// At a fixed phase, moment d after k whole cycles is a polynomial in k
// of degree <= d+1. Its Newton coefficients are its forward differences.
// Nonnegative coefficients and a positive constant prove positivity for every k>=0.
func positive(v []big.Int) (zero, strict bool) {
	zero = true
	strict = v[0].Sign() > 0
	for len(v) > 0 {
		sign := v[0].Sign()
		if sign != 0 {
			zero = false
		}
		if sign < 0 {
			strict = false
		}
		for i := 0; i+1 < len(v); i++ {
			v[i].Sub(&v[i+1], &v[i])
		}
		v = v[:len(v)-1]
	}
	return
}
func certify(s []int, n, start, p, depth int) bool {
	block := s[start : start+p]
	// For each phase resolve every comparison at its first nonzero moment.
	resolved := make([][]bool, p)
	left := p * (n - 1)
	for phase, w := range block {
		resolved[phase] = make([]bool, n)
		resolved[phase][w] = true
	}
	for d := 0; d <= depth && left > 0; d++ {
		totals := make([]big.Int, n)
		for t, i := range s[:start] {
			totals[i].Add(&totals[i], coeff(t, d))
		}
		// states[k] is the moment vector after k cycles, advanced one
		// phase at a time as we check the decisions inside the cycle.
		states := make([][]big.Int, d+2)
		for k := range states {
			states[k] = make([]big.Int, n)
			for i := range totals {
				states[k][i].Set(&totals[i])
			}
			if k+1 < len(states) {
				for phase, i := range block {
					totals[i].Add(&totals[i], coeff(start+k*p+phase, d))
				}
			}
		}
		for phase, w := range block {
			for i, done := range resolved[phase] {
				if done {
					continue
				}
				v := make([]big.Int, len(states))
				for k, r := range states {
					v[k].Sub(&r[i], &r[w])
					if d%2 == 1 {
						v[k].Neg(&v[k])
					}
				}
				zero, strict := positive(v)
				if zero {
					continue
				}
				if !strict {
					return false
				}
				resolved[phase][i] = true
				left--
			}
			for k, r := range states {
				r[w].Add(&r[w], coeff(start+k*p+phase, d))
			}
		}
	}
	return left == 0
}
func show(s []int) {
	for j, i := range s {
		if j > 0 {
			fmt.Print(" ")
		}
		fmt.Print(i)
	}
	fmt.Println()
}
func fail(msg string) { fmt.Fprintln(os.Stderr, msg); os.Exit(2) }

// Every block starts with 0,1,...,n-1. Thus its first n positions
// determine the entire relabelling. A trie counts used completions.
type usedPrefix struct {
	count int
	next  map[int]*usedPrefix
}

func (node *usedPrefix) record(mapping []int) {
	for _, a := range mapping {
		if node.next == nil {
			node.next = make(map[int]*usedPrefix)
		}
		if node.next[a] == nil {
			node.next[a] = new(usedPrefix)
		}
		node = node.next[a]
		node.count++
	}
}
func nextMapping(a []int) bool {
	i := len(a) - 2
	for i >= 0 && a[i] >= a[i+1] {
		i--
	}
	if i < 0 {
		return false
	}
	j := len(a) - 1
	for a[j] <= a[i] {
		j--
	}
	a[i], a[j] = a[j], a[i]
	for l, r := i+1, len(a)-1; l < r; l, r = l+1, r-1 {
		a[l], a[r] = a[r], a[l]
	}
	return true
}
func expandPile(block []int, n, h int, kind string, facts []int) []int {
	out := append([]int(nil), block...)
	mapping := make([]int, n)
	for i := range mapping {
		mapping[i] = i
	}
	var used usedPrefix
	var scores *moments
	if kind == "hybrid" {
		scores = newMoments(n)
		for t, a := range block {
			scores.add(a, t)
		}
		used.record(mapping)
	}
	copies := facts[n]
	if kind == "digit sum" {
		copies = n
	}
	for copyNo := 1; copyNo < copies && len(out) < h; copyNo++ {
		if kind == "permutations" {
			nextMapping(mapping)
		}
		node := &used
		taken := make([]bool, n)
		for j, source := range block {
			if len(out) == h {
				return out
			}
			if kind == "hybrid" && j < n {
				best := -1
				for a := 0; a < n; a++ {
					if taken[a] {
						continue
					}
					if node != nil && node.next[a] != nil && node.next[a].count >= facts[n-j-1] {
						continue
					}
					if best < 0 || scores.less(a, best) {
						best = a
					}
				}
				mapping[j] = best
				taken[best] = true
				if node != nil {
					node = node.next[best]
				}
			}
			a := mapping[source]
			if kind == "digit sum" {
				a = (source + copyNo) % n
			}
			if scores != nil {
				scores.add(a, len(out))
			}
			out = append(out, a)
		}
		if scores != nil {
			used.record(mapping)
		}
	}
	return out
}
func pileExperiment(n, h, display int) {
	seed := make([]int, n)
	for i := range seed {
		seed[i] = i
	}
	// At most h distinct completions could be used in a run of h turns.
	facts := make([]int, n+1)
	facts[0] = 1
	for i := 1; i <= n; i++ {
		if facts[i-1] > h/i {
			facts[i] = h
		} else {
			facts[i] = facts[i-1] * i
		}
	}
	tab := tabwriter.NewWriter(os.Stdout, 0, 2, 3, ' ', 0)
	fmt.Fprintf(tab, "Uniform pile size 1..%d; expectations in items.\n", h)
	fmt.Fprint(tab, "Schedule\tExpected items (player order)\tMax-min gap")
	if display != 0 {
		fmt.Fprint(tab, "\tMove prefix")
	}
	fmt.Fprintln(tab)
	for _, kind := range []string{"permutations", "digit sum", "hybrid", "greedy duel"} {
		word := seed
		if kind == "greedy duel" {
			word = limit(n, h)
		} else {
			for len(word) < h {
				word = expandPile(word, n, h, kind, facts)
			}
		}
		word = word[:h]
		sums := make([]big.Int, n)
		var weight big.Int
		for t, a := range word {
			weight.SetInt64(int64(h - t))
			sums[a].Add(&sums[a], &weight)
		}
		denom := big.NewInt(int64(h))
		lo, hi := &sums[0], &sums[0]
		values := make([]string, n)
		for i := range sums {
			v := &sums[i]
			values[i] = new(big.Rat).SetFrac(v, denom).RatString()
			if v.Cmp(lo) < 0 {
				lo = v
			}
			if v.Cmp(hi) > 0 {
				hi = v
			}
		}
		gap := new(big.Int).Sub(hi, lo)
		fmt.Fprintf(tab, "%s\t%s\t%s", kind, strings.Join(values, ", "), new(big.Rat).SetFrac(gap, denom).RatString())
		if display != 0 {
			count := display
			if count < 0 || count > h {
				count = h
			}
			fmt.Fprintf(tab, "\t%v", word[:count])
		}
		fmt.Fprintln(tab)
	}
	tab.Flush()
}
func main() {
	n := flag.Int("players", 2, "players in equal-skill limit mode")
	turns := flag.Int("turns", 256, "number of scheduled turns")
	probs := flag.String("p", "", "fixed probabilities, comma-separated, one per player (sets player count)")
	display := flag.Int("show", 64, "prefix terms to print, -1 for all")
	depth := flag.Int("depth", 10, "maximum moment order for a periodic-tail certificate")
	pile := flag.Bool("pile", false, "compare four schedules for equally valuable items and a uniform pile size from 1 to -turns (use -show 0 for summary)")
	flag.Parse()
	if *n < 2 || *turns < 1 || *display < -1 || *depth < 0 {
		fail("invalid arguments")
	}
	if *pile {
		if *probs != "" {
			fail("-pile uses the rare-success limit for the hybrid and greedy schedules; omit -p")
		}
		pileExperiment(*n, *turns, *display)
		return
	}
	var s []int
	if *probs == "" {
		s = limit(*n, *turns)
	} else {
		var ps []*big.Rat
		for _, v := range strings.Split(*probs, ",") {
			r, ok := new(big.Rat).SetString(strings.TrimSpace(v))
			if !ok || r.Sign() <= 0 || r.Cmp(big.NewRat(1, 1)) >= 0 {
				fail("probabilities must be strictly between 0 and 1")
			}
			ps = append(ps, r)
		}
		if len(ps) < 2 {
			fail("provide at least two probabilities")
		}
		var scores []big.Rat
		var rem *big.Rat
		s, scores, rem = fixed(ps, *turns)
		for i := range scores {
			fmt.Printf("P(%d wins by turn %d) = %s\n", i, *turns, scores[i].FloatString(12))
		}
		fmt.Println("P(no winner yet) =", rem.FloatString(12))
	}
	count := *display
	if count < 0 || count > len(s) {
		count = len(s)
	}
	show(s[:count])
	start, p := candidate(s)
	if p == 0 {
		fmt.Println("No suffix with four full copies.")
		return
	}
	fmt.Printf("Observed suffix: start %d (zero-based), period %d, %d whole copies.\n", start, p, (len(s)-start)/p)
	if *probs == "" {
		// An early phase may contain an initial tie. Allow the certificate to begin
		// a block later; the skipped block was independently generated exactly.
		for k := 0; k <= 2; k++ {
			if certify(s, *n, start+k*p, p, *depth) {
				fmt.Println("Infinite tail certified by polynomial inequalities.")
				return
			}
		}
		fmt.Println("Candidate only; positivity test inconclusive.")
	}
}
