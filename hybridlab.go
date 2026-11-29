// Explore the turn-by-turn hybrid. Run this file by itself.
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math/big"
	"os"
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
func expandPile(block []int, n, h int, kind string, facts []int, log *trace) []int {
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
				preferred := 0
				for player := 1; player < n; player++ {
					if scores.less(player, preferred) {
						preferred = player
					}
				}
				if preferred != a {
					reason := "unused copy required"
					if j >= n {
						reason = "mapping fixed by first round"
					} else if taken[preferred] {
						reason = "player already assigned in copy"
					}
					log.add(len(out)+1, len(block), preferred, a, reason)
				}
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

type event struct {
	move, block, preferred, actual int
	reason                         string
}
type trace struct {
	keep, total int
	events      []event
}

func (t *trace) add(move, block, preferred, actual int, reason string) {
	t.total++
	if len(t.events) < t.keep {
		t.events = append(t.events, event{move, block, preferred, actual, reason})
	}
}

type metric struct {
	counts        []int64
	sums, credits []big.Int
	gap           big.Int
	advantage     *big.Rat
}

func (m *metric) step(a int, den, credit *big.Int) {
	m.counts[a]++
	for i := range m.counts {
		m.sums[i].Add(&m.sums[i], big.NewInt(m.counts[i]))
		m.credits[i].Mul(&m.credits[i], den)
	}
	m.credits[a].Add(&m.credits[a], credit)
	lo, hi := extremes(m.sums)
	m.gap.Sub(hi, lo)
	lo, hi = extremes(m.credits)
	if lo.Sign() > 0 {
		gap := new(big.Int).Sub(hi, lo)
		gap.Mul(gap, big.NewInt(100))
		m.advantage = new(big.Rat).SetFrac(gap, lo)
	}
}
func extremes(x []big.Int) (lo, hi *big.Int) {
	lo, hi = &x[0], &x[0]
	for i := range x {
		if x[i].Cmp(lo) < 0 {
			lo = &x[i]
		}
		if x[i].Cmp(hi) > 0 {
			hi = &x[i]
		}
	}
	return
}
func six(r *big.Rat) string {
	if r == nil {
		return "NA"
	}
	return new(big.Float).SetPrec(128).SetRat(r).Text('g', 6)
}
func main() {
	n := flag.Int("players", 3, "number of players")
	h := flag.Int("turns", 108, "maximum horizon")
	prob := flag.String("p", "1/10", "success probability used to evaluate all schedules")
	events := flag.Int("trace", 8, "number of earliest overrides to print")
	csv := flag.Bool("csv", false, "export a row per horizon and schedule")
	flag.Parse()
	p, ok := new(big.Rat).SetString(*prob)
	if *n < 2 || *h < 1 || *events < 0 || !ok || p.Sign() <= 0 || p.Cmp(big.NewRat(1, 1)) >= 0 {
		fmt.Fprintln(os.Stderr, "Require players >= 2, turns >= 1, trace >= 0 and 0 < p < 1.")
		os.Exit(2)
	}
	kinds := []string{"hybrid", "greedy duel", "permutations", "digit sum"}
	words := make([][]int, len(kinds))
	metrics := make([]metric, len(kinds))
	log := trace{keep: *events}
	facts := make([]int, *n+1)
	facts[0] = 1
	for i := 1; i <= *n; i++ {
		if facts[i-1] > *h/i {
			facts[i] = *h
		} else {
			facts[i] = facts[i-1] * i
		}
	}
	seed := make([]int, *n)
	for i := range seed {
		seed[i] = i
	}
	for j, kind := range kinds {
		w := seed
		if kind == "greedy duel" {
			w = limit(*n, *h)
		} else {
			for len(w) < *h {
				w = expandPile(w, *n, *h, kind, facts, &log)
			}
		}
		words[j] = w
		metrics[j] = metric{counts: make([]int64, *n), sums: make([]big.Int, *n), credits: make([]big.Int, *n)}
	}
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	if *csv {
		fmt.Fprintln(out, "horizon,schedule,player,pile_gap_items,win_advantage_pct")
	}
	wins := make([][3]int, len(kinds))
	pile := make([][3]int, len(kinds))
	miss := new(big.Int).Sub(p.Denom(), p.Num())
	credit := new(big.Int).Set(p.Num())
	for t := 0; t < *h; t++ {
		for j := range metrics {
			m := &metrics[j]
			a := words[j][t]
			m.step(a, p.Denom(), credit)
			pile[j][1+metrics[0].gap.Cmp(&m.gap)]++
			if m.advantage != nil {
				wins[j][1+metrics[0].advantage.Cmp(m.advantage)]++
			}
			if *csv {
				fmt.Fprintf(out, "%d,%s,%d,%s,%s\n", t+1, kinds[j], a, six(new(big.Rat).SetFrac(&m.gap, big.NewInt(int64(t+1)))), six(m.advantage))
			}
		}
		credit.Mul(credit, miss)
	}
	if *csv {
		return
	}
	fmt.Fprintf(out, "Hybrid overrides: %d in %d moves. Player IDs start at 0.\n", log.total, *h)
	tab := tabwriter.NewWriter(out, 0, 2, 3, ' ', 0)
	if len(log.events) > 0 {
		fmt.Fprintln(tab, "Move\tCopy length\tGreedy here\tHybrid\tReason")
		for _, e := range log.events {
			fmt.Fprintf(tab, "%d\t%d\t%d\t%d\t%s\n", e.move, e.block, e.preferred, e.actual, e.reason)
		}
		tab.Flush()
	}
	fmt.Fprintf(out, "\nAt horizon %d, p = %s. Tallies count horizons where hybrid gap is smaller/equal/larger.\n", *h, p.RatString())
	fmt.Fprintln(tab, "Schedule\tPile gap (items)\tWin advantage (%)\tPile tally\tWin tally")
	for j, m := range metrics {
		pt, wt := "-", "-"
		if j != 0 {
			pt = fmt.Sprintf("%d/%d/%d", pile[j][0], pile[j][1], pile[j][2])
			wt = fmt.Sprintf("%d/%d/%d", wins[j][0], wins[j][1], wins[j][2])
		}
		fmt.Fprintf(tab, "%s\t%s\t%s\t%s\t%s\n", kinds[j], new(big.Rat).SetFrac(&m.gap, big.NewInt(int64(*h))).RatString(), six(m.advantage), pt, wt)
	}
	tab.Flush()
}
