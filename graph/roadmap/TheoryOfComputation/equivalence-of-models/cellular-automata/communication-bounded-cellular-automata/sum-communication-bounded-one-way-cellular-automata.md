# The class $\mathrm{SC}(f)$-OCA

Let $M$ be a cellular automaton (see [Cellular automaton with communication functions](cellular-automaton-with-communication-functions.md)).
Fix either the two-way or the one-way run. For $t : \mathbb N \to \mathbb N$ and an input $w$,
write $\mathrm{com}(i,u)$ for the count in that run on link $i$ up to time $u$
(see [Number of communications on a link](number-of-communications-on-a-link.md)). The total is

$$
\mathrm{scomm}(w) = \sum_{i=1}^{|w|-1} \mathrm{com}(i,t(|w|)).
$$

The sum is $0$ when $|w| \le 1$. The source writes $\mathrm{scom}(w)$ for $\mathrm{scomm}(w)$.
Only steps $0 \le j < t(|w|)$ count. In real time these are exactly the steps $0 \le j < |w|$:
a counter that continues running contributes nothing after this interval.

For $g : \mathbb N \to \mathbb N$, being *sum communication bounded by $g$* in this run with
time complexity $t$ means having time complexity $t$ and satisfying $\mathrm{scomm}(w) \le g(|w|)$
for every word $w$ in the language $L(M)$ accepted in this run. For acceptance and time complexity
see [Real-time cellular automaton](real-time-cellular-automata-with-communication-functions.md).

A one-way cellular automaton (OCA) sends nothing to the right and uses the one-way run
(see [Computation of a cellular automaton](computation-of-a-cellular-automaton-with-communication-functions.md)).
For $t, f : \mathbb{N} \to \mathbb{N}$, a cellular automaton
$M$ belongs to $\mathrm{SC}(f)$-OCA with time complexity $t$ if $b_r$ is constantly $\bot$ and $M$,
in its one-way run (whose leftmost cell never receives $\#$ from the left), is sum communication
bounded, with time complexity $t$, by some $g : \mathbb{N} \to \mathbb{N}$ with $g \in O(f)$:
$g(n) \le C f(n)$ for a constant $C$ and every large enough $n$.

## Sources

- Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse Communication", DCFS 2009, EPTCS 3, pp. 163–172, doi:10.4204/EPTCS.3.15, read in [arXiv:0907.5128v1](https://arxiv.org/abs/0907.5128v1), Section 2, p. 165 (one-way automata, communication bounds and classes).
