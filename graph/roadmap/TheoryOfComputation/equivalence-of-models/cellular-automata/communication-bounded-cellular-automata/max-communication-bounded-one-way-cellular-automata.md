# The class $\mathrm{MC}(f)$-OCA

Let $M$ be a cellular automaton (see [Cellular automaton with communication functions](cellular-automaton-with-communication-functions.md)).
Fix either the two-way or the one-way run. For $t : \mathbb N \to \mathbb N$ and an input $w$,
write $\mathrm{com}(i,u)$ for the count in that run on link $i$ up to time $u$
(see [Number of communications on a link](number-of-communications-on-a-link.md)). The largest count is

$$
\mathrm{mcomm}(w) = \max\{\mathrm{com}(i,t(|w|)) : 1 \le i \le |w|-1\}.
$$

The maximum is $0$ when $|w| \le 1$. The source writes $\mathrm{mcom}(w)$ for $\mathrm{mcomm}(w)$.
Only steps $0 \le j < t(|w|)$ count, even if the computation continues. In real time these are
exactly the steps $0 \le j < |w|$.

For $g : \mathbb N \to \mathbb N$, being *max communication bounded by $g$* in this run with
time complexity $t$ means having time complexity $t$ and satisfying $\mathrm{mcomm}(w) \le g(|w|)$
for every word $w$ in the language $L(M)$ accepted in this run. For acceptance and time complexity
see [Real-time cellular automaton](real-time-cellular-automata-with-communication-functions.md).

A one-way cellular automaton (OCA) sends nothing to the right and uses the one-way run
(see [Computation of a cellular automaton](computation-of-a-cellular-automaton-with-communication-functions.md)).
For $t, f : \mathbb{N} \to \mathbb{N}$, a cellular automaton
$M$ belongs to $\mathrm{MC}(f)$-OCA with time complexity $t$ if $b_r$ is constantly $\bot$ and $M$,
in its one-way run (whose leftmost cell never receives $\#$ from the left), is max communication
bounded, with time complexity $t$, by some $g : \mathbb{N} \to \mathbb{N}$ with $g \in O(f)$:
$g(n) \le C f(n)$ for a constant $C$ and every large enough $n$.

## Remarks

The source's claims beyond the statement above. Section 1 (p. 164) recalls that, without any
communication bound, every unary language accepted by a real-time OCA is regular. In contrast, Section 3 (Examples 2 and 3, p. 166) states
that even OCA in which each two neighboring cells communicate only a constant number of times
accept non-semilinear bounded languages (see [Letter-bounded language with distinct letters](../../../undecidable-problems/extended-finite-automata/multi-head-finite-automata/letter-bounded-language-with-distinct-letters.md)).

## Sources

- Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse Communication", DCFS 2009, EPTCS 3, pp. 163–172, doi:10.4204/EPTCS.3.15, read in [arXiv:0907.5128v1](https://arxiv.org/abs/0907.5128v1), Section 2, p. 165 (one-way automata, communication bounds and classes); Section 1, p. 164 and Section 3, Examples 2 and 3, p. 166, for the remarks. The empty maximum is this definition's convention.
