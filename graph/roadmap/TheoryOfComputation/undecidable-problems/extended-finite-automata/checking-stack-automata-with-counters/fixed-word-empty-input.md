# Testing a fixed word on empty input

Let $k\geq 1$, let $M$ be a one-way nondeterministic checking stack automaton with $k$ reversal-bounded counters, and let $w$ be a word over its input alphabet. From $M$ and $w$ one can effectively construct a one-way, one-head automaton $M_w$ with the same store types such that $M_w$ accepts the empty word if and only if $M$ accepts $w$.

In Ibarra and McQuillan's construction, $M_w$ keeps the fixed word and the position of the simulated input head in its finite control. Its actual input is empty; it simulates the store instructions of $M$ on $w$. The equivalence concerns the empty input to $M_w$, not its behavior on other words.

## Depends on

- [One-way nondeterministic checking stack automata with reversal-bounded counters](ncsacm.md)
- [Membership of a word](membership-problem.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra and I. McQuillan, “Variations of checking stack automata: Obtaining unexpected decidability properties,” *Theoretical Computer Science* 738 (2018), 1–12, [doi:10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). [arXiv:1705.09732v2](https://arxiv.org/abs/1705.09732v2), Section 2 and Lemma 1, specialized to one checking stack and $k$ reversal-bounded counters.
