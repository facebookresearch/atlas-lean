# The no-read/no-counter restriction

Let $k\geq 1$ and let $D$ be a one-way deterministic checking stack automaton with $k$ reversal-bounded counters. It is *no-read/no-counter* if, before its input head reaches the right end-marker, it neither reads the inside of its checking stack nor uses any counter. It may still write to the stack. At the end-marker it may enter the read-only phase of the stack and use the counters, subject to their usual reversal bounds.

## Depends on

- [One-way deterministic checking stack automata with reversal-bounded counters](dcsacm.md)
- [Writing and reading a checking stack](checking-stack-automata-with-reversal-bounded.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra and I. McQuillan, “Variations of checking stack automata: Obtaining unexpected decidability properties,” *Theoretical Computer Science* 738 (2018), 1–12, [doi:10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). [arXiv:1705.09732v2](https://arxiv.org/abs/1705.09732v2), Section 2 and the first restriction defined immediately before Proposition 13.
