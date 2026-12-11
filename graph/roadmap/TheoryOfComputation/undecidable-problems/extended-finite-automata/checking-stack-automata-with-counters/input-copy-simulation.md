# Simulating two-way input on a checking stack

For every $k\geq 1$, there is an effective construction taking a two-way deterministic finite automaton $M$ with $k$ reversal-bounded counters to a one-way no-read/no-counter deterministic checking stack automaton $D$ with $k$ reversal-bounded counters over the same input alphabet, such that $L(D)=L(M)$.

The simulator copies its input word to the stack without using its counters. Once its input head reaches the right end-marker, it uses the stack in two-way read-only mode as the input tape of $M$ and uses its counters as the counters of $M$. Thus it accepts a word exactly when $M$ accepts that same word.

## Depends on

- [Two-way deterministic counter machines](two-dcm.md)
- [The no-read/no-counter restriction](no-read-no-counter.md)
- [The accepted language](language-3.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra and I. McQuillan, “Variations of checking stack automata: Obtaining unexpected decidability properties,” *Theoretical Computer Science* 738 (2018), 1–12, [doi:10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). [arXiv:1705.09732v2](https://arxiv.org/abs/1705.09732v2), first direction of Proposition 13 and the observation immediately before Corollary 15 that its simulator is no-read/no-counter.
