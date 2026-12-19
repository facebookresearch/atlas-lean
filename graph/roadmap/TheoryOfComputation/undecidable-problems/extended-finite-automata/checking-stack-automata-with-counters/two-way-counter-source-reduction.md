# The lower-bound reduction for two-way counter machines

Given a deterministic finite automaton $M$ with a two-way input head and two reversal-bounded counters, it is undecidable whether its accepted language $L(M)$ is empty, even under the promise that $L(M)$ is letter-bounded. That promise means that $L(M)\subseteq a_1^*\cdots a_r^*$ for some finite sequence of letters $a_1,\ldots,a_r$. Ibarra and McQuillan cite this lower bound of Ibarra as Proposition 8.

An expansion should identify the source decision problem, specify the effective map to the two-counter machine, and show which source instances yield a nonempty language. It should account for both counter reversal bounds and the letter-bounded form of the accepted words. This is the reduction *to* the two-way counter machine, not the subsequent simulation *of* that machine on a checking stack.

## Depends on

- [Two-way deterministic counter machines](two-dcm.md)
- [The emptiness problem](emptiness-problem.md)
- [Letter-bounded languages](../is-letter-bounded.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra, “Reversal-bounded multicounter machines and their decision problems,” *Journal of the ACM* 25 (1978), 116–133, [doi:10.1145/322047.322058](https://doi.org/10.1145/322047.322058).
- O. H. Ibarra and I. McQuillan, “Variations of checking stack automata: Obtaining unexpected decidability properties,” *Theoretical Computer Science* 738 (2018), 1–12, [doi:10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). [arXiv:1705.09732v2](https://arxiv.org/abs/1705.09732v2), Proposition 8, attributed there to reference [8].
