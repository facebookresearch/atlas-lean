# Duplicating blocks for ultimate rank one

Let $\Gamma$ consist of three $d\times d$ matrices over $S=\{-\infty,-1,0,1\}$, $d\ge1$, with max-plus multiplication. Replace each matrix $M$ by

$$D(M)=\operatorname{diag}(M,M,[0]),$$

where all off-block entries are $-\infty$ and the last block is a single finite zero. This computable map gives three matrices $D(\Gamma)$ of size $2d+1$ over $S$, preserving distinctness.

For a matrix, form the union of the directed cycles of maximum mean weight in the graph of finite entries. Its ultimate rank is the sum, over strongly connected components of this union, of the gcd of cycle lengths in the component, with empty sum zero. Take the minimum over nonempty products for a family. Then

$$\mathrm{ur}(D(\Gamma))=1\quad\Longleftrightarrow\quad \rho(\Gamma)<0,$$

where $\rho$ is the lower joint spectral radius. Thus this is a mapping reduction from the **complement** of the nonnegativity problem to the rank-one problem.

## Depends on

- [Semirings for weighted automata](../part-01/semirings-for-weighted-automata.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Directed cycle of a digraph](../../../../../GraphTheory/directed-graphs/erd-s-p-sa-property-for-directed-cycles/is-directed-cycle.md): positive lengths, including loops.
- [Strongly connected vertex set](../../../../../GraphTheory/directed-graphs/tournaments/highly-connected-tournaments/is-strongly-connected-on.md): components are maximal such nonempty sets.
- [Lower joint spectral radius of tropical matrices](lower-joint-spectral-radius-threshold.md): use the infimum of normalized minimum product weights.
- [Mapping reductions computed by multi-stack machines](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A bound on the power needed for negative entries](a-negative-power-bound-from-cycle-weights.md)

## Expansion

Distinguish a tie with the final loop from a strictly negative maximum cycle mean. For the return to the infimum, repeat the entire input word rather than taking powers of its individual letters.

## Sources

Derived here. For the decision problems see L. Daviaud, P. Guillon and G. Merlet, *Comparison of max-plus automata and joint spectral radius of tropical matrices*, arXiv:1612.02647v2, §4, Theorems 3 and 4.
