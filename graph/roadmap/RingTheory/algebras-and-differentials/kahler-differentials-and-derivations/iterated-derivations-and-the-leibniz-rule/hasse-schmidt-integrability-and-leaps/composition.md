# Series maps and the group law for higher derivations

Over a commutative base ring $k$, let $A$ be a commutative $k$-algebra. Write $A_m=A[[t]]/(t^{m+1})$ for a finite positive length, and $A_\infty=A[[t]]$. A length-$m$ Hasse–Schmidt derivation $D$ corresponds to a $k$-algebra map $a\mapsto\sum_{i=0}^m D_i(a)t^i$ to $A_m$ with constant term $a$. Its extension to $A_m$ fixing the parameter is an automorphism. Composition gives a group, with identity $(\mathrm{id}_A,0,\ldots)$ and multiplication

$$(D\circ E)_j=\sum_{u+v=j} D_u\circ E_v.$$

At infinite length the series and their extensions are interpreted in the formal parameter.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Semirings and formal power series on a free monoid](../../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md), on one letter for the coefficientwise Cauchy product.
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Group](../../../../../GroupTheory/group-basics/group.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Semirings and formal power series on a free monoid](../../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md), on one letter for the coefficientwise Cauchy product.
- [Linear map](../../../../../Algebra/modules/linear-map.md)

## Expansion

The binary composition formula gives a [bound on the first nonzero degree](first-nonzero-index-of-composition.md), [control of coefficients under a correction that vanishes at low degrees](composition-with-a-late-correction.md), and the [coefficient formula for an ordered product](ordered-composition-coefficients.md). To establish the group law itself, justify the coefficientwise correspondence and why the parameter-fixing extension is a unique automorphism, treating infinite length by compatibility with all finite truncations.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1, p. 2, the series homomorphism, its parameter-fixing extension and the composition formula after Definition 1.1. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
