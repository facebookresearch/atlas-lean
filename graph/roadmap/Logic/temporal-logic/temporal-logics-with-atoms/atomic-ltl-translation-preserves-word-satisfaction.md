# The atomic LTL translation preserves word satisfaction

Fix equality atoms or ordered atoms, an equivariant set $P$ of basic propositions, and an [atomic LTL](atomic-ltl.md) formula $\varphi$ over $P$ in negation normal form. Let $M$ be the [translation into the scalar atomic μ-calculus](atomic-ltl-to-scalar-mu-calculus-translation.md). For every word model $W$ and every state $i$ of $W$,

$$
W,i\models\varphi\quad\Longrightarrow\quad W,i\models M(\varphi).
$$

On the left, satisfaction is that of atomic LTL on the infinite word. On the right, the same word model is read as a Kripke model, and satisfaction is that of the [atomic μ-calculus](atomic-mu-calculus.md). Word models use the conventions of [linear temporal logic](../linear-temporal-logic/satisfies.md).

The source states this implication as property (i) (Section 9, proof of Theorem 9.2):

> In every word model, if a state satisfies φ then it satisfies M (φ),

## Depends on

- [Atomic LTL](atomic-ltl.md)
- [Atomic μ-calculus](atomic-mu-calculus.md)
- [Atomic Kripke models](atomic-kripke-models.md)
- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../linear-temporal-logic/satisfies.md)
- [Nominal set](../../../ComputerScience/programming-language-semantics/nominal-sets/nominal-set.md)
- [Translation from atomic LTL to the scalar atomic μ-calculus](atomic-ltl-to-scalar-mu-calculus-translation.md)

## Proof depends on

- [Atomic LTL](atomic-ltl.md)
- [Atomic μ-calculus](atomic-mu-calculus.md)
- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../linear-temporal-logic/satisfies.md)
- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [Greatest fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Expansion

This applies to every atomic LTL formula once the translation's clauses for orbit-finite connectives are stated; see the [translation page](atomic-ltl-to-scalar-mu-calculus-translation.md).

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, <https://doi.org/10.23638/LMCS-15(4:5)2019>; locators from arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 9, proof of Theorem 9.2, property (i).
