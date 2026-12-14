# The atomic LTL translation implies satisfaction on every infinite path

Fix equality atoms or ordered atoms, an equivariant set $P$ of basic propositions, and an [atomic LTL](atomic-ltl.md) formula $\varphi$ over $P$ in negation normal form. Let $M$ be the [translation into the scalar atomic μ-calculus](atomic-ltl-to-scalar-mu-calculus-translation.md). For every [atomic Kripke model](atomic-kripke-models.md) $K$ over $P$ and every state $x$ of $K$,

$$
K,x\models M(\varphi)\quad\Longrightarrow\quad
\pi,0\models\varphi\text{ for every infinite path }\pi\text{ in }K\text{ starting at }x.
$$

An infinite path is a sequence $\pi=(x_0,x_1,\ldots)$ with $x_0=x$ and $x_i\longrightarrow_K x_{i+1}$ for every $i\in\mathbb N$. The path is considered as a word model with the basic propositions inherited from its states. The antecedent uses [atomic μ-calculus](atomic-mu-calculus.md) satisfaction, and the consequent uses atomic LTL satisfaction at the initial position of that word model.

The source states this implication as property (ii) (Section 9, proof of Theorem 9.2):

> In every Kripke model K, if a state x satisfies M (φ) then every infinite path in K that starts from x, considered as a word model, satisfies φ.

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
- [Atomic Kripke models](atomic-kripke-models.md)
- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../linear-temporal-logic/satisfies.md)
- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [The least fixed point is the least pre-fixed point](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp-le.md)
- [Greatest fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Remarks

The source's claims beyond the statement above. “Note that the converse to the implication in (ii) does not hold in general” (Section 9, proof of Theorem 9.2.)

## Expansion

Fix the convention for word models, as the equisatisfiability step named on the [undecidability page](scalar-atomic-mu-calculus-satisfiability-undecidable.md) also needs. [Atomic LTL](atomic-ltl.md) is interpreted over deterministic [atomic Kripke models](atomic-kripke-models.md), which are finitely supported, while an infinite path of an atomic Kripke model, read as a word model, need not be finitely supported. State the property for the convention chosen, with its source. The source raises this choice for atomic CTL* (Section 4.2):

> do we require the path π to be finitely supported or not? Note that even an equivariant Kripke model can contain infinite paths that are not finitely supported.

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, <https://doi.org/10.23638/LMCS-15(4:5)2019>; locators from arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 9, proof of Theorem 9.2, property (ii).
