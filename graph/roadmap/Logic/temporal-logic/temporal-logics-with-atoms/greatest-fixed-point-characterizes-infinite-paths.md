# A greatest fixed point characterizes states with an infinite path

Fix equality atoms or ordered atoms and an [atomic Kripke model](atomic-kripke-models.md) $K$. Let $X$ be the variable bound in the scalar [atomic μ-calculus](atomic-mu-calculus.md) formula

$$
\chi=\nu X.\lozenge X.
$$

For every state $x$ of $K$,

$$
K,x\models\chi\quad\Longleftrightarrow\quad
\text{there is an infinite path in }K\text{ starting at }x.
$$

Here an infinite path is a sequence $(x_0,x_1,\ldots)$ with $x_0=x$ and $x_i\longrightarrow_K x_{i+1}$ for every $i\in\mathbb N$. The diamond and greatest fixed point have the [modal μ-calculus](../../modal-logic/modal-calculus/README.md) semantics used by Definition 4.7. At a state with no infinite path, $\chi$ is false.

The source states the characterization in its proof of Theorem 9.2 (Section 9):

> Putting ψ = νX.♦X, a formula which holds exactly in those states where an infinite path begins,

## Depends on

- [Atomic Kripke models](atomic-kripke-models.md)
- [Atomic μ-calculus](atomic-mu-calculus.md)
- [Modal μ-calculus](../../modal-logic/modal-calculus/README.md)
- [Nominal set](../../../ComputerScience/programming-language-semantics/nominal-sets/nominal-set.md)

## Proof depends on

- [Atomic μ-calculus](atomic-mu-calculus.md)
- [Modal μ-calculus](../../modal-logic/modal-calculus/README.md)
- [Greatest fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, <https://doi.org/10.23638/LMCS-15(4:5)2019>; locators from arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 9, proof of Theorem 9.2 (the formula for an infinite path and its characterization); Section 4.2, Definition 4.7.
