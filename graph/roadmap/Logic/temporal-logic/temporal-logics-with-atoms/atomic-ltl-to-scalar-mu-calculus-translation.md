# Translation from atomic LTL to the scalar atomic μ-calculus

Fix equality atoms or ordered atoms, and an equivariant set $P$ of basic propositions. For an [atomic LTL](atomic-ltl.md) formula $\varphi$ in negation normal form, the translation $M$ into the scalar [atomic μ-calculus](atomic-mu-calculus.md) is defined by induction by the following clauses, where $p\in P$ (Section 9, proof of Theorem 9.2):

$$
\begin{aligned}
M(\top)&=\top, & M(\bot)&=\bot,\\
M(p)&=p, & M(\neg p)&=\neg p,\\
M(\mathbf X\varphi)&=\square M(\varphi),\\
M(\varphi\vee\psi)&=M(\varphi)\vee M(\psi),\\
M(\varphi\wedge\psi)&=M(\varphi)\wedge M(\psi),\\
M(\varphi\,\mathbf U\,\psi)&=\mu Y.\bigl(M(\psi)\vee(M(\varphi)\wedge\square Y)\bigr),\\
M(\varphi\,\mathbf R\,\psi)&=\nu Y.\bigl(M(\psi)\wedge(M(\varphi)\vee\square Y)\bigr).
\end{aligned}
$$

The source describes the negation normal form as follows (Section 9, proof of Theorem 9.2):

> one where negations occur only in front of basic predicates, and where conjunction, disjunction, X, U and R modal operators are used

The symbols $\mathbf X$, $\mathbf U$, and $\mathbf R$ denote next, until, and release in [linear temporal logic](../linear-temporal-logic/formula.md). The symbols $\top$, $\square$, $\mu$, and $\nu$ use the [modal μ-calculus](../../modal-logic/modal-calculus/README.md) conventions of Definition 4.1; $Y$ is bound by the displayed fixed-point operator.

## Depends on

- [Atomic LTL](atomic-ltl.md)
- [Atomic μ-calculus](atomic-mu-calculus.md)
- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../linear-temporal-logic/satisfies.md)
- [Modal μ-calculus](../../modal-logic/modal-calculus/README.md)
- [Nominal set](../../../ComputerScience/programming-language-semantics/nominal-sets/nominal-set.md)

## Proof depends on

None: this page states defining clauses.

## Expansion

The source lists clauses for binary $\vee$ and $\wedge$ only, while [atomic LTL](atomic-ltl.md) also has disjunctions and conjunctions over orbit-finite sets of formulas, which the formulas of the proof of Theorem 9.1 use. State, with a source, the clauses for those orbit-finite connectives before the translation applies to every atomic LTL formula.

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, <https://doi.org/10.23638/LMCS-15(4:5)2019>; locators from arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 9, proof of Theorem 9.2 (translation clauses); Section 4.1, Definition 4.1; Section 4.2 (atomic LTL).
