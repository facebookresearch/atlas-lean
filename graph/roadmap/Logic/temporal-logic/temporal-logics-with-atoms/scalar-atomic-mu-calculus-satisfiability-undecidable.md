# Satisfiability of the scalar atomic μ-calculus is undecidable

**Theorem (Klin and Łełyk, Theorem 9.2).** For equality atoms and for ordered atoms, it is [undecidable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether a given formula of the scalar [atomic μ-calculus](atomic-mu-calculus.md) is satisfiable, that is, holds at some state of some [atomic Kripke model](atomic-kripke-models.md).

The source states the theorem, and the satisfiability problem it refers to, as follows (Section 9, Theorem 9.2; Section 2):

> Theorem 9.2. It is undecidable whether a given formula of the atomic µ-calculus is satisfiable.

> Satisfiability: given a formula φ ∈ Lµ , decide if there exists a Kripke model K and a state x ∈ K such that x |= φ.

For the scalar calculus and both kinds of atoms, the source opens Section 9 with:

> The main purpose of this section is to show that the satisfiability of atomic µ-calculus formulas is undecidable, even for the scalar calculus $L^{\mathbb A}_\mu$. […] All proofs in this section work the same both for equality and ordered atoms.

For the input, the source presents orbit-finite sets by set-builder expressions (Section 3, equation (3.1)):

> orbit-finite sets are presented by set-builder expressions of the form $\{e \mid v_1, \ldots, v_n \in \mathbb A, \phi\}$ (3.1) where e is again an expression, vi are bound atom variables and φ is a first-order formula with equality.

## Depends on

- [Atomic μ-calculus](atomic-mu-calculus.md)
- [Atomic Kripke models](atomic-kripke-models.md)
- [Nominal set](../../../ComputerScience/programming-language-semantics/nominal-sets/nominal-set.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability of atomic LTL is undecidable](satisfiability-of-atomic-ltl-is-undecidable.md)
- [Translation from atomic LTL to the scalar atomic μ-calculus](atomic-ltl-to-scalar-mu-calculus-translation.md)
- [The atomic LTL translation preserves word satisfaction](atomic-ltl-translation-preserves-word-satisfaction.md)
- [The atomic LTL translation implies satisfaction on every infinite path](atomic-ltl-translation-implies-every-infinite-path.md)
- [A greatest fixed point characterizes states with an infinite path](greatest-fixed-point-characterizes-infinite-paths.md)

## Expansion

Specify the precise finite-presentation language, including the ordered-atom case, and state the effectiveness fact used by the reduction: the presentation of an atomic LTL formula can be transformed algorithmically into a presentation of its translated scalar atomic μ-calculus formula conjoined with $\nu X.\lozenge X$. The source's proof uses this fact to conclude undecidability but does not state it as a separate result. State, for the formulas built in the proof of Theorem 9.1, the equisatisfiability the proof uses:

> Putting ψ = νX.♦X, a formula which holds exactly in those states where an infinite path begins, we get that φ is satisfiable if and only if M (φ) ∧ ψ is satisfiable.

Its right-to-left direction reads an infinite path of an atomic Kripke model as a model of atomic LTL, which needs a convention for paths that are not finitely supported (see the page for the implication along infinite paths). For those formulas the source says (Section 9, after Theorem 9.3):

> the formula φ in the proof of Theorem 9.1 forces its model to be finitely supported.

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, <https://doi.org/10.23638/LMCS-15(4:5)2019>; locators from arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 9, Theorem 9.2 and its proof, using Theorem 9.1; Section 3, equation (3.1).
