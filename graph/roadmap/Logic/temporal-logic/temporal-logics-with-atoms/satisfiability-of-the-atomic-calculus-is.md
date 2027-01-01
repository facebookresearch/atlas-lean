# Satisfiability of the atomic μ-calculus is undecidable

**Theorem (Klin and Łełyk, Theorem 9.2).** For equality atoms and for ordered atoms alike,
it is undecidable whether a given formula of the scalar [atomic μ-calculus](atomic-mu-calculus.md)
holds at some state of some [atomic Kripke model](atomic-kripke-models.md).

The input is a formula with no free fixpoint variables. Its equivariant vocabulary $P$ of
basic propositions and its orbit-finite sets of disjuncts are given by finite
[set-builder presentations](set-builder-presentations-of-orbit-finite-sets.md).
The model is not part of the input and need not be orbit-finite.

## Depends on

- [Atomic μ-calculus](atomic-mu-calculus.md)
- [Atomic Kripke models](atomic-kripke-models.md)
- [Set-builder presentations of orbit-finite sets](set-builder-presentations-of-orbit-finite-sets.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability of atomic LTL is undecidable](satisfiability-of-atomic-ltl-is-undecidable.md)

## Remarks

The source's claims beyond the statement above.

Model checking for the vectorial atomic μ-calculus on orbit-finite atomic Kripke models
is decidable (Theorem 5.1). For comparison, see
[satisfiability in the classical modal μ-calculus](../../../TheoryOfComputation/completeness-other-classes/satisfiability-of-the-modal-calculus/mu-calculus-sat-exp-complete.md).

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, <https://doi.org/10.23638/LMCS-15(4:5)2019>; numbers from arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 9: Theorem 9.2 and its proof; Theorem 5.1.
