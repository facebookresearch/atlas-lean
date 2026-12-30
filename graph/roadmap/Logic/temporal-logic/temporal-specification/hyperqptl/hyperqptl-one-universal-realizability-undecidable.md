# Realizability of HyperQPTL with one universal trace quantifier is undecidable

For HyperQPTL formulas that have exactly one universal trace quantifier, realizability becomes undecidable as soon as the formula leaves the fragment $\exists_{q/\pi}^*\forall_q^*\forall_\pi Q_q^*$; in particular a universal-then-existential block of propositional quantifiers before the trace quantifier suffices.

**Theorem (Finkbeiner, Hahn, Hofmann and Tentrup).** The [realizability problem](realizability-of-hyperqptl-formulas.md) is undecidable on the class of [HyperQPTL](hyperqptl.md) formulas that have exactly one universal trace quantifier $\forall_\pi$ and lie outside the fragment $\exists_{q/\pi}^*\forall_q^*\forall_\pi Q_q^*$ (any existential trace or propositional quantifiers, then universal propositional quantifiers, then $\forall_\pi$, then arbitrary propositional quantifiers). In particular realizability is undecidable already for the formulas of the form $\forall_q^*\exists_q^*\forall_\pi\,\psi$.

## Remarks

The source's claims beyond the statement above.

Realizability is decidable on the fragment $\exists_{q/\pi}^*\forall_q^*\forall_\pi Q_q^*$ itself (Theorem 3). With several universal trace quantifiers realizability is undecidable in general, already for HyperLTL (Corollary 3).

## Depends on

- [HyperQPTL](hyperqptl.md)
- [Realizability of HyperQPTL formulas](realizability-of-hyperqptl-formulas.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem reduces to realizability of HyperQPTL with a propositional ∀∃ prefix and one universal trace quantifier](post-correspondence-to-hyperqptl-realizability.md) (for the formulas $\forall_q^*\exists_q^*\forall_\pi\,\psi$ above)
- [The Post correspondence problem over two letters with nonempty words is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Realizability of ∀∃ HyperLTL is undecidable](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-realizability-undecidable.md) (for formulas in which an existential trace quantifier follows $\forall_\pi$)

## Sources

- B. Finkbeiner, C. Hahn, J. Hofmann and L. Tentrup, *Realizing ω-regular hyperproperties*, in *Computer Aided Verification (CAV 2020)*, Lecture Notes in Computer Science 12225, Springer, 2020, pp. 40–63, doi:10.1007/978-3-030-53291-8_4 (not read; unverified); read in arXiv:2101.07161v1, <https://arxiv.org/abs/2101.07161v1>, whose numbering and pagination are used (theorems, lemmas and corollaries have separate counters): Theorem 4 and its proof (Section 4.2, pp. 16–18), which recalls the undecidability of HyperLTL realizability for a universal-then-existential prefix from Finkbeiner, Hahn, Lukert, Stenger and Tentrup; Theorem 3 (p. 14) and Corollary 3 (p. 18).
