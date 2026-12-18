# Variations of description logics with abstraction and refinement are undecidable

Satisfiability in description logics with abstraction and refinement is decidable, but it becomes undecidable under any of three seemingly harmless changes: repetition-free ensembles, abstraction levels forming a DAG, or quantified variables in the queries, already for the lightweight base logic EL.

**Theorem (Lutz and Schulze).** For the logics and variations of the page on [description logics with abstraction and refinement](description-logics-with-abstraction-and.md):

1. under the repetition-free semantics, satisfiability is undecidable in $\mathcal{ALC}^{abs}[ca]$, $\mathcal{ALC}^{abs}[ra]$, $\mathcal{EL}^{abs}[rr, ca]$ and $\mathcal{EL}^{abs}[rr, ra]$ (Theorem 6 of the source);
2. under the DAG semantics, satisfiability is undecidable in $\mathcal{ALC}^{abs}[ca, cr]$ and $\mathcal{EL}^{abs}[ca, cr, rr]$ (Theorem 7);
3. in the extension with quantified variables, satisfiability is undecidable in $\mathcal{EL}^{abs}[ca, cr, rr]$ (Theorem 8).

Theorems 6, 7 and 8 are numbered and stated alike in the refereed KR 2023 paper and in its revision arXiv:2306.03717v3, except for one clause. The KR 2023 Theorem 8 also states undecidability for $\mathcal{ALC}^{abs}[ca, cr]$, without inverse roles; the revision withdraws that claim, its footnote 2 saying that the conference construction contains a mistake and that it is not known whether the result holds for $\mathcal{ALC}^{abs}[ca, cr]$. The revision instead claims the case $\mathcal{ALCI}^{abs}[ca, cr]$, with inverse roles, by a new construction. That case rests only on the unrefereed revision, so it is not stated here; the theorem keeps the $\mathcal{EL}^{abs}[ca, cr, rr]$ clause, which both versions state.

Under the original semantics, satisfiability in $\mathcal{ALCHI}^{abs}$ is decidable in 2EXPTIME (Theorem 2 of the source). With only concept and role refinement, satisfiability under the repetition-free semantics coincides with satisfiability under the original semantics (Proposition 1), so abstraction statements are needed for part 1.

## Depends on

- [Description logics with abstraction and refinement](description-logics-with-abstraction-and.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Successor inclusions give a spine with a branch at each node](grid-spine-and-branches.md)
- [Abstraction followed by refinement forces a missing grid edge](dag-abstraction-closes-square.md)
- [Grid squares with distinct bases of the same parity are disjoint](parity-classes-of-grid-squares.md)

## Expansion

All three reductions use nonhalting of a deterministic Turing machine started at the left end of a blank, one-sided infinite tape, with no move permitted to the left of that end. The [general halting-complement result](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/not-many-one-reducible-not-halting.md) is background; the undecidability of halting for this exact machine convention still needs a dedicated result or a reduction from a standard halting problem.

The [spine and branches lemma](grid-spine-and-branches.md) supplies the initial $t$-sequence with a $c$-sequence from each node for the DAG and quantified-query reductions. For the repetition-free reduction, the two successor requirements and the abstraction argument that identifies the correct square endpoints, including the role-abstraction variant, still need to be isolated. For the DAG reduction, [the local closure lemma](dag-abstraction-closes-square.md) supplies the fourth edge once the corresponding query matches, and [the parity lemma](parity-classes-of-grid-squares.md) verifies nonoverlap within each of the four coarser levels in the intended grid; different levels may use overlapping tuples. The query matching and assembly of the full grid in arbitrary models, and the verification of the full model built from a grid, remain. For quantified queries, the remaining argument must show how existential witnesses stay outside the ensembles and how the resulting links suffice for the retained EL reduction. Neither the withdrawn conference ALC clause nor the revision-only ALCI clause is added to the theorem.

For all three reductions, the full equivalence between satisfiability and nonhalting still needs the configuration encoding: the blank initial tape, the state and head position, the transition and unchanged-cell constraints, and exclusion of the halting state. Both directions must be justified. The Section 6.1 simulations of $C\sqsubseteq_L\bot$ and $C\sqsubseteq_L\forall r.D$ also remain: specify the additional levels and the abstraction and refinement operators, and verify that the replacements preserve satisfiability under the respective semantics and within the stated EL fragments.

## Sources

- C. Lutz and L. Schulze, "Description logics with abstraction and refinement", in *Proceedings of the 20th International Conference on Principles of Knowledge Representation and Reasoning (KR 2023)*, 2023, pp. 492–501, <https://doi.org/10.24963/kr.2023/48>, read in the proceedings copy at <https://proceedings.kr.org/2023/48/kr2023-0048-lutz-et-al.pdf>: Section 3 (semantics), Theorem 2, Section 6 (Section 6.1, Proposition 1, Theorems 6, 7 and 8); and its revision arXiv:2306.03717v3, <https://arxiv.org/abs/2306.03717v3>, for footnote 2 and the appendix proofs of Theorems 6 to 8.
