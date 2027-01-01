# Branching-time ALC with rigid roles is undecidable over general TBoxes

For each of $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF},\mathsf{AG}}$ and $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF}^{<},\mathsf{AG}^{<}}$ with rigid roles, the following problem is undecidable: given a concept $C$ and a finite general TBox $\mathcal T$ of that fragment, is there a [temporal interpretation](ctl-dl-interpretation.md) satisfying $\mathcal T$ at every time node and realizing $C$ at the root? No role is required to be transitive. The reduction uses at most one rigid role and no other role in the concept or TBox.

The proof in Section 3 reduces [root satisfiability with a transitive rigid role](transitive-rigid-role-undecidability/satisfiability-with-one-transitive-rigid-role-undecidable.md) to this problem by [simulating transitivity with a general TBox](ctl-alc-transitivity-tbox-reduction.md).

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [TBox semantics and root satisfiability](ctl-dl-tbox.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability with one transitive rigid role is undecidable](transitive-rigid-role-undecidability/satisfiability-with-one-transitive-rigid-role-undecidable.md)
- [A general TBox can simulate a transitive rigid role](ctl-alc-transitivity-tbox-reduction.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF p. 3 (§2, root satisfiability and global TBoxes) and pp. 3–4 (§3, Theorems 1–2 and the proof of Theorem 2, including the single-role reduction); see also pp. 12–13 (Appendix A, proof of Theorem 2).
