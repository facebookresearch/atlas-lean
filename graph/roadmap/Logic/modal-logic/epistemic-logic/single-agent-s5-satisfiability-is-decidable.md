# Single-agent S5 satisfiability is decidable

**Theorem.** Let the set of agents be $\{a\}$ and the atoms countable and effectively indexed. There is an algorithm deciding, given an epistemic formula, whether it holds at some world of some S5 epistemic model.

## Depends on

- [Epistemic formulas](formula.md)
- [Epistemic models](model.md)
- [Is S5](is-s5.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Expansion

Ågotnes, van Ditmarsch and French use this, without proof, when they derive decidability of single-agent arbitrary announcement logic from its reduction to epistemic logic. An expansion should follow a settled source, such as a textbook treatment of the finite model property for S5. One route goes through [S5-provability via finite equivalence models](../filtration-and-the-finite-model-property/derivable-s5-iff-fin-valid-with.md) and [model existence for S5](../soundness-and-completeness-of-normal-modal-logic/satisfiable-s5.md): a formula is satisfiable exactly when its negation is not an S5 theorem, and that can be checked on finitely many finite models. These pages state the single-agent modal results for Kripke models; an expansion also needs their match with [epistemic models](model.md).

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), doi:10.1007/s11225-016-9657-0; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), Theorem 6.4 and its proof, pp. 40–41: decidability of the single-agent case, derived from the reduction to epistemic logic, as used there.
