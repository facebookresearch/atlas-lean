# Local sabotage satisfiability is undecidable

No algorithm decides, given a formula of $\mathcal{ML}(\langle sb\rangle)$, whether it is true
at some world of a nonempty, single-relation Kripke model. The language permits only
$\langle sb\rangle$ as a relation-changing diamond in addition to the basic modal
connectives. The diamond performs deletion of an existing edge leaving the current world and
then moves to the other endpoint.

**Reduction.** The starting problem is [monomodal memory logic satisfiability](monomodal-memory-satisfiability-undecidable.md).
The [local sabotage reduction](memory-to-local-sabotage.md) represents remembering a world by
removing both edges between that world and a spy point.

## Depends on

- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../kripke-semantics/kripke-model.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Monomodal memory logic satisfiability is undecidable](monomodal-memory-satisfiability-undecidable.md)
- [Memory satisfiability reduces to local sabotage satisfiability](memory-to-local-sabotage.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, accepted PhD thesis, Universidad Nacional de Córdoba, 2014 ([thesis PDF](https://meals-project.eu/sites/default/files/thesis_0.pdf)): §5.1, Definitions 5.1.1 and 5.1.3, Proposition 5.1.2 and Theorems 5.1.4–5.1.5, pp. 54–57.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §2, Definitions 1–3, pp. 3–4; §4, Theorem 2, p. 6.
