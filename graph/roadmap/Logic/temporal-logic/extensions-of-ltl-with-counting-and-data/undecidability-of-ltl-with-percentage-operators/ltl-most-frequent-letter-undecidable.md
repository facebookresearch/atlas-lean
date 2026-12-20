# Satisfiability and model checking of LTL with most-frequent-letter are undecidable

**Theorem (Bednarczyk and Michaliszyn).** For the logic $\mathrm{LTL}_{\mathbf{F}}[\mathbf{MF}]$ (written $\mathrm{LTL}_{\mathbf{F},\mathbf{MFL}}$ in the source; see [LTL with percentage operators](../ltl-with-percentage-operators.md)), interpreted over nonempty finite words with the set of atomic propositions not fixed in advance, both the satisfiability problem and the model-checking problem over finite total [Kripke structures](../../temporal-specification/kripke-structures-with-initial-states.md) are undecidable (not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)).

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [State reachability for deterministic Minsky machines is undecidable](deterministic-minsky-machine-reachability-undecidable.md)
- [Minsky machine reachability reduces to satisfiability of LTL with most-frequent-letter](minsky-reachability-reduction-to-ltl-mfl.md)
- [Universal Kripke structure reduction from satisfiability to model checking](universal-kripke-structure-reduces-satisfiability-to-model-checking.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.3 (printed numbering), Theorem 3, p. 95 (Section 4.4, Theorem 4.17 of arXiv:2007.01233v4).
