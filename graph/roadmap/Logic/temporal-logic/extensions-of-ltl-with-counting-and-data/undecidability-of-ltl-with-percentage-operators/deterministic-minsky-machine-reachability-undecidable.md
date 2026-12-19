# State reachability for deterministic Minsky machines is undecidable

**Theorem.** The state reachability problem for [deterministic Minsky machines](deterministic-minsky-machine-run.md) is undecidable: there is no algorithm ([decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)) that, given a deterministic Minsky machine $\mathcal{A} = (Q, q_0, \delta)$ and a state $q \in Q$, decides whether $\mathcal{A}$ reaches $q$.

## Depends on

- [Deterministic Minsky machines and transition runs](deterministic-minsky-machine-run.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 4, paragraph *Minsky machines*, p. 89 (Section 4 of arXiv:2007.01233v4), citing M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967 (not read; unverified).
