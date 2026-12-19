# Satisfiability of LTL with past half is undecidable

**Theorem (Bednarczyk and Michaliszyn).** The satisfiability problem for $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ (written $\mathrm{LTL}_{\mathbf{F},\mathbf{Half}}$ in the source; see [LTL with percentage operators](../ltl-with-percentage-operators.md)) over nonempty finite words is undecidable: there is no algorithm ([decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)) that, given an $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ formula $\varphi$ (with the set of atomic propositions occurring in $\varphi$ not fixed in advance), decides whether there exists a nonempty finite word $w$ over $2^{\mathrm{AP}}$ with $w \models \varphi$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [State reachability for deterministic Minsky machines is undecidable](deterministic-minsky-machine-reachability-undecidable.md)
- [Minsky machine reachability reduces to satisfiability of LTL with past half](minsky-reachability-reduction-to-ltl-half.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 4.1, Theorem 1, p. 92 (Section 4.1, Theorem 4.5 of arXiv:2007.01233v4).
