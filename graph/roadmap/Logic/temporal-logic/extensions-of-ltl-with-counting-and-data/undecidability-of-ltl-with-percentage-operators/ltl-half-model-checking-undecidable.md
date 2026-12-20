# Model checking of LTL with past half over Kripke structures is undecidable

**Theorem (Bednarczyk and Michaliszyn).** The model-checking problem for $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ (written $\mathrm{LTL}_{\mathbf{F},\mathbf{Half}}$ in the source; see [LTL with percentage operators](../ltl-with-percentage-operators.md)) over finite total [Kripke structures](../../temporal-specification/kripke-structures-with-initial-states.md) is undecidable: there is no algorithm ([decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)) that, given a finite total Kripke structure $\mathcal{K}$ and an $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ formula $\varphi$ (with the set of atomic propositions not fixed in advance), decides whether some finite trace of $\mathcal{K}$ satisfies $\varphi$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability of LTL with past half is undecidable](ltl-half-satisfiability-undecidable.md)
- [Universal Kripke structure reduction from satisfiability to model checking](universal-kripke-structure-reduces-satisfiability-to-model-checking.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. Bednarczyk and Michaliszyn note (FoSSaCS 2021, printed Section 6.1, p. 92; arXiv:2007.01233v4, Section 4.2) that model checking of $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ formulas over flat Kripke structures is decidable, citing N. Decker, P. Habermehl, M. Leucker, A. Sangnier and D. Thoma, CONCUR 2017 (not read; unverified).

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.1 (printed numbering), Theorem 2, p. 92 (Section 4.2, Theorem 4.6 of arXiv:2007.01233v4).
