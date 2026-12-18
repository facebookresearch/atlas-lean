# Satisfiability and model checking of LTL with past majority are undecidable

**Theorem (Bednarczyk and Michaliszyn).** For the logic $\mathrm{LTL}_{\mathbf{F}}[\mathbf{M}]$ (written $\mathrm{LTL}_{\mathbf{F},\mathbf{PM}}$ in the source; see [LTL with percentage operators](../ltl-with-percentage-operators.md)), interpreted over nonempty finite words with the set of atomic propositions not fixed in advance, both the satisfiability problem and the model-checking problem over finite total [Kripke structures](../../temporal-specification/kripke-structures-with-initial-states.md) are undecidable (not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)).

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability of LTL with past half is undecidable](ltl-half-satisfiability-undecidable.md)
- [Model checking of LTL with past half over Kripke structures is undecidable](ltl-half-model-checking-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. Bednarczyk and Michaliszyn show in Section 7 (FoSSaCS 2021, pp. 96–97; Section 5 of arXiv:2007.01233v4) that restricting temporal operators or how percentage operators combine with negation and $\mathbf{G}$ restores decidability: satisfiability and model checking for $\mathrm{LTL}_{\mathbf{X},\mathbf{MFL},\mathbf{PM}}$ are NP-complete (Theorem 4, p. 96; Theorem 5.1 of arXiv:2007.01233v4), and satisfiability and model checking for $\mathrm{LTL}^{\%}$ (full LTL combined with non-nested positive percentage constraints $\mathbf{P}_{\bowtie k\%}\psi$ inside $\mathbf{F}$, without negation or enclosing $\mathbf{G}$) are decidable (Theorem 5, pp. 96–97; Theorem 5.2 and Corollary 5.3 of arXiv:2007.01233v4), with a NEXPTIME upper bound and a conjectured PSPACE-completeness (p. 97).

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.1 (printed numbering), Corollary 2, p. 92, and Section 7, Theorems 4–5, pp. 96–97 (Section 4.2, Corollary 4.7, and Section 5, Theorems 5.1–5.2 and Corollary 5.3 of arXiv:2007.01233v4).
