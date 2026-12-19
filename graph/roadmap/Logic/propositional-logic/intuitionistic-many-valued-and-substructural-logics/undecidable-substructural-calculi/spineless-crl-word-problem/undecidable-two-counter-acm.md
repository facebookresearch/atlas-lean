# Existence of an and-branching two-counter machine with undecidable acceptance

There exists a fixed [and-branching $2$-counter machine](and-branching-counter-machines.md) $\tilde{\mathtt{M}} = (\mathtt{R}_2, \mathtt{Q}, \mathtt{P}, q_f)$ (having no $q_f$-instructions) such that membership in $\mathrm{Acc}(\tilde{\mathtt{M}})$ is undecidable.

Here elements of $A_{\tilde{\mathtt{M}}}$ are coded by natural numbers via an effective Gödel numbering under which extracting the state and register exponents and forming joins and products are computable and the set of codes is decidable; a subset is decidable when the set of codes of its members is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and undecidable otherwise.

## Depends on

- [And-branching counter machines](and-branching-counter-machines.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decomposition of and-branching counter machine acceptance](acm-acceptance-decomposition.md)
- [Some multi-stack machine has an undecidable halting set](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [Two-counter machines are universal](../../../../../TheoryOfComputation/computability/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 3, Theorem 3.2 of arXiv:2005.00645v1.
- Patrick Lincoln, John Mitchell, Andre Scedrov, and Natarajan Shankar, "Decision problems for propositional linear logic", *Annals of Pure and Applied Logic* 56(1–3):239–311, 1992, doi:10.1016/0168-0072(92)90075-B (not read; unverified); read as the authors' copy dated September 13, 1994 (<https://www.csl.sri.com/papers/lmss90/lmss90.pdf>, 89 pp.): Section 3.4.1, Lemma 3.4, pp. 33–35 (the zero-test elimination from two-counter machines; the lemma itself is stated over all machines, for acceptance from the initial ID).
