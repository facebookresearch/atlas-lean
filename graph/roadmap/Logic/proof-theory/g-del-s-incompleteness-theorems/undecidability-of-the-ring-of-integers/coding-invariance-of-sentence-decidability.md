# Decidability of a decision problem does not depend on the encoding

For a family of YES/NO decision problems whose inputs are mathematical objects encoded as finite binary strings, decidability (the existence of an algorithm terminating with the correct answer on every problem in the family) does not depend on which encoding is chosen, provided that a Turing machine can convert between two reasonable encodings of those objects.

The page reads Turing-machine decidability as [decidability by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Poonen introduces decision problems as families of YES/NO questions, takes algorithms to be Turing machines operating on finite binary strings, and observes that higher-level mathematical objects such as polynomials or finite simplicial complexes may be used as inputs without fixing an encoding whenever a Turing machine can convert between reasonable encodings (Section 2, pp. 1–2, and Remark 2.2, p. 2 of arXiv:1204.0299v2).

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Informally uses

- [Hilbert's tenth problem over a ring does not depend on the coding](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-tenth-decidable-congr.md)

## Expansion

Poonen's Remark 2.2 (p. 2) states encoding invariance informally for higher-level objects encoded as finite binary strings, without fixing formal hypotheses on the two codings or treating boundary cases. A good expansion rests on a settled source that states and proves coding invariance explicitly for natural-number codings of sets of first-order sentences (specifying injectivity, decidability of the set of valid codes, computable conversion functions between the two codings, and the boundary cases where the encoded set is empty or all of $\mathbb{N}$), reducing one encoded set to the other via [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md).

## Sources

- Bjorn Poonen, "Undecidable problems: a sampler", in J. Kennedy (ed.), *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241, <https://doi.org/10.1017/CBO9780511756306.015> (not read; unverified); read as arXiv:1204.0299v2 (25 October 2014), <https://arxiv.org/abs/1204.0299v2>: Section 2, pp. 1–2, and Remark 2.2, p. 2.
