# Satisfiability of the general one-dimensional fragment is undecidable

Dropping the uniformity condition from the uniform one-dimensional fragment of first-order logic gives a fragment with an undecidable satisfiability problem.

**Theorem (Hella and Kuusisto).** The [satisfiability problem](satisfiability-problem-of-gf1.md) $\mathrm{Sat}(\mathrm{GF}_1) \subseteq \mathbb N$ of the [general one-dimensional fragment](general-one-dimensional-fragment.md) $\mathrm{GF}_1$, the set of codes of the sentences of $\mathrm{GF}_1$ over the vocabulary $\mathcal T$ that are true in some structure with a nonempty domain, is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): no multi-stack machine decides, given the code of a sentence of $\mathrm{GF}_1$ over $\mathcal T$, whether the sentence is satisfiable.

## Remarks

The source states: "Furthermore, we establish that minor modifications to the restrictions of the syntax of the one-dimensional fragment lead to undecidable formalisms. Namely, the two-dimensional and non-uniform one-dimensional fragments are shown undecidable." (abstract, p. 274), "We also show that if the uniformity condition is lifted, we obtain an undecidable logic." (Section 1, p. 275) and "This shows that if we lift either of the two principal syntactic restrictions of $\mathrm{UF}_1$, we obtain an undecidable formalism." (Section 5, p. 287). Of the tiling problem it uses it states "It is well known that this problem is undecidable ($\Pi^0_1$-complete)." (Appendix C, p. 290), citing no source.

The source's claims beyond the statement above. "The uniform one-dimensional fragment $\mathrm{UF}_1$ of first-order logic is obtained by restricting quantification to blocks of existential (universal) quantifiers that leave at most one free variable in the resulting formula. Additionally, a uniformity condition applies to the use of atomic formulae: if $n, k \geq 2$, then a Boolean combination of atoms $R(x_1, ..., x_k)$ and $S(y_1, ..., y_n)$ is allowed only if $\{x_1, ..., x_k\} = \{y_1, ..., y_n\}$. Boolean combinations of formulae with at most one free variable can be formed freely. We establish decidability of the satisfiability and finite satisfiability problems of $\mathrm{UF}_1$." (Section 1, p. 275); "**Corollary 4.8** The satisfiability and finite satisfiability problems of the one dimensional fragment are decidable." (Section 4, p. 286).

## Depends on

- [The satisfiability problem of the general one-dimensional fragment](satisfiability-problem-of-gf1.md)
- [General one-dimensional fragment of first-order logic](general-one-dimensional-fragment.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ℕ × ℕ tiling problem reduces to satisfiability of GF₁](tiling-reduces-to-gf1-satisfiability.md)
- [The ℕ × ℕ tiling problem](grid-tiling-problem.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: abstract, p. 274; Section 1, p. 275; Corollary 4.8, p. 286; Section 5, p. 287; and Appendix C, pp. 290–291 (the tiling problem and Proposition C.1 with its proof).
