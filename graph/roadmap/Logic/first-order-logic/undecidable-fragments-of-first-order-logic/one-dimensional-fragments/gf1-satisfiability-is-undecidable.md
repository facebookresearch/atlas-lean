# Satisfiability of the general one-dimensional fragment is undecidable

Dropping the uniformity condition from the uniform one-dimensional fragment of first-order logic gives a fragment with an undecidable satisfiability problem.

**Theorem (Hella and Kuusisto).** The [satisfiability problem](satisfiability-problem-of-gf1.md) $\mathrm{Sat}(\mathrm{GF}_1) \subseteq \mathbb N$ of the [general one-dimensional fragment](general-one-dimensional-fragment.md) $\mathrm{GF}_1$, the set of codes of the sentences of $\mathrm{GF}_1$ over the vocabulary $\mathcal T$ that are true in some structure with a nonempty domain, is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md): no multi-stack machine decides, given the code of a sentence of $\mathrm{GF}_1$ over $\mathcal T$, whether the sentence is satisfiable.

## Remarks

The source's abstract says that small changes to the syntactic restrictions of the one-dimensional fragment give undecidable logics, namely the two-dimensional and the non-uniform one-dimensional fragments (p. 274), and Section 5 concludes that dropping either of the two main restrictions on the syntax of $\mathrm{UF}_1$ gives an undecidable logic (p. 287). It calls the tiling problem it reduces from well known to be undecidable, indeed $\Pi^0_1$-complete, citing no source (Appendix C, p. 290).

The source's claims beyond the statement above. In the uniform one-dimensional fragment $\mathrm{UF}_1$, quantifiers come only in blocks of existential (or universal) quantifiers after which at most one variable is free; formulae in which at most one variable is free combine under Boolean connectives without restriction; and, by the uniformity condition, atoms $R(x_1, \ldots, x_k)$ and $S(y_1, \ldots, y_n)$ with $n, k \geq 2$ may occur in one Boolean combination only when $\{x_1, \ldots, x_k\} = \{y_1, \ldots, y_n\}$ (Section 1, p. 275). Satisfiability and finite satisfiability of $\mathrm{UF}_1$ are decidable (Section 1, p. 275; Corollary 4.8, Section 4, p. 286).

## Depends on

- [The satisfiability problem of the general one-dimensional fragment](satisfiability-problem-of-gf1.md)
- [General one-dimensional fragment of first-order logic](general-one-dimensional-fragment.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ℕ × ℕ tiling problem reduces to satisfiability of GF₁](tiling-reduces-to-gf1-satisfiability.md)
- [The ℕ × ℕ tiling problem](grid-tiling-problem.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: abstract, p. 274; Section 1, p. 275; Corollary 4.8, p. 286; Section 5, p. 287; and Appendix C, pp. 290–291 (the tiling problem and Proposition C.1 with its proof).
