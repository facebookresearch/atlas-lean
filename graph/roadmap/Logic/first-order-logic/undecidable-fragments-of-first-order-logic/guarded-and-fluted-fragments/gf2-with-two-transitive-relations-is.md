# The two-variable guarded fragment with two transitive relations is undecidable

The sources below state that satisfiability and finite satisfiability are undecidable for two-variable guarded formulas in which two binary symbols must denote transitive relations, as soon as these symbols may occur outside guards. Their printed proofs leave a gap, named below.

**Claim (Kieroński).** Kieroński states that, for the [two-variable guarded fragment](two-variable-guarded-fragment.md) $\mathrm{GF}^2$ extended with two special binary symbols interpreted as transitive relations, both the satisfiability problem and the finite satisfiability problem are undecidable (p. 5 and Theorem 3, pp. 5–6). Kazakov (Theorem 5.1.2, p. 163) and, for a class of $\mathrm{GF}^2$ sentences, Pratt-Hartmann and Tendera (Corollary 27) state the same. None of these printed proofs establishes it: with Kazakov's grid sentence (Table 5.1), the reduction gives a finitely satisfiable sentence for a domino system that admits no tiling; the grid sentence of Pratt-Hartmann and Tendera (formulas (28)–(36)) does not have the models that their proof uses; and Kieroński's proof is a sketch that does not carry out the step at which both of these constructions fail. The Expansion describes the three constructions, and [issue 51828](https://github.com/facebookresearch/atlas-lean/issues/51828) records the failing steps, with witnesses for the first two.

The overview in Kieroński and Tendera also credits Kazakov (doctoral thesis, 2006) with this result. With a single transitive relation both problems are 2ExpTime-complete (satisfiability: Kieroński; finite satisfiability: Kieroński and Tendera). With any number of transitive relations that occur only as guards, satisfiability is 2ExpTime-complete (Szwast and Tendera; Kieroński).

## Depends on

- [Two-variable guarded fragment](two-variable-guarded-fragment.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Periodic quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/periodic-quadrant-tiling-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Three printed proofs reduce tiling problems through a $\mathrm{GF}^2$ sentence over the two transitive relations that forces a grid:

- Kazakov (thesis, Section 5.1.3, pp. 161–163) conjoins a sentence GRID (Table 5.1) with the sentence TILING of a domino system (Figure 3.1, p. 76) and states that the conjunction is (finitely) satisfiable if and only if the domino system admits a (periodic) tiling, from which he derives his Theorem 5.1.2. GRID labels the rows of the grid with a pattern of period four, and Table 5.1 prints the conditional conjuncts that turn $S$-edges into $T$-edges and back for two of the four pairs of adjacent rows of that pattern.
- Pratt-Hartmann and Tendera (Section 4.1) build a sentence $\varphi_{\mathrm{grid}}$ (formulas (28)–(36)) over two transitive relations $T_1, T_2$ and unary local address predicates $c_{i,j}$; they state that the structure of their Fig. 4 on $\mathbb Z^2$ and its quotients over the toroidal grids $\mathbb Z_{4m} \times \mathbb Z_{4n}$ are models of it, and with the tiling formulas (39) and (40) they derive their Theorem 26, for two-variable fluted logic with equality and two transitive relations, and Corollary 27, for its intersection with the guarded fragment.
- Kieroński (proof of Theorem 3, pp. 5–6) states the lemma he uses (Lemma 1) without proof and gives his sentence $\varphi$ by its shape and examples.

A complete expansion adds a page for a grid sentence, from a source whose construction is checked, that reduces the quadrant tiling problem to satisfiability and its periodic variant to finite satisfiability. The decidability of an extension depends on the number and kind of special relations, and on whether they may occur outside guards.

## Sources

- E. Kieroński, "Results on the guarded fragment with equivalence or transitive relations", in *Computer Science Logic (CSL 2005)*, Lecture Notes in Computer Science 3634, Springer, 2005, pp. 309–324, doi:[10.1007/11538363_22](https://doi.org/10.1007/11538363_22); read in the author's copy of the final version (16 numbered pages, cited by those page numbers) at <https://ii.uni.wroc.pl/~kiero/csl05.ps>: Section 1 with Table 1 (pp. 1–3) and Section 4 (pp. 4–6), Theorem 2, Lemma 1, Theorem 3 and the Remark after its proof.

- E. Kieroński and L. Tendera, *Finite satisfiability of the two-variable guarded fragment with transitive guards and related variants*, *ACM Transactions on Computational Logic* 19(2), Article 8, 2018, doi:[10.1145/3174805](https://doi.org/10.1145/3174805). Numbering of the version read, arXiv:1611.03267v3: Section 1 and Table I (the rows for two transitive relations and for one transitive relation).
- Y. Kazakov, *Saturation-based decision procedures for extensions of the guarded fragment*, doctoral thesis, Universität des Saarlandes, 2006; read in the author's copy at <https://www.cs.ox.ac.uk/people/yevgeny.kazakov/publications/theses/Kazakov06Phd.pdf>: Section 3.4 (domino problems, pp. 76–77) and Sections 5.1.2 and 5.1.3 (pp. 160–163) with Figure 5.3, Table 5.1 and Theorem 5.1.2.
- I. Pratt-Hartmann and L. Tendera, "The fluted fragment with transitive relations", *Annals of Pure and Applied Logic* 173(1), 2022, article 103042, doi:[10.1016/j.apal.2021.103042](https://doi.org/10.1016/j.apal.2021.103042); read in the publisher's open-access full text, which has no page numbers and whose numbering is used: Section 1 (the remark on the two-variable guarded fragment with two transitive relations), the opening of Section 4 (Propositions 23 and 24) and Section 4.1 (formulas (28)–(40), Lemma 25, Theorem 26 and Corollary 27). [arXiv:2006.11169v1](https://arxiv.org/abs/2006.11169v1), the only arXiv version, numbers these formulas (24)–(36), the propositions 22 and 23, and the results Lemma 24, Theorem 25 and Corollary 26 (pp. 28–32).
