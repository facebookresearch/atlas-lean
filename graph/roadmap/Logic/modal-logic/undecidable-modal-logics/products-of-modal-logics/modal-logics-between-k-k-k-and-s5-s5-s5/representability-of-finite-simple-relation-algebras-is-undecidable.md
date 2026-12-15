# Representability of finite simple relation algebras is undecidable

No algorithm decides, for every finite simple relation algebra, whether it is representable: there is no function $f : \mathbb{N} \to \mathbb{N}$ computed by a multi-stack machine, in the sense of [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), such that, for every finite simple relation algebra $\mathfrak{A}$ whose universe is $\{0, \dots, m - 1\}$ for some $m \ge 1$, $f(\ulcorner \mathfrak{A} \urcorner) = 1$ if and only if $\mathfrak{A}$ is representable.

Here relation algebras, simplicity and representability are as on [Relation algebras, simple relation algebras and their representations](relation-algebras.md). The page assumes that such an algebra is given by the tables of its operations, coded by a natural number $\ulcorner \mathfrak{A} \urcorner$ through a fixed computable coding.

## Remarks

The source states: "In the proofs we will use the following result of Hirsch–Hodkinson [7]: (∗) It is undecidable whether a finite simple relation algebra is representable." (p. 2), with the footnote: "In [7] this statement is not claimed for finite simple relation algebras, but for finite relation algebras in general only. However, this implies the result also for finite simple relation algebras, by taking subdirect decompositions. Or, in another way: the relation algebras constructed in the proof of [7] are clearly simple, thus the proof therein works for simple relation algebras as well." (p. 2, footnote 1).

Hirsch and Hodkinson state: "Theorem 8. The problem of deciding whether a finite relation algebra is representable or not is undecidable." (Hirsch and Hodkinson, p. 1423).

## Depends on

- [Relation algebras, simple relation algebras and their representations](relation-algebras.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 1, statement (∗) and footnote 1, p. 2.
- R. Hirsch and I. Hodkinson, "Representability is not decidable for finite relation algebras", *Transactions of the American Mathematical Society* 353(4), 2001, pp. 1403–1425, [doi:10.1090/S0002-9947-99-02264-3](https://doi.org/10.1090/S0002-9947-99-02264-3); read in the published version, as the [Internet Archive copy of the AMS PDF](https://web.archive.org/web/20190502070342/https://www.ams.org/journals/tran/2001-353-04/S0002-9947-99-02264-3/S0002-9947-99-02264-3.pdf) captured on 2 May 2019: Section 3, pp. 1406–1407 (the tiling problem with a special tile, reduced to representability), and Theorem 8, p. 1423.
