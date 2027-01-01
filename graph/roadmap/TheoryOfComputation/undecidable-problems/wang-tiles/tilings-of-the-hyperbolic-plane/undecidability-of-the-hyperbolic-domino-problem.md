# The domino problem of the hyperbolic plane is undecidable

No algorithm decides whether a given finite set of tiles, all copies of the regular heptagon of the tiling $\{7,3\}$ with markings on their sides, tiles the hyperbolic plane with matching sides.

**Theorem (Margenstern).** There is no algorithm that, given a finite set of prototiles marked on their sides, decides whether the heptagrid admits a [tiling](heptagrid-and-its-marked-tilings.md) by copies of them admitted as defined there.

## Depends on

- [The heptagrid and its tilings by marked heptagons](heptagrid-and-its-marked-tilings.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting of a Turing machine reduces to tiling the heptagrid](turing-machines-in-heptagrid-tilings.md): applied to the machine $N$ of the halting page below, with its input words as data
- [Halting is undecidable for Turing machines on a semi-infinite tape](halting-on-a-semi-infinite-tape-is-undecidable.md): with the accepting state of $N$ as its halting state
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): along the computable map from input words to prototile sets

## Sources

- M. Margenstern, "The domino problem of the hyperbolic plane is undecidable: new proof", *Complex Systems* 32(1):19–56, 2023, doi:[10.25088/complexsystems.32.1.19](https://doi.org/10.25088/complexsystems.32.1.19); read in arXiv:2205.07317v2 ([arXiv](https://arxiv.org/abs/2205.07317v2)), whose numbering is used: Theorem 1 (stated in the introduction, p. 2), with its proof in Sections 2 and 3 closed by Lemma 20 (p. 41). The published article, read in the journal's PDF as well, states the theorem as Theorem 1 (p. 20), with its proof closed by Lemma 18 (p. 52). Its introduction (pp. 1–2) recalls that Robinson raised the question for the hyperbolic plane in 1971 and proved the origin-constrained version undecidable there in 1978.
- M. Margenstern, "The domino problem of the hyperbolic plane is undecidable", *Theoretical Computer Science* 407(1–3):29–84, 2008, doi:[10.1016/j.tcs.2008.04.038](https://doi.org/10.1016/j.tcs.2008.04.038) (not read; unverified), the first proof, with a different tiling, obtained in 2007 and published in 2008, as recalled in the paper above (pp. 2, 43).
