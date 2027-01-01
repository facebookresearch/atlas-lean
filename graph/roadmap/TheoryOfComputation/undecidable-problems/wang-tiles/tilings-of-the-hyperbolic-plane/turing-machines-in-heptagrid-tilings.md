# Halting of a Turing machine reduces to tiling the heptagrid

For every Turing machine on a semi-infinite tape and every input written in its letters, admitted copies of an explicit finite set of marked heptagonal prototiles tile the heptagrid exactly when the machine does not halt on that input.

**Lemma (Margenstern).** Let $M$ be a Turing machine on a semi-infinite tape, with $\ell$ letters and a program of exactly $I$ instructions, and let $D$ be data written with the letters of $M$, of length $|D|$. Then there is a set $P_{M,D}$ of $240 + 7I + 12\ell + |D|$ prototiles marked on their sides, computable from $M$ and $D$, such that the heptagrid admits a [tiling](heptagrid-and-its-marked-tilings.md) by admitted copies of the prototiles of $P_{M,D}$ (as defined there) if and only if $M$, started on the data $D$, does not halt.

## Depends on

- [The heptagrid and its tilings by marked heptagons](heptagrid-and-its-marked-tilings.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Informally uses

- [A non-periodic tiling of the heptagrid by 157 prototiles](non-periodic-tiling-of-the-heptagrid.md)

## Expansion

A good expansion states as pages the $232$ prototiles that force the interwoven triangles with their isoclines, mark the free rows and synchronise the latitudes (Lemma 19, Section 3.5.1), how many free rows a red triangle has (Lemma 13, Section 3.1), the synchronisation of the signals (Lemma 14, Section 3.2), the density of active seeds (Lemmas 15 to 18, Section 3.4), and the meta-tiles simulating $M$ (Section 3.5.2), with a page defining Turing machines on a semi-infinite tape, their data and their halting, as the statement uses them.

## Sources

- M. Margenstern, "The domino problem of the hyperbolic plane is undecidable: new proof", *Complex Systems* 32(1):19–56, 2023, doi:[10.25088/complexsystems.32.1.19](https://doi.org/10.25088/complexsystems.32.1.19); read in arXiv:2205.07317v2 ([arXiv](https://arxiv.org/abs/2205.07317v2)), whose numbering is used: the simulation scenario and the halting tile (Section 3, p. 29), the restriction to a semi-infinite tape (Section 3.3, p. 35), Lemma 19 (p. 39), the meta-tiles and the data (Section 3.5.2, pp. 39–41), and Lemma 20 with its count (p. 41). The published article, read in the journal's PDF as well, states the lemma as Lemma 18 (p. 52), with the 232 prototiles as Lemma 17 (p. 50). Lemma 20 (p. 41) takes $\ell$ to be the number of letters of $M$; the itemized count before it and the definitions after that count take $\ell$ to be the number of states.
