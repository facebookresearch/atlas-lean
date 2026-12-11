# Simulating a Turing machine in red triangles

The construction to be expanded is Margenstern’s simulation of a machine on a semi-infinite tape, started from a finite initial configuration. The initial configuration runs along a red triangle’s right leg. Paths descending from that leg carry the contents of tape squares; the signal carrying the current state travels between them on free rows. A free row is the part of a green or orange isocline inside the triangle that meets no leg of a red triangle contained in it.

## Expansion

Separate the geometric tiles from the machine-dependent tiles. For the former, account for the detection of free rows, synchronization across triangles, and the active seeds that force the construction without prescribing an initial tile (§§3.1–3.4, Lemmas 12–16). For the latter, account for each transition in Figure 17, distinguishing the signal reaching the base of a finite triangle from the blocking tile that represents the machine itself halting (§3.6.2).

## Depends on

- [Marked heptagonal tiles and the general tiling problem](marked-heptagonal-tiles.md)
- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Constructing interwoven triangles on the heptagrid](interwoven-triangle-construction.md)

## Sources

- Maurice Margenstern, [“The Domino Problem of the Hyperbolic Plane Is Undecidable: New Proof”](https://doi.org/10.25088/ComplexSystems.32.1.19), *Complex Systems* 32(1), 19–56 (2023), §3, pp. 41–42 (tape, paths, and free rows), §§3.1–3.5, pp. 43–48 (free rows, synchronization, and seeds), and §3.6, pp. 48–52 (geometric tiles and metatiles).
