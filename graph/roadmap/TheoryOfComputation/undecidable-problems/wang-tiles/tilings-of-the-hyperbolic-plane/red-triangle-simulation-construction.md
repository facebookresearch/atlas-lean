# Simulating a Turing machine in red triangles

The construction to be expanded is Margenstern’s simulation of a machine on a semi-infinite tape, started from a finite initial configuration. The initial configuration runs along a red triangle’s right leg. Paths descending from that leg carry the contents of tape squares; the signal carrying the current state travels between them on free rows.

## Expansion

For the geometric tiles, account for both the detection and the supply of free rows. Red triangles provide arbitrarily many free rows as the generation increases. With the analogous blue-signal rule a blue triangle has only one free row, its midline (§3.1, p. 43). A sufficiently large red triangle contains the whole finite initial configuration (§3.4, p. 47).

Separate synchronization across triangles (§3.2) from the active seeds that force the construction without prescribing an initial tile (§3.4, Lemmas 14–15; §3.5, Lemma 16, p. 48). For the machine-dependent tiles, account for each transition in Figure 17, distinguishing the signal reaching the base of a finite triangle from the blocking tile that represents the machine itself halting (§3.6.2).

## Depends on

- [Constructing interwoven triangles on the heptagrid](interwoven-triangle-construction.md)
- [Marked heptagonal tiles and the general tiling problem](marked-heptagonal-tiles.md)
- [Halting on a semi-infinite tape](semi-infinite-tape-halting.md)

## Proof depends on

- [Free rows in red trilaterals](free-rows-in-red-trilaterals.md)

## Sources

- Maurice Margenstern, [“The Domino Problem of the Hyperbolic Plane Is Undecidable: New Proof”](https://doi.org/10.25088/ComplexSystems.32.1.19), *Complex Systems* 32(1), 19–56 (2023), §3, pp. 41–42 (tape, paths, and free rows), §§3.1–3.5, pp. 43–48 (capacity, synchronization, and seeds), and §3.6, pp. 48–52 (geometric tiles and metatiles).
