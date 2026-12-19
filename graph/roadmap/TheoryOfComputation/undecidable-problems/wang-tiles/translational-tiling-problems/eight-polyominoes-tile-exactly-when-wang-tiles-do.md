# Eight polyominoes tile the plane exactly when a given Wang tile set does

**Theorem (Yang and Zhang).** There is an algorithm that, given a finite set $W$ of
[Wang tiles](../wang-tiles-and-valid-tilings.md) whose edges carry at least two different colors, outputs a set $P(W)$ of
eight polyominoes such that $P(W)$ tiles the plane by translations, in the sense of
[translational tilings](translational-tilings-by-finitely-many-tiles.md) (translations only, each polyomino used any
number of times), if and only if $W$ admits a valid tiling of the plane.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

None.

## Expansion

The proof follows Ollinger's framework: an arbitrary finite set of Wang tiles is encoded in a single *meat* polyomino, so
that a fixed number of polyominoes simulates any number of Wang tiles. The eight polyominoes are a meat, a jaw, a filler,
three teeth and two links. The simulated Wang tiles are aligned with the lattice rather than rotated by $\pi/4$, and the
colors are encoded by binary strings of normal and deeper dents on the sides of $9 \times 9$ blocks; links can only join a
normal dent to a deeper one, which forces adjacent simulated edges to carry equal colors.

A good expansion checks the construction against the published version of the source, and separates from the theorem
above a definition page for the eight polyominoes, stated for any number of tiles and of colors, with the shapes of the
jaw's dents, of the filler's bumps and of the teeth. It gives the proof of the theorem, including the step that forces
every tiling to use the meat.

## Sources

- C. Yang, Z. Zhang, "Translational tiling with 8 polyominoes is undecidable", *Discrete & Computational Geometry*
  75(4):1048–1059, 2026, doi:[10.1007/s00454-024-00706-1](https://doi.org/10.1007/s00454-024-00706-1). Numbering of the
  version read, arXiv:2403.13472v1 (titled "A proof of Ollinger's conjecture: undecidability of tiling the plane with a
  set of 8 polyominoes"): the proof of Theorem 3 in Section 2, whose last paragraph concludes that the set of $8$
  polyominoes can tile the plane if and only if the corresponding set of Wang tiles can, and Figures 3 to 10.
