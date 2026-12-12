# The eight polyominoes tile the plane exactly when the Wang tiles do

**Lemma (Yang and Zhang).** Let $W$ be a nonempty finite set of [Wang tiles](../wang-tiles-and-valid-tilings.md) and $P(W)$ its
[eight simulating polyominoes](eight-polyominoes-simulating-wang-tiles.md): a meat, a jaw, a filler, three teeth and two
links. Then $P(W)$ tiles the plane by translations, in the sense of
[translational tilings](translational-tilings-by-finitely-many-tiles.md) (translations only, each polyomino used any
number of times), if and only if $W$ admits a valid tiling of the plane.

The source's proof shows that every tiling of the plane by $P(W)$ follows one pattern (its Figure 9). Fillers, teeth and
links carry bumps of the same shape and cannot tile the plane by themselves, so a tiling uses the jaw or the meat; since
only the T-shaped bumps of the meat match the T-shaped dents of the jaw, it uses the meat. Each meat is held by two jaws,
one from the northwest and one from the southeast. A jaw holds at most $n-1$ of the meat's $n$ simulated tiles, while the T-shaped bumps leave at most
one outside, so exactly one simulated tile of each meat lies outside the jaws, and the meat may choose which. Fillers and
teeth fill the holes inside the jaws. The dents of the simulated tile left outside can only be continued by links to the
simulated tiles of other meats, and the lengths of the links force each link to join a normal dent of one meat to a
deeper dent of another. By the color encoding, two simulated tiles joined by links carry the same color on the joined
sides, so the simulated tiles outside the jaws form a valid tiling by $W$, and conversely a valid tiling by $W$ gives a
tiling by $P(W)$ in this pattern.

## Depends on

- [Eight polyominoes simulating a Wang tile set](eight-polyominoes-simulating-wang-tiles.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

None.

## Sources

- C. Yang, Z. Zhang, "Translational tiling with 8 polyominoes is undecidable", *Discrete & Computational Geometry*
  75(4):1048–1059, 2026, doi:[10.1007/s00454-024-00706-1](https://doi.org/10.1007/s00454-024-00706-1). Numbering of the
  version read, arXiv:2403.13472v1 (titled "A proof of Ollinger's conjecture: undecidability of tiling the plane with a
  set of 8 polyominoes"): the proof of Theorem 3 in Section 2, from the description of the jaw (at most $n-1$ simulated
  tiles inside it, at most one outside) to its last paragraph, which concludes that the set of $8$ polyominoes can tile
  the plane if and only if the corresponding set of Wang tiles can; Figure 9 (the tiling pattern) and Figure 10 (the
  local placement of teeth).
