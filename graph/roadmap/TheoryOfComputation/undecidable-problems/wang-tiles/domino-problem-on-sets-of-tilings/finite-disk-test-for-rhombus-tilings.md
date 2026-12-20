# The finite disk test for a rhombus tiling

Fix a rhombus shapeset, a sequence $F$ of forbidden geometric patterns, and a finite colored tileset $T$ on those shapes. Patterns are finite simply connected edge-to-edge patches up to translation. A patch has **minimal radius $n$** if its support contains a disk of radius $n$ centered at a patch vertex and removing any shape destroys this property.

The **rank-$n$ disk test** asks whether there exists a color-matching patch on $T$ of minimal radius $n$ whose color-erased pattern avoids the first $n$ forbidden patterns in $F$. It asks for a locally allowed patch, not for a patch already known to extend to a plane tiling.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)

## Proof depends on

None.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §2.1, after Definition 3 (minimal radius and rank), §2.2, after Definition 6, and §3.1, the disk test in the proof of Proposition 16 of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
