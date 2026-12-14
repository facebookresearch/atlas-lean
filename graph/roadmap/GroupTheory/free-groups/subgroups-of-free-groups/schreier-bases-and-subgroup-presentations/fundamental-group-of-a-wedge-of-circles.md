# The fundamental group of a wedge of circles is free with basis the loops given by the circles

Let $I$ be an index set and for each $i \in I$ let $S^1_i$ be a circle with a chosen basepoint $x_i$. Let $W$ be the wedge sum of the $S^1_i$, that is, the quotient of the disjoint union $\bigsqcup_{i \in I} S^1_i$ in which all the $x_i$ are identified to a single point $w$, taken as basepoint. For each $i \in I$, let $f_i$ be the loop in $W$ based at $w$ given by the $i$-th circle.

Then the [fundamental group](../../../../Topology/algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group.md) $\pi_1(W, w)$ is a [free group](../../free-group.md) with free basis the homotopy classes $[f_i]$ for $i \in I$.

## Depends on

- [Free group](../../free-group.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../../../../Topology/algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group.md)

## Proof depends on

- [The fundamental group of the circle is infinite cyclic](../../../../Topology/algebraic-topology/homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md)
- [Seifert van Kampen fundamental Groupoid universal Property](../../../../Topology/not-yet-classified/van-kampen/seifert-van-kampen-fundamental-groupoid.md)

## Expansion

- Prove the group form of the van Kampen theorem (Hatcher, Theorem 1.20) used here: for a cover of a space by path-connected open sets through the basepoint whose pairwise and triple intersections are path-connected, the fundamental group is the free product of their fundamental groups modulo the relations from the pairwise intersections.
- Prove that the free product of a family of infinite cyclic groups is a free group with basis their generators.

## Sources

- A. Hatcher, [*Algebraic Topology*, Chapter 1](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf), Cambridge University Press (2002), §1.2, Example 1.21, pp. 43–44.
