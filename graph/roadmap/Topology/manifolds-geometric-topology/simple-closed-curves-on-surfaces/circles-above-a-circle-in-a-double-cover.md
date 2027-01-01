# The circles above an embedded circle in a double cover

Let $X$ be a Hausdorff space, $p:E\to X$ a [double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md) and $C\subseteq X$ the image of an injective continuous map from the circle. Let $\phi_p(C)\in\mathbb Z/2$ be the value of the character of $p$ on $C$, traversed once.

1. If $\phi_p(C)=1$, then $p^{-1}(C)$ is homeomorphic to a circle, and $p:p^{-1}(C)\to C$ is, in suitable coordinates, the map $z\mapsto z^2$ of the unit circle in $\mathbb C$.
2. If $\phi_p(C)=0$, then $p^{-1}(C)$ is the disjoint union of two circles, both open and closed in it, and $p$ maps each of them homeomorphically onto $C$.

Let $d$ be the degree of the map of a circle $\widetilde C$ above $C$ to $C$, that is $d=2$ in the first case and $d=1$ in the second. Orient $C$, and orient $\widetilde C$ so that this degree is positive. Then $p_*[\widetilde C]=d\,[C]$ in $H_1(X;\mathbb Z)$.

If $X$ is a smooth surface and $C$ is a smoothly embedded circle, then $E$ has a unique smooth structure for which $p$ is a local diffeomorphism, and the circles above $C$ are smoothly embedded.

## Depends on

- [The character of a double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md)
- [Integral singular homology](../aspherical-homology-4-spheres/int-homology.md)

## Proof depends on

- [Recognizing a path lift](../../algebraic-topology/homotopy-theory/homotopy-lifting-for-covering-spaces/recognizing-a-path-lift.md), for the uniqueness of lifts
- [A covering space of a Hausdorff space is Hausdorff](../../algebraic-topology/covering-spaces-and-quotient-coverings/t2-space.md)
- [Homeomorphisms from a compact space to a Hausdorff space](../../compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md)
- [First homology is the abelianized fundamental group](../../algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-h1-abelianization.md), for the class of $\widetilde C$

## Expansion

- Source check: compare with E.88(7) and its solution in Paulin's notes.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=289), Orsay M1, 2025–26, E.88(7–8), pp. 288–289, with the solution on pp. 294–296, for the lifts of a curve to double covers of a surface. The statement in this form is derived here.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, Theorem 1.38, p. 67, for covering spaces and their classification, as background.
