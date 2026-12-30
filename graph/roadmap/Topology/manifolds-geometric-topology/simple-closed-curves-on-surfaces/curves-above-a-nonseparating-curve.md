# A curve above a nonseparating curve does not separate the double cover

Let $S$ be a closed connected oriented smooth surface and $C\subset S$ a smoothly embedded circle such that $S\setminus C$ is connected. Let $p:E\to S$ be a [double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md) with character $\phi_p$.

1. Let $\widetilde C$ be one of the circles above $C$, that is a connected component of $p^{-1}(C)$, and let $E'$ be the component of $E$ that contains it. Then $E'\setminus\widetilde C$ is connected. In particular, if $E$ is connected, then no circle above $C$ separates $E$.
2. $E\setminus p^{-1}(C)$ is connected if $\phi_p$ takes the value $1$ on some loop in $S\setminus C$. Otherwise it has exactly two components, and each of them is mapped homeomorphically onto $S\setminus C$ by $p$.

If $E$ is connected and $\phi_p$ vanishes on all loops in $S\setminus C$, then there are two circles above $C$, and they separate $E$ together although neither of them does alone.

## Depends on

- [The character of a double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md)
- [The circles above an embedded circle in a double cover](circles-above-a-circle-in-a-double-cover.md)

## Proof depends on

- [Connected double covers and nonzero characters](../../algebraic-topology/covering-spaces-and-quotient-coverings/connected-double-covers-and-nonzero-characters.md), for item 2, and for the shape of the cover above a tube around $C$
- [The fundamental group of the circle is infinite cyclic](../../algebraic-topology/homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md), for the tube
- [Cutting and pinching one curve](cutting-and-pinching-one-curve.md), for a tube around $C$
- [Lifting a concatenation of paths](../../algebraic-topology/homotopy-theory/homotopy-lifting-for-covering-spaces/lifting-a-concatenation-of-paths.md)

## Expansion

- Source check: compare with E.88(7–8) and its solution in Paulin's notes.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=289), Orsay M1, 2025–26, E.88(7–8), pp. 288–289, with the solution on pp. 294–296, for the lifts of a curve to double covers of a surface. The statement in this form is derived here.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, Theorem 1.38, p. 67, for covering spaces and their classification, as background.
