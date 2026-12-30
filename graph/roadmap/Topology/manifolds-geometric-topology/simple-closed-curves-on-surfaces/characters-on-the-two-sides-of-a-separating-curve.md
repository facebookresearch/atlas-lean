# Characters on the two sides of a separating curve

Let $S$ be a closed connected oriented smooth surface and $C\subset S$ a smoothly embedded circle such that $S\setminus C$ is not connected. Let $L$ and $R$ be the closures of the two components of $S\setminus C$, and let $h$ and $k$ be their genera. Take a base point on $C$. Restriction to the two sides is a bijection

$$
\operatorname{Hom}(\pi_1(S),\mathbb Z/2)\longrightarrow\operatorname{Hom}(\pi_1(L),\mathbb Z/2)\times\operatorname{Hom}(\pi_1(R),\mathbb Z/2),
$$

and the two factors on the right have $2^{2h}$ and $2^{2k}$ elements.

So $S$ has exactly $(2^{2h}-1)(2^{2k}-1)$ characters that are nonzero on both sides and $(2^{2h}-1)+(2^{2k}-1)$ that are nonzero on exactly one side. In particular a connected double cover of $S$ in which [no single circle above $C$ separates](curves-above-a-separating-curve.md) exists if and only if both sides have positive genus. If $C$ bounds a disc, then each of the two circles above $C$ separates every connected double cover.

## Depends on

- [Fundamental group at a base point](../../algebraic-topology/fundamental-group/fundamental-group.md)
- [The character of a double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md)
- [The two curves above a separating curve](curves-above-a-separating-curve.md)

## Proof depends on

- [Connected double covers and nonzero characters](../../algebraic-topology/covering-spaces-and-quotient-coverings/connected-double-covers-and-nonzero-characters.md)
- [Cutting and pinching one curve](cutting-and-pinching-one-curve.md), for a tube around $C$, for $[C]=0$ in the homology of each side and for the free fundamental groups of the sides, of ranks $2h$ and $2k$
- [First homology is the abelianized fundamental group](../../algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-h1-abelianization.md)
- [Seifert–van Kampen theorem for fundamental groupoids](../../not-yet-classified/van-kampen/seifert-van-kampen-fundamental-groupoid.md)
- [The fundamental group of the circle is infinite cyclic](../../algebraic-topology/homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md), for a tube around $C$

## Expansion

- Source check: compare with the cover glued from connected covers of the two sides in E.88(8) of Paulin's notes.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=289), Orsay M1, 2025–26, E.88(7–8), pp. 288–289, with the solution on pp. 294–296, for double covers with a given behaviour above a separating curve. The bijection and the counts are derived here.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, Theorem 1.38, p. 67, for covering spaces and their classification, as background.
