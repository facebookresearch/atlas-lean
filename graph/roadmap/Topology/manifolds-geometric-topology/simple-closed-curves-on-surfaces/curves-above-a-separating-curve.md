# The two curves above a separating curve

Let $S$ be a closed connected oriented smooth surface and $C\subset S$ a smoothly embedded circle such that $S\setminus C$ is not connected. Then $S\setminus C$ has two components; let $L$ and $R$ be their closures, which are compact connected surfaces with boundary $C$. Let $p:E\to S$ be a [double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md) with character $\phi$, and let $\phi_L$ and $\phi_R$ be its restrictions to loops in $L$ and in $R$.

There are always two circles $C_1$ and $C_2$ above $C$, each mapped homeomorphically onto $C$. Moreover:

1. If $\phi_L\ne0$ and $\phi_R\ne0$, then $E$ is connected, $E\setminus C_1$ and $E\setminus C_2$ are connected, and $E\setminus(C_1\cup C_2)$ has exactly two components.
2. If exactly one of $\phi_L$, $\phi_R$ is zero, then $E$ is connected, $E\setminus C_1$ and $E\setminus C_2$ have exactly two components each, and $E\setminus(C_1\cup C_2)$ has exactly three.
3. If $\phi_L=\phi_R=0$, then $\phi=0$, and $E$ is the disjoint union of two copies of $S$. Each copy contains one of the two circles, $E\setminus C_1$ and $E\setminus C_2$ have exactly three components each, and $E\setminus(C_1\cup C_2)$ has exactly four.

So the number of circles above $C$ does not tell whether one of them separates $E$.

## Depends on

- [The character of a double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md)
- [The circles above an embedded circle in a double cover](circles-above-a-circle-in-a-double-cover.md)

## Proof depends on

- [Connected double covers and nonzero characters](../../algebraic-topology/covering-spaces-and-quotient-coverings/connected-double-covers-and-nonzero-characters.md)
- [Cutting and pinching one curve](cutting-and-pinching-one-curve.md), for a tube around $C$, for the two sides of $C$ and for $[C]=0$ in the homology of each side
- [First homology is the abelianized fundamental group](../../algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-h1-abelianization.md)
- [Seifert–van Kampen theorem for fundamental groupoids](../../not-yet-classified/van-kampen/seifert-van-kampen-fundamental-groupoid.md), for item 3

## Expansion

- Source check: compare with the separating case in E.88(8) and its solution in Paulin's notes.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=289), Orsay M1, 2025–26, E.88(7–8), pp. 288–289, with the solution on pp. 294–296, for the lifts of a curve to double covers of a surface. The statement in this form is derived here.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, Theorem 1.38, p. 67, for covering spaces and their classification, as background.
