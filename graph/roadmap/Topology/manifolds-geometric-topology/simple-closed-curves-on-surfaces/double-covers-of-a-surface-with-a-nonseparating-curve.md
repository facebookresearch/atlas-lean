# Double covers with one and with two circles above a nonseparating curve

Let $S$ be a closed connected oriented smooth surface of genus $g$ and $C\subset S$ a smoothly embedded circle such that $S\setminus C$ is connected; so $g\ge1$. There are $2^{2g}-1$ nonzero homomorphisms $\phi:\pi_1(S)\to\mathbb Z/2$, and each is the [character](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md) of a connected double cover of $S$, which is unique up to isomorphism over $S$. So the numbers below count characters and also isomorphism classes over $S$ of connected double covers.

1. For $2^{2g-1}$ of them $\phi(C)=1$, and there is one circle above $C$, which is mapped to $C$ with degree two.
2. For the other $2^{2g-1}-1$ of them $\phi(C)=0$, and there are two circles above $C$.
3. Exactly one nonzero $\phi$ vanishes on every loop in $S\setminus C$. It belongs to the case 2, and in its double cover the two circles above $C$ separate the cover into two pieces when both are removed. In every other connected double cover the complement of all circles above $C$ is connected.
4. (Crosswise gluing.) Let $D\subset S$ be a smoothly embedded circle such that $S\setminus D$ is connected. Cut $S$ along $D$ to a compact surface $K$ with two boundary circles $D_-$ and $D_+$, and let $f:D_-\to D_+$ be the homeomorphism for which $K/(z\sim f(z))$ is $S$. In $K\times\{0,1\}$ identify $(z,i)$ with $(f(z),1-i)$ for $z\in D_-$ and $i\in\{0,1\}$. The result, with its projection to $S$, is a connected double cover of $S$, and the character of a smooth loop $\gamma:\mathbb R/\mathbb Z\to S$ that is transverse to $D$ is the number of elements of the finite set $\gamma^{-1}(D)\subset\mathbb R/\mathbb Z$ modulo two. So the crossings are counted by their parameter values, and repeated visits of $\gamma$ to the same point of $D$ count separately.

    There is a circle $D$ that crosses $C$ transversally in exactly one point, and for every such $D$ the complement $S\setminus D$ is connected and the cover belongs to the case 1. For $D=C$ the cover is the one of item 3.

In particular both cases occur for every such $C$: for $g=1$ there are two characters of the first kind and one of the second kind.

## Depends on

- [The character of a double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md)
- [The circles above an embedded circle in a double cover](circles-above-a-circle-in-a-double-cover.md)

## Proof depends on

- [Connected double covers and nonzero characters](../../algebraic-topology/covering-spaces-and-quotient-coverings/connected-double-covers-and-nonzero-characters.md)
- [Cutting and pinching one curve](cutting-and-pinching-one-curve.md), for a tube around $C$, for $H_1(S)\cong\mathbb Z^{2g}$, for the fact that $[C]$ is primitive, for the cut along a circle, and for a circle that crosses $C$ once
- [First homology is the abelianized fundamental group](../../algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-h1-abelianization.md)
- [Seifert–van Kampen theorem for fundamental groupoids](../../not-yet-classified/van-kampen/seifert-van-kampen-fundamental-groupoid.md), for the uniqueness in item 3
- [A curve above a nonseparating curve does not separate the double cover](curves-above-a-nonseparating-curve.md), item 2, for item 3

## Expansion

- Source check: compare with the two constructions in E.88(7) of Paulin's notes, which glue two copies of a cut surface crosswise.
- A good expansion has a separate page for the crosswise gluing of item 4.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=289), Orsay M1, 2025–26, E.88(7–8), pp. 288–289, with the solution on pp. 294–296, for the two constructions by crosswise gluing. The counts, item 3 and the statement on characters in item 4 are derived here.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, Theorem 1.38, p. 67, for covering spaces and their classification, as background.
