# Universal cover of a linear genus-one gluing

**Theorem (Paulin, §9.1.3, 2023 midterm, Exercise I(7), p. 371).** Let $D^2$ be the closed unit disk in $\mathbb C$ and $S^1=\partial D^2$ its boundary. For $B\in SL_2(\mathbb Z)$, a $2\times 2$ integer matrix of determinant one, let $X_B$ be the quotient of two copies of $D^2\times S^1$ obtained by gluing the first boundary to the second by $\widehat B$. Here $\widehat B$ acts by left multiplication on column vectors in $\mathbb R^2/\mathbb Z^2$, identified with $S^1\times S^1$ by $(s,t)\bmod\mathbb Z^2\mapsto(e^{2\pi i s},e^{2\pi i t})$, with the disk angle first. Suppose

$$
A=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in SL_2(\mathbb Z),\qquad c>0,\qquad S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$

In particular, $a,b,c,d$ are integers and $ad-bc=1$. The maps $(w,z)\mapsto(wz^{-d},z^c)$ on the first solid torus and $(w,z)\mapsto(wz^a,z^c)$ on the second descend to a $c$-sheeted universal covering $X_S\to X_A$.

## Proof

The circle map $z\mapsto z^c$ has $c$ sheets. Each piece map is its product with the identity on the disk, preceded by a homeomorphism: multiplication of the disk coordinate by $z^{-d}$ or $z^a$, respectively. The inverse twists multiply by $z^d$ and $z^{-a}$.

Write $P_1,P_2$ for the first and second piece maps. On the boundary, $\widehat S(w,z)=(z^{-1},w)$ and $\widehat A(w,z)=(w^az^b,w^cz^d)$. The identity $ad-bc=1$ gives

$$
\widehat A(P_1(w,z))=(w^az^{-1},w^c)=P_2(\widehat S(w,z)).
$$

This equality makes the quotient map well defined. Both piece maps preserve $|w|$, so they send boundary to boundary and interior to interior. In radial collars of the two seams, use the first boundary torus as the seam coordinate and give the two halves opposite signs of the collar parameter. The boundary identity then makes the descended map the product of the boundary covering $P_1|_{\partial(D^2\times S^1)}$ with the identity on the collar parameter. An inverse branch of the boundary covering, crossed with that identity, pastes the two local inverses continuously across the seam. Thus the descended map is a local homeomorphism there as well as in the interiors.

An interior fiber has $c$ points by the piece calculation. On the seam the $c$ preimages in the first boundary pair with the $c$ preimages in the second under $\widehat S$. The space $X_S$ is Hausdorff: the gluing relation is closed on the compact Hausdorff disjoint union, being the union of the diagonal, the graph of $\widehat S$, and its transpose. At any target point, take pairwise disjoint local-homeomorphism neighborhoods of its $c$ preimages and intersect their images. Over this common neighborhood the $c$ inverse branches exhaust each fiber, proving that the map is a $c$-sheeted covering.

The images of the two solid tori in $X_S$ are path-connected and meet along the seam, so $X_S$ is path-connected. Its meridian winding is $1$, so the genus-one fundamental-group calculation gives $\pi_1(X_S)=1$. The covering is therefore universal.

## Depends on

- [Closed unit disc in the complex plane](../classification-of-surfaces/closed-unit-disc.md)
- [Model space of the two-torus](../fragmentation-norms-on-surface-diffeomorphism-gr/torus-model.md)

## Proof depends on

- [Meridians in a genus-one gluing](meridians-in-a-genus-one-gluing.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=371), Orsay 2025–26, §9.1.3, 2023 midterm, Exercise I(1)–(4) and I(7), p. 371; [solutions to I(1)–(7), pp. 401–403](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=401). Printed and PDF pages agree.
