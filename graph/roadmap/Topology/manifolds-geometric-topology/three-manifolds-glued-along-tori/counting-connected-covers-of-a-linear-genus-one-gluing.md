# Counting connected covers of a linear genus-one gluing

**Theorem (generalizing Paulin, §9.1.3, 2023 midterm, Exercise I(5), via I(4), p. 371).** Let $D^2$ be the closed unit disk in $\mathbb C$ and $S^1=\partial D^2$ its boundary. Let $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in SL_2(\mathbb Z)$ be a $2\times 2$ integer matrix with $ad-bc=1$ and $c\ne 0$. Form $X_A$ by gluing the boundary of the first of two copies of $D^2\times S^1$ to that of the second by the map induced by left multiplication by $A$ on column vectors in $\mathbb R^2/\mathbb Z^2$. Use the identification $(s,t)\bmod\mathbb Z^2\mapsto(e^{2\pi i s},e^{2\pi i t})$ with $S^1\times S^1$, taking the disk angle first. Here a connected covering is a surjective covering map with connected total space, so the empty covering is not counted. Every connected covering of $X_A$ is regular, and the number of isomorphism classes of connected coverings over $X_A$ is the number of positive divisors of $|c|$.

Paulin’s Exercise I(5) asks only for the number of connected regular (Galois) coverings when $c=72$. The general count follows from the fundamental group in I(4).

## Proof

The two solid tori are path-connected and meet along the seam, so $X_A$ is path-connected. Away from the seam, points have arbitrarily small open ball neighborhoods in the interior of a solid torus. Along the seam, gluing the two boundary collars gives neighborhoods that are products of small open disks in the seam with open intervals. Thus $X_A$ is locally path-connected and semilocally simply connected.

The genus-one gluing calculation gives $\pi_1(X_A)\cong\mathbb Z/c\mathbb Z$. Covering-space classification identifies the isomorphism classes of connected coverings with conjugacy classes of subgroups. Here the group is abelian, so each subgroup is normal and its conjugacy class contains only that subgroup. Hence every connected covering is regular. For each positive divisor $m$ of $|c|$, the residue class of $|c|/m$ generates the unique subgroup of order $m$, and there are no subgroups of other orders. This gives one isomorphism class per positive divisor. In I(5), $72=2^3\cdot 3^2$, so the exponents of $2$ and $3$ in a divisor give $(3+1)(2+1)=12$ choices.

## Depends on

- [Closed unit disc in the complex plane](../classification-of-surfaces/closed-unit-disc.md)
- [Model space of the two-torus](../fragmentation-norms-on-surface-diffeomorphism-gr/torus-model.md)

## Proof depends on

- [Meridians in a genus-one gluing](meridians-in-a-genus-one-gluing.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=371), Orsay 2025–26, §9.1.3, 2023 midterm, Exercise I(4)–(5), p. 371; [solutions to I(1)–(7), pp. 401–403](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=401). See also §2.11, *Revêtements galoisiens*. Printed and PDF pages agree.
