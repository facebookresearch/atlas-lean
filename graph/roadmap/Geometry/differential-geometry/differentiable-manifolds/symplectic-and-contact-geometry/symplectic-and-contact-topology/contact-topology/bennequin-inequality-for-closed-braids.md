# Bennequin's inequality for closed braids

Orient $\mathbb R^3$ by an orthonormal frame $Oxyz$, with polar coordinates $\theta = \arctan(y/x)$ and $\rho = (x^2 + y^2)^{1/2}$. A *closed braid around the $z$-axis* is a link $T \subset \mathbb R^3$ (a finite collection of disjoint oriented embedded circles) that avoids the $z$-axis and along which $\theta$ is strictly increasing. Its *number of strands* $n(T)$ is the number of points of $T$ with a given value of $\theta$, and its *algebraic length* $c(T)$ is the sum of the signs of the crossings of the projection of $T$ on a plane perpendicular to the $z$-axis. Let $\chi(T)$ be the largest Euler characteristic of a compact oriented surface without closed components embedded in $\mathbb R^3$ with oriented boundary $T$ (a [Seifert surface](../../../../../../Topology/knot-theory/slice-genus-and-categorified-applications/seifert-surface-and-three-genus.md) of $T$, not necessarily connected). Then

$$
|c(T)| \le n(T) - \chi(T).
$$

## Depends on

- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](../../../../../../Topology/knot-theory/slice-genus-and-categorified-applications/seifert-surface-and-three-genus.md)

## Proof depends on

None.

## Expansion

- Prove that a closed braid around the $z$-axis, seen in $S^3 = \mathbb R^3 \cup \{\infty\}$, the unit sphere $x_1^2 + x_2^2 + x_3^2 + x_4^2 = 1$ of $\mathbb R^4$, is isotopic through closed braids with the same $n$, $c$ and $\chi$ to a link in one of the two solid tori bounded by the standard torus $x_1^2 + x_2^2 = x_3^2 + x_4^2 = 1/2$, transverse to every leaf of the Reeb foliation whose compact leaf is that torus (stated without proof in Bennequin, n° 9).
- Prove that the algebraic length of such a link is the linking number of the link with its translate along a constant direction of the frame $(x_3, x_4)$ (used without proof in Bennequin, n° 13).
- Prove that if a compact oriented surface $V$ without closed components, with oriented boundary such a link $T$, meets the foliation in the solid torus containing $T$ only in saddle tangencies and meets the other solid torus in a union of discs, each with a single centre tangency, then $-\chi(V) = A^+ + A^- - S^+ - S^-$, where $A^\pm$ count the saddle tangencies in the solid torus containing $T$ at which the orientations of $V$ and of the foliation agree or differ, and $S^\pm$ count the discs whose oriented boundary turns in the direction of increasing or decreasing $\theta$ (used without proof in Bennequin, n° 13).

## Sources

- D. Bennequin, *Entrelacements et équations de Pfaff*, Astérisque 107–108 (1983), 87–161, [Numdam](https://www.numdam.org/item/AST_1983__107-108__87_0/), Théorème 3 (n° 7, n° 8 and n° 13).
