# Displacement and axes of an isometry

Let $g$ be a bijective isometry of a nonempty complete CAT(0) metric space $X$. How far does it move a point, and does some point move least? Write $D(x)=d(x,gx)$, $L=\inf_{x\in X}D(x)$, and $M=\{x:D(x)=L\}$. If $L=0$ and $M$ is nonempty, then $g$ fixes a point of $X$ (*elliptic*). If $L>0$ and $M$ is nonempty, then $g$ is *axial*. If the infimum is not attained, the isometry is *parabolic*, even if $L>0$. Use Euclidean triangle comparison. In a geodesic metric space this is equivalent to the quadrilateral condition by Berg and Nikolaev’s Theorem 6, for which Sato gives an alternative proof (Theorem 1.1).

An axis is an isometric copy of the entire real line on which $g$ acts by a nonzero translation. Preserving a line is not enough: a reflection preserves its line but has a fixed point. An ideal point, in contrast to a point of $X$, is a class of unit-speed rays, two rays being equivalent when their distance at equal times is bounded over all forward time.

## Finding the points of least displacement

Moving both ends of the pair $(x,gx)$ to $(y,gy)$ changes their distance by at most $d(x,y)+d(gx,gy)=2d(x,y)$. If $c$ joins $x$ to $y$ at constant speed, compare $c$ and $gc$ at the same fraction $t$ of their lengths. Convexity of distance in a CAT(0) space gives $D(c(t))\le(1-t)D(x)+tD(y)$. Thus all sublevels are closed and convex, including $M=\{D\le L\}$. For a translation of a Euclidean space $D$ is constant, not strictly convex.

If $g^m x=x$ with $m\ne0$, the cyclic orbit of $x$ has at most $|m|$ points because $g$ is invertible. Apply Cartan's bounded-orbit theorem: the finite orbit has a unique circumcentre, which $g$ must fix because it permutes the orbit. A half-turn of the plane fixes the origin, although its square fixes every point. One does not need the whole cyclic group of transformations to be finite.

## Straightening the orbit

Suppose $D(x)=L>0$ and let $u$ be the midpoint from $x$ to $gx$. In the triangle with vertices $x,gx,g^2x$, the two side midpoints satisfy

$$L\le d(u,gu)\le \tfrac12 d(x,g^2x)\le L.$$

The first bound holds because $u$ itself is a point of the space. Thus $d(x,g^2x)=2L$: the consecutive orbit segments form one straight segment through $gx$. Translating this equality through all integer iterates removes every corner. Parametrising by arclength with $c(nL)=g^nx$ gives a local geodesic, and a CAT(0) local geodesic minimises on every compact subinterval. Hence $d(c(s),c(t))=|s-t|$ on all of $\mathbb R$. Uniqueness of segments gives $gc(t)=c(t+L)$ also between iterates.

Conversely suppose $g$ shifts an isometric line by $s\ne0$. For $p$ on that line, any $y\in X$, and any positive integer $n$,

$$n|s|=d(p,g^np)\le 2d(p,y)+d(y,g^ny)\le 2d(p,y)+nD(y).$$

Divide by $n$ and let $n$ grow: $|s|$ is a lower bound **everywhere**, attained all along the line. This proves the criterion: in the axial case, $M$ is exactly the union of the axes. Orient two axes in the direction of translation. The distance between the points at time $t$ on the two lines is convex in $t$ and $L$-periodic, hence constant. In particular the lines have finite Hausdorff distance and their forward ends agree, as do their backward ends.

## When the infimum is missed

Suppose $X$ is proper, meaning that its closed bounded balls are compact. Choose $x_n$ with $D(x_n)\le L+1/n$. If $M$ is empty, continuity precludes any convergent subsequence. Thus $r_n=d(o,x_n)\to\infty$ for any $o\in X$, although $D(x_n)$ stays bounded. Take the unit-speed segments $c_n$ from $o$ to $x_n$. On each fixed time interval they eventually take values in one compact ball and are 1-Lipschitz. Diagonal extraction gives a locally uniform limit $c$, still distance-realising at every pair of times, hence a ray. At time $t$ the segment is at fraction $t/r_n$. Convexity bounds its displacement by $(1-t/r_n)D(o)+(t/r_n)D(x_n)$. Passing to the limit gives $d(c(t),gc(t))\le D(o)$ for every $t\ge0$: the ideal point of $c$ is fixed. This uses properness of the **space**, not of the action.

In the upper half-plane of curvature $-1$, horizontal motion $z\mapsto z+1$ has displacement $2\operatorname{arsinh}(1/(2\operatorname{Im}z))$. It is always positive but tends to zero at increasing height. On the square-sum product with $\mathbb R$, take $(z,r)\mapsto(z+1,r+a)$ with $a\ne0$. The squared displacement is the square of the hyperbolic displacement plus $a^2$. Its infimum is $a^2$, never attained: the translation length is $|a|$ but there is no axis. For fixed $z$, the two rays $(z,t)$ and $(z,-t)$ have distance $2t$ from each other yet each stays a constant distance from its own translate. Thus even a proper space can have several fixed ideal points without a translating line.

Completeness alone does not give the limiting ray. On the real Hilbert space $\ell^2(\mathbb Z)$, let $Ue_j=e_{j+1}$ and $T x=Ux+e_0$. The orbit of zero satisfies $\|T^n0\|=\sqrt n$, so it is unbounded and $T$ has no fixed point. Its first $n$ points average to a point moved by $\|T^n0\|/n=1/\sqrt n$ (the difference telescopes by affinity). The infimum is zero. A ray's direction would have to be a unit vector fixed by $U$ to define a fixed ideal point; a shift-invariant sequence is constant and no nonzero constant is square-summable.

## Isometries of a compact quotient in negative curvature

Let $X$ be a complete, simply connected, connected Riemannian manifold with strictly negative sectional curvature. Suppose a group $\Gamma$ acts freely by isometries, only finitely many group elements move any given compact set to meet itself, and $\Gamma C=X$ for some compact $C\subset X$. For $g\in\Gamma$ put $L_g=\inf_x d(x,gx)$.

Paulin’s E.72 gives a nonempty, convex, $g$-invariant set of minimisers for each $g$. For $g\ne1$, $L_g>0$, and there is a unique geometric axis: it has an arclength parametrisation $c$ satisfying $gc(t)=c(t+L_g)$, unique up to shifting the parameter. Every nontrivial abelian subgroup of $\Gamma$ is infinite cyclic.

## Depends on

- [CAT(0) metric spaces](is-catzero.md)
- [Distance-realising segments](../../geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Geodesic rays parametrised by arclength](../almost-geodesic-completeness/is-geodesic-ray-from.md)

## Proof depends on

- [Local geodesics with specified speed](../../geodesics-in-metric-spaces/local-and-closed-geodesics/is-geodesic-on-with-speed.md): the local condition at a join; global minimisation here uses CAT(0) comparison.
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](../../../geometric-group-theory/cat-0-groups/cat-0-geometry-and-flat-torus/cat-0-comparison-and-metric-convexity.md)
- [Cartan fixed-point theorem in complete CAT(0) spaces](../../../geometric-group-theory/cat-0-groups/cat-0-geometry-and-flat-torus/cartan-fixed-point-theorem-cat0.md)
- [Translation axes and minimal displacement set of a hyperbolic CAT(0) isometry](cat0-hyperbolic-isometry-axes.md)

## Expansion

- Prove that on a complete simply connected Riemannian manifold with [sectional curvature bounded above](../../../differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature-le.md) by $\kappa < 0$, the angle sum of every nondegenerate geodesic quadrilateral is strictly less than $2\pi$ (Paulin, *Groupes et géométries*, 2026–27, Exercise E.72, solution (3), p. 375).
- Prove that if $X$ is a proper complete CAT(0) space and $g$ is a parabolic isometry of $X$, then $g$ fixes at least one ideal point $p \in \partial_\infty X$ (Fujiwara, Shioya, and Yamagata 2004, arXiv:math/0308274, Section 3.1, Proposition 3.1, pp. 869–870).
- Prove that there exists a parabolic isometry of a proper complete CAT(0) space fixing more than one ideal point in $\partial_\infty X$ (Fujiwara, Shioya, and Yamagata 2004, arXiv:math/0308274, Section 3.1, example after Proposition 3.1, p. 870).

## Related topics

- [Centraliser of a subset of a group](../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Flat triangle equality](when-a-comparison-triangle-is-flat.md)
- [Shortest geodesics in a free homotopy class](../../../differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/shortest-geodesics-in-a-free-homotopy-class.md)
- [Centralisers in word-hyperbolic groups](../../../geometric-group-theory/hyperbolic-groups/centralizers-in-hyperbolic-groups.md)

## Sources

- Frédéric Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=363), Paris-Saclay / Institut Polytechnique de Paris, 2026–27, E.72(1)–(4), pp. 363–364, and [solution, pp. 375–376](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=375) (attainment, axis and abelian subgroups in the compact-quotient setting).
- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), 2026–27, pp. 332–334 (distance convexity, Proposition 3.62 and Corollary 3.63), pp. 336–337 (translation length and Proposition 3.69 on axes), §3.7.1 and Exercise E.58, p. 346.
- B. Duchesne, [*Groups and Amenability*, “Amenability and non-positive curvature”](https://www.imo.universite-paris-saclay.fr/~bruno.duchesne/enseignement/groups_and_amenability/amenability-and-non-positive-curvature.html), Proposition 4.4, Lemma 4.7, Lemma and Proposition 4.9: convex distance, the midpoint construction and the invariant end of nested sublevels.
- K. Fujiwara, T. Shioya and S. Yamagata, [*Parabolic isometries of CAT(0) spaces and CAT(0) dimensions*](https://arxiv.org/pdf/math/0308274), §§3.1–3.2, printed pp. 868–870 (PDF pp. 8–10), especially Proposition 3.1 and the product example following it.
- Y. Wu, [*Translation Lengths of Parabolic Isometries of CAT(0) Spaces and Their Applications*](https://archive.ymsc.tsinghua.edu.cn/pacm_download/400/9484-s12220-017-9824-1.pdf), p. 376 (PDF p. 2): horizontal motion in the upper half-plane with and without a translation factor.
- S. R. B. Poulsen, [*A gentle introduction to CAT(0) spaces*](https://arxiv.org/html/2406.09883v2), v2 of the Aarhus University project report, Proposition 4(1)–(2): uniqueness of segments and why a local geodesic is global.
- T. Sato, [*An alternative proof of Berg and Nikolaev’s characterization of CAT(0)-spaces via quadrilateral inequality*](https://www.math.kyoto-u.ac.jp/preprint/2008/08sato.pdf), Theorem 1.1 and §2, preprint pp. 1–3 (the CAT(0) convention).
