# Ordinary quotients of quarter-turn screw groups

A screw motion can act freely even when its linear part is a rotation. The product of screws about different axes can instead fix an entire line. This distinction determines which orbit projection is a covering.

Use oriented Euclidean three-space and compose the following maps from right to left:

$$x(a,b,c)=(a+2,-c,b),\qquad y(a,b,c)=(c,b+2,-a),\qquad z(a,b,c)=(-b,a,c+2).$$

Write $\Gamma=\langle x,y,z\rangle$ and $\Gamma'=\langle x^4,y^4,z\rangle$, and denote their ordinary orbit spaces by $X$ and $X'$ respectively. Both actions are proper. Each element has the form $v\mapsto Rv+t$, with $R$ one of finitely many signed permutation matrices of determinant one and $t\in 2\mathbb Z^3$. For a compact set $K$, only finitely many such translations lie in $K-RK$, as required for a translate of $K$ to meet $K$. The fourth powers of the three generators translate by eight units along the respective axes. Both groups therefore contain the normal lattice of translations $L=8\mathbb Z^3$, and both quotients are compact images of the torus $\mathbb R^3/L$.

## Expansion

1. **The free quotient and its least torus cover.** Verify freeness for $\Gamma'$ and use the local orbit neighborhoods to identify the projection onto $X'$ as an ordinary universal Riemannian covering of a closed orientable flat three-manifold with nonabelian fundamental group $\Gamma'$. Identify $L$ as the full translation subgroup, exhibit the four-sheeted torus cover, and rule out all covers of smaller degree by a three-torus.
2. **A cube with interior identifications.** Prove that the projection onto $X$ is not a covering. Construct its finite $\Delta$-complex with one simplex for each $\Gamma$-orbit of strictly nested flags of cells of the side-two cubic tiling. Show that identifying only the outer faces of a single cube misses identifications in its interior.
3. **The two fundamental groups of the full action.** Establish the surjection from $\Gamma$ to the ordinary fundamental group of $X$ and show that the images of fixed-point elements kill all three generators, giving $\pi_1(X)=1$. Separately identify the fundamental group of the global quotient orbifold with $\Gamma$.
4. **The ordinary manifold and its homology.** Use the local stabilizer quotients to identify the links as quotients of the unit sphere by finite rotation groups, and prove those quotients are spheres. Deduce that $X$ is a closed orientable three-manifold and that its integral singular homology is $\mathbb Z$ in degrees zero and three and zero in every other nonnegative degree.

## Why the quotients differ

Conjugation by $z$ sends $x^4$ to $y^4$ and $y^4$ to $x^{-4}$. Since the two horizontal translations commute, each element of $\Gamma'$ can be written as $x^{4i}y^{4j}z^r$. The change in height is $2r$, which determines $r$; removing $z^r$ then determines $i,j$ from the horizontal displacement. A fixed point forces all three integers to be zero. Thus small balls project isometrically on the free side, and their translates give the sheets of the covering. Its simply connected total space is $\mathbb R^3$; the deck transformations include the noncommuting pair $z,x^4$. The linear part is trivial exactly when $4$ divides $r$, giving the index-four translation kernel and the cover $\mathbb R^3/L\to X'$.

Conversely, a finite torus cover gives a finite-index abelian subgroup $H$ of $\Gamma'$ by ordinary covering classification. The index of $H\cap L$ in $L$ is finite, so its vectors span three-space. Conjugation by an element of $H$ with linear part $R$ sends translation by $v$ to translation by $Rv$. It must fix each translation in $H\cap L$, hence $R$ is the identity and $H\subseteq L$. The cover degree is therefore $4[L:H]$. It is the spanning lattice, not torsion-freeness, that rules out a smaller degree.

For the full group the product $h=xzy$ sends $(a,b,c)$ to $(-b,a-2,c)$. It fixes the line $(1,-1,t)$ and identifies distinct points arbitrarily near it. Even the cube interior is folded: $c_0=hx$ sends $(a,b,c)$ to $(c,a,b)$: it takes $(1/2,0,0)$ to $(0,1/2,0)$ inside the cube $[-1,1]^3$. Although the generators and their inverses reach all six neighbouring cubes and hence the entire tiling, their identifications do not stop at the boundary.

Subdivide the tiling at the barycentres of its cells. Each simplex is a strictly nested flag of cells; their dimensions distinguish its vertices. An element preserving a flag fixes its simplex pointwise. Thus an open simplex embeds in the quotient, and its faces attach by deleting entries of the flag. One must take **orbits of whole flags**: the individual vertex orbits do not record which flags are equivalent. There are finitely many flags modulo $L$, hence only finitely many $\Gamma$-orbits of flags. Gluing one simplex for each of the latter by the induced face maps gives the orbit space, since it gives a compact space mapping continuously and bijectively onto the Hausdorff quotient.

Choose a vertex $b$ upstairs. A path from $b$ to $gb$ projects to a based loop; its class is independent of the path because three-space is simply connected. With loop product in travel order, following a path to $gb$ by the $g$-translate of one from $b$ to $kb$ gives multiplication in the order $gk$. Every based loop is represented by a quotient edge loop. Translate a representative of each successive edge so that it starts where the previous one ends: the final vertex lies over the starting vertex. This proves surjectivity from $\Gamma$ without assuming unique path lifting. If $g$ fixes $p$, go from $b$ to $p$ and return along the $g$-translate of the reversed path. Its projection retraces itself. Both $h$ and $c_0$ therefore die, as does $x=h^{-1}c_0$. Conjugating by $c_0$ cycles the coordinate axes and the generators, so $y,z$ die too. In contrast, the simply connected manifold upstairs is the universal **orbifold** cover with group $\Gamma$. There is no ordinary torus cover of $X$.

At a point upstairs a sufficiently small open ball meets only its translates by the finite stabiliser $F$. Centring at the point identifies $F$ with a subgroup of $\mathrm{SO}(3)$, and the local quotient is a radial cone neighbourhood with link $S^2/F$. The stabiliser of any direction acts by a finite cyclic group of rotations in the tangent disk; in polar coordinates the disk quotient is a disk by multiplying the angle by the group order. Thus the link is a connected compact surface without boundary. Refine a convex spherical triangulation by all its $F$-translates and subdivide by flags, choosing centres equivariantly. Counting simplex orbits dimension by dimension averages the Euler characteristics of the fixed sets: a setwise fixed simplex is fixed pointwise. The identity contributes the Euler characteristic of the sphere, namely two. Each nonidentity rotation fixes two directions; in the flag subdivision these are two vertices, with no fixed edges or faces. Hence the quotient surface has Euler characteristic two and is a sphere by surface classification.

The cone neighbourhoods give open three-balls. The quotient is Hausdorff and second countable (the orbit projection is open), and simple connectivity makes its orientation cover trivial. Degree-one Hurewicz gives $H_1(X;\mathbb Z)=0$. Since $H_0(X;\mathbb Z)=\mathbb Z$, universal coefficients give $H^1(X;\mathbb Z)=0$. Integral Poincaré duality now gives the claimed middle and top groups; the three-dimensional complex has no higher homology.

The face-pairing calculation in Paulin's worked solution concerns a different space. In its four oriented edge coordinates the cycle equation is $u_1-u_2+u_3-u_4=0$. Using the integral coordinates $(u_1,u_2-u_1,u_3-u_2)$ on this lattice, the three face boundaries have columns $(1,0,0)$, $(-1,2,0)$ and $(-1,0,2)$. Modulo the first column the others double the two remaining basis vectors. The boundary-only model therefore has first homology $(\mathbb Z/2)^2$. This does not change the final groups stated for the intended $X$: it explains why its ordinary homology needs a different argument.

## Depends on

- [Euclidean coordinate space](e.md)
- [Quarter-turn about the first axis](../../point-groups-and-crystal-tensors/spatial-point-group-matrices/rx90.md)
- [Quarter-turn about the second axis](../../point-groups-and-crystal-tensors/spatial-point-group-matrices/ry90.md)
- [Quarter-turn about the third axis](../../point-groups-and-crystal-tensors/spatial-point-group-matrices/rz90.md)
- [Quotient topology](../../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [The real torus](../../../../../../Dynamics/ergodic-theory/lax-approximation-theorem/torus.md)
- [Closed topological manifolds](../../../../../../Topology/manifolds-geometric-topology/closed-topological-manifold.md)
- [Integral singular homology](../../../../../../Topology/manifolds-geometric-topology/aspherical-homology-4-spheres/int-homology.md)

## Proof depends on


- [Orientation from the linear part of a Euclidean isometry](is-orientation-preserving-isom.md)
- [Burnside’s lemma for a uniform fixed-point count](../../../../../../GroupTheory/permutation-groups/finite-permutation-groups/card-add-mul-card-sub-one-eq-card-orbits.md)
- [Classification of compact surfaces](../../../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md)
- [First homology as abelianization](../../../../../../Topology/algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-h1-abelianization.md)
- [Poincaré duality for closed oriented manifolds](../../../../../../Topology/algebraic-topology/orientation-duality/poincare-duality-theorem.md)
- [Orbit projections are open](orbit-projection-is-open.md)
- [Finite group actions on Hausdorff spaces are discontinuous](finite-actions-are-discontinuous.md)
- [The local orbit space is a quotient by the point stabilizer](local-quotient-by-point-stabilizer.md)

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=177), ENS 2009–10, Exercise E.84, pp. 177–178 and solution pp. 189–192. The actions and face incidences come from this exercise; the flag construction distinguishes the full orbit relation from the boundary pairings on pp. 191–192.
- J. P. Rossetti and J. H. Conway, [*Hearing the platycosms*](https://arxiv.org/pdf/math/0311470v2#page=7), §5, pp. 7–8. The free example is their tetracosm with square horizontal periods eight and perpendicular screw step two.
- Jean Gallier and Jocelyn Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, vol. I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=675), author edition of 9 October 2025, §23.3, Proposition 23.16 and Theorems 23.17–18, pp. 675–676: the ordinary quotient covering and its metric for the **free** proper discrete isometric action.
- Ronald Brown and Philip J. Higgins, [*The fundamental groupoid of the quotient of a Hausdorff space by a discontinuous action of a discrete group is the orbit groupoid of the induced action*](https://arxiv.org/pdf/math/0212271v1), §§1–2, Propositions 1.5, 1.8 and 2.8(iii), pp. 3–6, 13–14. Small stabiliser-invariant balls are disjoint from their other translates, and paths with matching endpoints upstairs are homotopic there. The orbit-groupoid formula for a simply connected source thus gives the ordinary group modulo the subgroup normally generated by the stabilisers; the words that kill the generators here are specific to this example.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §1.3, Proposition 1.32 and Theorem 1.38 (cover degree and classification of connected covers); §2.1 (complexes of ordered simplices); Theorems 2A.1, 3.2 and 3.30 (degree-one Hurewicz, universal coefficients and closed-manifold duality).
