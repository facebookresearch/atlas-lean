# Cutting and pinching one curve

Cutting a surface along a circle keeps two copies of the circle. Pinching it leaves just one point. A meridian of a torus illustrates the difference: the cut is an annulus, but the pinch has a two-dimensional homology class.

## Two boundary circles, one seam

Let $S=\Sigma_g$ be a closed connected oriented smooth surface of genus $g$, and let $C$ be the image of a smooth embedding of the circle in $S$. Reparametrising does not change the cut or the quotient. An orientation of the circle does matter for its integral class: reversing it negates $[C]$.

Choose a metric and rotate the positive unit tangent along the circle by a right angle. This gives a nowhere-zero normal field, hence a tube with coordinates $(z,t)$ in which $C$ is the middle circle. Remove a smaller **open** annulus about the middle. The remaining compact surface $K$ has two boundary circles, each with coordinate $z$. Matching equal values of $z$ reverses their induced boundary orientations. The half-collars on opposite sides of the match make a full collar, so the identification recovers the marked surface $(S,C)$. By contrast, *deleting* $C$ leaves an open surface: its two half-open collars retract to their outer rims, so the complement retracts onto $K$.

Write $\Sigma_{u,b}$ for an oriented surface of genus $u$ with $b$ boundary circles. Every component of $K$ meets a rim, since gluing the rims must recover a connected surface. Gluing in an annulus along circles adds zero to Euler characteristic. Thus $\chi(K)=2-2g$. Classification and the formula $\chi(\Sigma_{u,b})=2-2u-b$ give just two possibilities:

- If $C$ separates, the pieces are $\Sigma_{h,1}$ and $\Sigma_{k,1}$ with $h+k=g$. Their order is immaterial. The ordinary groups of $K$ are $H_0=\mathbb Z^2$ and $H_1=\mathbb Z^{2g}$.
- Otherwise $K$ is $\Sigma_{g-1,2}$, so $g\geq 1$. Now $H_0=\mathbb Z$ and $H_1=\mathbb Z^{2g-1}$.

Here and below homology has integer coefficients. In either cut, $H_i(K)=0$ for $i\geq 2$: each component has nonempty boundary and is a disc with $2u+b-1$ bands, with a graph spine of that rank. Its fundamental group is free on the same number of generators.

## What the homology class detects

If the curve separates, the oriented triangles on one side give a chain with boundary the oriented curve up to sign. Thus $[C]=0$. Conversely, if $K$ is connected, choose matching points on its two rims. Join them by an embedded arc whose interior avoids the boundary: take a simple edge path after triangulation, push any boundary segments inside, and straighten the ends in the collars. After the match this arc closes to a circle $D$ crossing $C$ transversely once. Algebraic intersection with $D$ takes $[C]$ to $1$ after a choice of sign. It gives a left inverse to the map from $\mathbb Z$ sending $1$ to $[C]$. Thus the class is primitive, not just nonzero.

A null-homotopic circle therefore separates. If both sides have positive genus, the oriented boundary on each side represents a product of commutators of distinct handle generators, up to inversion and conjugacy. It is a nonempty cyclically reduced word in a free group and has infinite order. Van Kampen on the two sides thickened by collars gives their amalgamated free product over the seam group. Since both boundary maps are injective, the normal form in an amalgam embeds that group in the result. The seam cannot be null-homotopic. Hence a circle is null-homotopic exactly when it bounds a disc. A disc boundary and a waist between two handles both have class zero; the class tests separation, not the whole isotopy class. Closedness and orientability matter: the core separates an annulus but generates its first homology, and a Möbius core has a one-sided tube.

## What survives the pinch

Let $Q=S/C$ identify *all* of $C$ to one point $v$. To build this space from $K$, first collapse each rim to its own point. The collar at a collapsed rim becomes a cone on a circle, hence a disc. Now identify the two cap points. This has exactly the equivalence relation of gluing and then pinching; both are compact Hausdorff quotient models. A small punctured neighbourhood of $v$ has two branches, not the one of a surface chart.

If the cut disconnected $S$, the result is homeomorphic to $\Sigma_h\vee\Sigma_k$. Otherwise it is homeomorphic to one $\Sigma_{g-1}$ with two **distinct** points identified. Its *homotopy type* is $\Sigma_{g-1}\vee S^1$: triangulate the cap points as vertices and attach an interval joining them. Collapsing that interval gives the two-point identification and is a homotopy equivalence because the interval is a contractible CW subcomplex. Alternatively move one attaching point along a path to the other. Homotopic attaching maps for the endpoints give homotopy equivalent cell attachments, and now the interval adds a circle. This comparison does not say the latter wedge is the quotient as a topological space.

The tube retracts onto $C$, so the good-pair comparison identifies $H_i(S,C)$ with reduced homology of $Q$. The pair sequence contains the exact segment

$$
0\longrightarrow H_2(S)\longrightarrow H_2(S,C)\xrightarrow{\partial} H_1(C)\xrightarrow{i_*} H_1(S)\longrightarrow H_1(S,C)\longrightarrow 0.
$$

At the left the map sends the fundamental cycle to its relative class. The boundary map takes a relative cycle to its boundary on $C$; the next arrow sends the oriented generator to $[C]$ in $\mathbb Z^{2g}$. The last zero follows because inclusion is an isomorphism on $H_0$. In particular $H_0(S,C)=0$, whereas ordinary $H_0(Q)=\mathbb Z$.

- In the separating case the two oriented side chains give relative generators. Their boundaries are opposite generators of $H_1(C)$, and their sum is the image of the fundamental class. Thus $H_2(Q)=\mathbb Z^2$ and $H_1(Q)=\mathbb Z^{2g}$. Van Kampen on the wedge gives $\pi_1(Q)\cong\pi_1(\Sigma_h)\ast\pi_1(\Sigma_k)$.
- Otherwise $i_*$ is split injective by intersection with $D$. Hence $\partial=0$, $H_2(Q)=\mathbb Z$ and $H_1(Q)=\mathbb Z^{2g}/\mathbb Z[C]\cong\mathbb Z^{2g-1}$. The interval calculation gives $\pi_1(Q)\cong\pi_1(\Sigma_{g-1})\ast\mathbb Z$.

Both quotients have zero homology above degree two. The sphere equator cuts into two discs and pinches to two spheres wedged together. A primitive torus slope cuts to an annulus and pinches to a space of type $S^2\vee S^1$; a disc boundary on the same torus instead gives $S^2\vee T^2$. In genus two, pinching a nonseparating circle gives fundamental group $\mathbb Z^2\ast\mathbb Z$, not its abelianisation $\mathbb Z^3$. None of these quotients is made by deleting finitely many points from the original surface.

## Expansion

- Construct the compact cut along the image of a smooth embedded circle and recover the marked surface by matching its two boundary copies.
- Determine the genera, Euler characteristic and ordinary integral homology of the cut from whether it is connected.
- Characterise separation by vanishing of the integral class, prove primitivity in the other case, and characterise a null-homotopic circle by a disc side.
- Identify the ordinary pinch with a wedge of capped components or a capped surface with two points identified; determine its homotopy type.
- Compute the inclusion and boundary maps in the pair sequence and deduce the quotient’s homology and fundamental group, including the nonseparating genus-two case.

## Depends on

- [Integral singular homology](../aspherical-homology-4-spheres/int-homology.md)
- [Fundamental class of an oriented manifold](../../algebraic-topology/orientation-duality/fundamental-class.md)
- [Relative singular homology](../../algebraic-topology/homology-cohomology/singular-homology-theory/singular-homology/relative-homology.md)
- [Free product of groups](../../../GroupTheory/free-groups/free-products/free-product.md)

## Proof depends on

- [Classification of compact surfaces](../classification-of-surfaces/classification-of-surfaces.md)
- [The pair sequence](../../algebraic-topology/homology-cohomology/singular-homology-theory/singular-homology/homology-long-exact-sequence-pair.md)
- [Reduced homology of a good-pair quotient](../../algebraic-topology/homology-cohomology/singular-homology-theory/singular-homology/good-pair-quotient-homology.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=288), Orsay M1, 2025–26, §§7.1–7.3 (collars, presentations and classification); E.88(1–4, 6), pp. 288–289, [solution, pp. 292–294](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=292). The 2023 final I(1, 4), pp. 372–373 and 406–410, gives the torus with two points identified. Printed and PDF page numbers coincide.
- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=141), ENS M1, 2009–10, E.55, pp. 141–142 (unmarked groups); [E.78](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=175), pp. 175–176 and 185 (a nonseparating genus-two pinch). Printed and PDF page numbers coincide.
- Benson Farb and Dan Margalit, [*A Primer on Mapping Class Groups*, version 5.0](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf#page=48), §1.3, pp. 38–42 (PDF 48–52); §6.2, Proposition 6.2, pp. 173–174 (PDF 183–184), on primitive classes.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=24), Proposition 0.17, pp. 15–16 (PDF 24–25), and [Proposition 2.22](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=133), p. 124 (PDF 133), for the two different quotient comparisons.
