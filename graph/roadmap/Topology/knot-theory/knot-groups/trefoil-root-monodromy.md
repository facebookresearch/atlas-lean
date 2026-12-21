# Root monodromy of the trefoil complement

The three roots of a cubic can return in a different order even when its coefficients return to their starting values. For the family $X^3+pX+q$ this gives an action of the trefoil group: the simple-root coefficient space retracts onto a sphere with that knot removed. A sheet can remember just one root or an entire ordering. These two choices have different symmetries.

Write $U=\{(p,q)\in\mathbb C^2:4p^3+27q^2\ne0\}$. This excludes precisely the cubics with a repeated root. Under $z=p/3$ and $w=iq/2$ the excluded curve becomes $z^3=w^2$. Intersect it with the sphere $|z|^2+|w|^2=2$: since $|z|^3=|w|^2$, the radii must both be one. The intersection is the trefoil $K$ on the product torus, parametrised by $(u^2,u^3)$ with inverse $u=w/z$. Write $M$ for the complement of $K$ in this sphere. The Euclidean knot complement is a different space: stereographic projection from a point of $M$ identifies it with $M$ minus that point. This puncture does not change the fundamental group. Indeed, adding a small open ball back to the punctured connected three-manifold attaches a simply connected set along a punctured ball, which retracts onto a two-sphere; van Kampen gives the isomorphism.

To move a coefficient pair onto $M$, scale $(z,w)$ to $(t^2z,t^3w)$. The unique positive scale is determined by $t^4|z|^2+t^6|w|^2=2$: the left side increases from zero to infinity and has positive derivative at the solution, so the solution varies continuously. The squared moduli are nonnegative and not both zero; either coordinate can vanish. Interpolating the scale from $1$ to $t$ stays off the curve, since $z^3-w^2$ scales by the sixth power. It fixes $M$ pointwise.

Over $(p,q)$ a point of $B$ records one root, whereas a point of $A$ records an ordered triple $(x_1,x_2,x_3)$. A centred triple determines $p$ by summing the three pairwise products and $q=-x_1x_2x_3$. Around any simple cubic take three disjoint small discs, one about each root. On their boundary circles a sufficiently small coefficient perturbation is smaller in modulus than the original polynomial. Rouché's theorem keeps exactly one root in each disc; shrinking the discs gives continuity of each local label. Thus one can choose any of three local labels, or any of their six orders. Once the first is marked only two orders remain. All three maps are covers without branching on their indicated bases.

The centring equation cuts out a complex two-plane. Between two distinct ordered triples with no collisions, the complex line through them meets each collision diagonal in at most one point. A path on the line can avoid those finitely many points. This proves path connectedness upstairs, and the two surjections give it downstairs. It also explains what survives restriction: at every stage of the radial deformation, scaling each root by the current factor $s$ scales its coefficients by $(p,q)\mapsto(s^2p,s^3q)$. It preserves orderings, marks and distinctness, so gives compatible strong deformation retractions of the total spaces onto the inverse images of $M$. Those images are path connected and inherit the same local sheets by restriction.

At $b=(-1,0)$ label the roots by their values $-1,0,1$. For $0\le v\le1$, put $u=e^{i\pi v}$ and $a=u^2$. Hold $1$ fixed and let the other roots be $(-1-u)/2,(-1+u)/2$; alternatively hold $-1$ fixed and use $(1-u)/2,(1+u)/2$. The coefficient paths both have $p=-(3+a)/4$; their respective constant terms are $(a-1)/4$ and $(1-a)/4$. Both close at $b$, and their discriminant is $-4p^3-27q^2=a(9-a)^2/16$, never zero. The displayed root paths therefore give the actual lifts: the first loop swaps $-1$ and $0$, the second $0$ and $1$. These swaps generate all six permutations. With loop products read rightmost path first, taking lift endpoints gives a homomorphism to $S_3$. For the sphere complement use the retraction image of $b$ and transport its labels by the same radial scaling. The retracted loops then act on the transported fibre as above; changing labels conjugates the action.

A deck transformation of a connected cover is determined by the image of one point, by uniqueness of lifts. For the two-sheeted map, swapping the last two entries exchanges the sheets over every marked root. For the six-sheeted map, permuting the slots acts freely and transitively on every fibre. In each case these are all the deck transformations. For the three-sheeted map, any deck permutation commutes with continuation. Commuting with both swaps forces it to fix the unique fixed letter of each, hence also the third letter. The deck group is therefore trivial, not transitive. The same permutations and lifts work after restriction to $M$. The intermediate double cover lies over $B$, not over $U$: quotienting all orders by the alternating subgroup would give a different double cover.

## Expansion

- In the coordinates $z=p/3$, $w=iq/2$, the simple-root locus $U$ is the complement of $z^3=w^2$. Weighted radial normalisation retracts it strongly onto the radius-$\sqrt{2}$ sphere minus the trefoil $u\mapsto(u^2,u^3)$, $|u|=1$.
- For $A$ the ordered triples of distinct roots with sum zero and $B$ the coefficient pairs with one root marked, keeping the first entry gives a two-sheeted cover $A\to B$; forgetting the mark gives a three-sheeted cover $B\to U$, and the composite has six sheets.
- Removing the three collision lines from the complex plane of centred triples leaves $A$ path connected. The quotient spaces $B,U$ and the spaces of the tower restricted to the sphere complement are path connected as well.
- Starting with the roots $-1,0,1$, continuation around two coefficient loops interchanges the first two and the last two respectively. The transported action of the based trefoil group on the three sheets has image $S_3$.
- The two-sheeted map over the marked-root space and the six-sheeted map over the coefficient space are regular, with deck groups $C_2$ and $S_3$. The marked-root cover itself has trivial deck group and is not regular. These descriptions persist on the sphere complement.

## Depends on

- [Complement of a knot](knot-complement.md)
- [Based knot group](knot-group.md)
- [Symmetric group on the labels](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Proof depends on

- [Rouché's theorem on a disc](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Based fundamental group under homotopy equivalence](../../not-yet-classified/fundamental-group-iso/mul-equiv-of-homotopy-equiv-at.md)

## Sources

- Frédéric Paulin, *Topologie algébrique élémentaire*, ENS 2009–10, [E.33, p. 59](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=59), [worked solution, pp. 64–66](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=64).
- Frédéric Paulin, *Introduction topologique à la géométrie*, Orsay M1, 2025–26, [E.37, p. 73](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=73), [worked solution, pp. 93–95](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=93). This is the same covering problem in a second course, not a second calculation of the knot group.
- Allen Hatcher, *Algebraic Topology*, [§1.2, Theorem 1.20, p. 43](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=52) (van Kampen for the puncture comparison); §1.3, [lifting paths and homotopies, pp. 60–62](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=69), and [fibre actions and deck transformations, pp. 69–71](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=78).
- Tau Ceti Project, [*Geometric topology*, §4.7.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/GeometricTopology/README.md#L4439-L4447), for the connection with finite permutation representations of complement groups, not the cubic construction.
