# Comparing unitary line cocycles on different covers

Let $M$ be a smooth manifold and $U=(U_i)$ an open cover. A unitary
cocycle on $U$ consists of smooth maps $g_{ii'}:U_i\cap U_{i'}\to U(1)$
with $g_{ii'}g_{i'i''}=g_{ii''}$ on triple intersections, where $U(1)$ is
the complex unit circle. It specifies a smooth Hermitian line $L_g$ with
smooth unit frames $e_i$ on $U_i$ satisfying $e_{i'}=e_i g_{ii'}$.
The framed line is unique up to a unique frame-preserving isomorphism.
Every smooth Hermitian line has such a presentation on some open cover.

Let $h$ on $V=(V_j)$ present another line with unit frames $f_j$.
Fix **any** common open refinement $(W_a)$ with
$W_a\subseteq U_{r(a)}\cap V_{s(a)}$. Smooth fibrewise complex-linear
isometries $T:L_g\to L_h$ over $M$ correspond bijectively to families
of smooth functions $b_a:W_a\to U(1)$ satisfying

$$
b_a g_{r(a)r(d)}=h_{s(a)s(d)} b_d\quad\text{on }W_a\cap W_d.
$$

The correspondence is $T(e_{r(a)})=f_{s(a)}b_a$. On each mixed overlap
$U_i\cap V_j$ the coefficient of $T(e_i)$ in $f_j$ is the unique function
whose restriction to $W_a\cap U_i\cap V_j$ is

$$
h_{j s(a)}\, b_a\, g_{r(a)i}.
$$

Thus isomorphism classes of the lines correspond to unitary cocycles
modulo a Čech coboundary on a common refinement.

## Depends on

- [Unitary frames of complex vector bundles](../../../../../Topology/algebraic-topology/complex-oriented-cohomology/bundle-classification-prerequisites/unitary-frames.md), in rank one with a smooth metric
- [Smooth transition maps](../smooth-vector-bundles/vector-bundle-with-cn-transition-maps.md), on the underlying real bundle
- [Smooth maps on open subsets](../../sheaves-of-smooth-functions/the-sheaf-of-smooth-maps-to-a-charted-space/statement.md)
- [The Čech complex of a presheaf](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cech-complex-of-a-presheaf.md)

## Proof depends on

- [The charted space induced by chart data](../../charts-atlases-and-structure-groupoids/topology-from-an-atlas/the-charted-space-induced-by-chart-data.md)
- [Charts on the total space of a fibre bundle](../smooth-vector-bundles/charts-on-the-total-space-of-a-fibre-bundle.md)

## Expansion

Separate existence and uniqueness of a line with prescribed unit frames
from the bijection between isometries and compatible coefficients on a
refinement, including uniqueness on the original mixed overlaps.

## Sources

The comparison on mixed overlaps is derived here. For the transition
function convention:

- Michael K. Murray, *An Introduction to Bundle Gerbes*, The Many Facets of Geometry (2010), arXiv:0712.1651v3, pp. 2–4, properties (1)–(4) of circle bundles and their transition functions, for tensor products and duals.
