# Transverse double loci for compact immersions with boundary

Let $M$ be a compact Hausdorff second-countable smooth real manifold of dimension $m\ge 0$, possibly with boundary. Let $n\ge m$ be an integer and let $f:M\to\mathbb R^n$ be a smooth immersion. Smoothness at the boundary means local smooth extension in half-space charts, and the differential is injective on the full tangent space.

There are smooth immersions $g:M\to\mathbb R^n$ arbitrarily close to $f$ in the $C^\infty$ topology with the following properties. Here approximation means uniform approximation of all derivatives through any prescribed finite order on compact subsets of finitely many source charts.

Write $M^\circ$ for the interior, $\partial M$ for the boundary and $\Delta=\{(x,x):x\in M\}$. For each $U,V\in\{M^\circ,\partial M\}$, zero is a regular value of

$$
(U\times V)\setminus\Delta\longrightarrow\mathbb R^n,\qquad (x,y)\longmapsto g(x)-g(y).
$$

Thus at each such zero the map $(u,v)\mapsto dg_x u-dg_y v$ from $T_xU\times T_yV$ is onto. An empty stratum imposes no condition.

The ordered double locus

$$
D_g=\{(x,y)\in M\times M:x\ne y,\ g(x)=g(y)\}
$$

is compact. If nonempty, it is a smooth embedded manifold with corners of dimension $2m-n$. At a pair with $j$ entries on the boundary it has $j$ nonnegative local coordinates and $2m-n-j$ free coordinates. Such pairs are absent if $2m-n-j < 0$. In particular $D_g$ is empty if $2m < n$. A fiber with more than two points contributes all its ordered pairs of distinct points.

## Depends on

- [Immersions](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/immersions/immersion/immersion.md)
- [Boundary of a manifold](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)
- [Product of two manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [The quadrant model with corners](../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/half-spaces-quadrants-and-intervals/quadrant-model-with-corners.md)
- [Regular points and regular values](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/regular-points-and-values.md)
- [Compact subset](../../compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Compact manifolds embed in Euclidean space](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/whitney-embedding-theorem/compact-manifolds-embed-in-euclidean-space.md): use an auxiliary embedding to vary the difference at each distinct pair.
- [A transverse inverse image and its tangent spaces](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/transverse-preimage-tangent-space.md): form the incidence manifold separately on each boundaryless stratum.
- [Sard's theorem for maps into Euclidean space](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/sard-theorem.md): project each incidence manifold to the space of linear perturbations.
- [Union of sets of measure zero](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/union.md)
- [Dense complement of a set of measure zero](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/dense-compl.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): solve in free coordinates, retaining the nonnegative coordinates at every face.
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md): local injectivity excludes accumulation at the diagonal.
- [Finite subcover](../../compactness/compact-subsets/finite-subcover.md): preserve the immersion condition for all sufficiently small parameters.

## Sources

The simultaneous regularity and compactness assertions are derived here. For the thickening argument in which double pairs arise:

- Fedor Manin and Shmuel Weinberger, *Algorithmic aspects of immersibility and embeddability*, Int. Math. Res. Not. IMRN 2024, no. 17, 12433–12454, <https://doi.org/10.1093/imrn/rnae170>, the proof of Theorem 4.2 in the numbering of arXiv:1812.09413v4 (not read; unverified).
