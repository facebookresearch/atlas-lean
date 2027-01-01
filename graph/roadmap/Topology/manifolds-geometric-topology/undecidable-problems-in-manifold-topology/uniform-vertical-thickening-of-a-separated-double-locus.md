# Uniform vertical thickening of a separated double locus

Let $M$ be a compact Hausdorff second-countable smooth real manifold of dimension $m\ge0$, possibly with boundary. Suppose $M$ admits a smooth immersion in $\mathbb R^n$, where $n\ge m$ is an integer. Let $k\ge1$ be an integer with $k>2m-n$, and let $D^k=\{z\in\mathbb R^k:\|z\|\le1\}$ be the closed unit disc.

There exist a smooth immersion $g:M\to\mathbb R^n$, a smooth map $h:M\to\mathbb R^k$ and a number $\delta>0$ such that

$$
\|h(x)-h(y)\|>2\delta\qquad\text{whenever }x\ne y\text{ and }g(x)=g(y).
$$

The map $g$ need not be the original immersion. With the same radius over every point, the map

$$
F:M\times D^k\longrightarrow\mathbb R^{n+k},\qquad F(x,z)=(g(x),h(x)+\delta z)
$$

is a smooth embedding, including on the closed faces. This means that $F$ is smooth, has injective differential on each full tangent space, and is a homeomorphism onto its image. Smoothness in a corner chart means local smooth extension across its faces.

In particular, $M\times D^k$ with its corners smoothed embeds smoothly in $\mathbb R^{n+k}$. One may round inward near $\partial M\times\partial D^k$, restricting $F$ to the resulting smooth domain. The conclusion holds for the range $k\ge1$ and $k\ge4m-2n+1$.

## Depends on

- [Immersions](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/immersions/immersion/immersion.md)
- [Smooth embeddings](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Boundary of a manifold](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)
- [Product of two manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [The quadrant model with corners](../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/half-spaces-quadrants-and-intervals/quadrant-model-with-corners.md)

## Proof depends on

- [Transverse double loci for compact immersions with boundary](transverse-double-loci-for-compact-immersions-with-boundary.md): the compact set of distinct coincident pairs gives a uniform separation after choosing the heights.
- [Compact manifolds embed in Euclidean space](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/whitney-embedding-theorem/compact-manifolds-embed-in-euclidean-space.md): take linear maps of the auxiliary Euclidean space to obtain height maps.
- [A transverse inverse image and its tangent spaces](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/transverse-preimage-tangent-space.md)
- [Images in higher dimension](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/measure-zero-range-of-finrank-lt.md): project the incidence of coincident heights to the parameter space on each stratum.
- [Union of sets of measure zero](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/union.md)
- [Dense complement of a set of measure zero](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/dense-compl.md)
- [Continuous images of compact sets](../../compactness/compact-subsets/image-of-compact-subset.md)
- [A compact subset of a Hausdorff space is closed](../../general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)
- [Existence of smooth partitions of unity](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md): construct a boundary defining function for the rounding.
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the rounded boundary is a regular level in extended charts.

## Sources

The construction for $k>2m-n$ is derived here. For the thickening argument in the range $k\ge4m-2n+1$:

- Fedor Manin and Shmuel Weinberger, *Algorithmic aspects of immersibility and embeddability*, Int. Math. Res. Not. IMRN 2024, no. 17, 12433–12454, <https://doi.org/10.1093/imrn/rnae170>, the proof of Theorem 4.2 in the numbering of arXiv:1812.09413v4 (not read; unverified).
