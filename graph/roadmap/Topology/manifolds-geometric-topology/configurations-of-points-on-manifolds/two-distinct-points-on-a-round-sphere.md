# Two distinct points on a round sphere

Two distinct points on a round sphere determine an oriented chord. Its direction records the order of the points; its midpoint does not. Let $S^n$ be the unit sphere in a real Euclidean space of dimension $n+1$, with $n\geq 1$. The ordered configuration space is the product of the sphere with itself minus the diagonal. Its quotient by exchange is the unordered configuration space. Allowing collisions in this quotient gives the symmetric square $\operatorname{SP}^2(S^n)$.

## Expansion

1. **Ordered pairs.** Identify the tangent space at $u$ with $u^\perp$ by differentiating squared norm at its regular level one. For distinct endpoints $x,y$, prove that $u=(x-y)/\lVert x-y\rVert$ and $m=(x+y)/2$ satisfy $m\perp u$ and $\lVert m\rVert<1$. Establish that $(x,y)\mapsto(u,m)$ is a diffeomorphism onto the open unit disc bundle of $TS^n$ over the chord direction, not the first endpoint. Its inverse is $(m+tu,m-tu)$ for $t=\sqrt{1-\lVert m\rVert^2}>0$. Check smoothness of both maps using local frames obtained by projecting a tangent basis onto nearby tangent planes and orthonormalizing. Check that an orthogonal transformation acts on both coordinates.
2. **Unordered pairs.** The chord-line projection has open-disc fibers. Identify the bundle itself with the open unit disc bundle of $\gamma^\perp$, where the tautological line bundle $\gamma$ has fiber $L=\mathbb Ru$ and its complement has fiber $L^\perp$. Verify that exchange sends $(u,m)$ to $(-u,m)$, not $(-u,-m)$, and that the midpoint and hyperplane are independent of the choice of local smooth unit lift of $L$. Show that choosing a unit direction on $L$ orders the endpoints, so the ordered double cover is the pullback of $S^n\to\mathbb{RP}^n$ along the chord-line map. Distinguish the complement bundle from the projective tangent bundle: over $\mathbb{RP}^1$ the former is a Möbius line and the latter is trivial.
3. **Antipodal pairs.** The endpoint-normalization homotopy gives an exchange-equivariant strong deformation retraction upstairs. In midpoint coordinates, identify the two zero sections with the ordered and unordered antipodal loci. Verify that $(u,m)\mapsto(u,(1-s)m)$ for $0\leq s\leq1$ fixes the zero section, commutes with orthogonal transformations and exchange, and gives strong deformation retractions onto the copies of $S^n$ upstairs and $\mathbb{RP}^n$ downstairs.
4. **Collisions.** Extend the inverse endpoint formula continuously to each closed unit disc bundle and verify that at a unit boundary vector $m$ the endpoints both equal $m$. Attach each unit sphere bundle to a separate copy of $S^n$ by sending $(u,m)$ or $(L,m)$ to $m$. Show that the pushouts are $S^n\times S^n$ and $\operatorname{SP}^2(S^n)$, respectively: interior points are not identified, and boundary points represent the same collision exactly when they have the same $m$. Prove these identifications using continuous bijections from compact spaces to Hausdorff spaces; for the symmetric square use separation of distinct finite exchange orbits by invariant open sets. Then show that collapsing the entire diagonal gives the respective Thom space, the quotient of the closed disc bundle by its whole sphere bundle. Identify this with the ordinary one-point compactification by showing that open neighborhoods of the collapsed point are precisely the complements of compact subsets of the interior. In the symmetric square, distinguish the collapsed collision locus of repeated pairs from the locus of pairs containing a chosen base point, which defines the based reduced symmetric square.

## Depends on


- [Unit sphere in Euclidean space](../annulus-theorem/sph.md)
- [The unit sphere modulo antipodes](../../continua-infinite-dimensional/topology-of-infinite-dimensional-banach-and-hilb/projective-hilbert-space.md)
- [Unit tangent bundle](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/unit-tangent-bundle.md) (the ordered boundary)
- [Quotient topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md) (the topology on unordered pairs)
- [One-point compactification pointed at infinity](../../not-yet-classified/pointed-top-cat/one-point-pointed.md)
- [Collision quotient of the symmetric square](symmetric-square-collision-quotient.md)

## Proof depends on


- [Velocities tangent to a level set](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/tangent-spaces-of-level-sets/level-set-tangent-vel-of-curve.md), for the inclusion of tangent velocities in the kernel.
- [Realisation of kernel vectors as velocities](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/tangent-spaces-of-level-sets/level-set-curve-of-tangent-vel.md), for the reverse inclusion at the regular level one of squared norm.
- [Dimension of an orthogonal complement](../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md), applied to the chord line.
- [Continuity by descent along a quotient map](../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md), for passing the pair map and its inverse to the quotient.
- [Product of a quotient map with the identity on a locally compact space](../../not-yet-classified/quotient-product/prod-map-left.md), for descending the equivariant homotopy with the interval parameter.
- [Compact subsets of a Hausdorff space are closed](../../general-topology/hausdorff-separation/compact-in-hausdorff-closed.md), to obtain the pushout homeomorphisms and the neighbourhoods at infinity.
- [The chord-line disc bundle of unordered pairs](unordered-chord-line-disc-bundle.md)
- [Equivariant retraction onto ordered antipodal pairs](ordered-antipodal-pair-retraction.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=290), ENS, 2006–07, exercise E.167(4),(6), p. 290 and solution pp. 313–315: the orthogonal action and the smooth chord-direction fibration. With the difference $x-y$, the positive half-chord belongs to the first endpoint.
- M. C. Crabb, [*On the fibrewise topological complexity of sphere and projective bundles*](https://arxiv.org/pdf/2305.12836v1#page=3), §2, Lemma 2.1 and proof, p. 3: the map of closed pairs and its interior identification. In Crabb’s disc coordinate $w$, the midpoint is $2w/(1+\lVert w\rVert^2)$; the attachment above follows by restricting to the boundary.
- Sadok Kallel, [*Symmetric products, duality and homological dimension of configuration spaces*](https://arxiv.org/pdf/0904.1024#page=8), *Geometry & Topology Monographs* **13** (2008), §2, Lemma 2.1 and Example 2.2, pp. 506–507 in the linked version: the chord-line fibres and the equivariant retraction. Compare §1.1, p. 502, and §3, p. 509, for the distinction between the based symmetric-power quotient and the collision quotient.
