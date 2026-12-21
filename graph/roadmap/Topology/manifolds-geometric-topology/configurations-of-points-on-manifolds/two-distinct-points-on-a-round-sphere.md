# Two distinct points on a round sphere

Two distinct points on a round sphere determine an oriented chord. Its direction records the order of the points; its midpoint does not. Let $S^n$ be the unit sphere in a real Euclidean space of dimension $n+1$, with $n\geq 1$. The ordered configuration space is the product of the sphere with itself minus the diagonal. Its quotient by exchange is the unordered configuration space. Allowing collisions in this quotient gives the symmetric square $\operatorname{SP}^2(S^n)$.

## Expansion

1. **Ordered pairs.** For endpoints $x,y$, put $u=(x-y)/\lVert x-y\rVert$ and $m=(x+y)/2$. Then $m\perp u$ and $\lVert m\rVert<1$. The map to $(u,m)$ is a diffeomorphism onto the open unit disc bundle of $TS^n$, over the chord direction, not the first endpoint. Its inverse is $(m+tu,m-tu)$ with $t=\sqrt{1-\lVert m\rVert^2}>0$. Indeed the tangent plane at $u$ is the kernel of the derivative of squared norm, namely $u^\perp$. Projecting a basis of one tangent plane onto nearby planes and orthonormalising gives smooth local frames. In these frames both formulas are smooth. Every orthogonal transformation acts on both coordinates.
2. **Unordered pairs.** Exchange takes $(u,m)$ to $(-u,m)$, not to $(-u,-m)$. Thus the unordered space is the open disc bundle of $\gamma^\perp$ over $\mathbb{RP}^n$: its base point is the chord line $L=\mathbb{R}u$ and its vector lies in $L^\perp$. Here $\gamma$ is the tautological real line bundle. Locally one can choose either smooth unit lift of $L$; changing the lift does not change the midpoint or the hyperplane. Choosing a unit direction on $L$ orders the two endpoints, so the ordered double cover is the pullback of $S^n\to\mathbb{RP}^n$ along the chord-line map. The rank-$n$ complement is not in general the projective tangent bundle: over $\mathbb{RP}^1$ the complement is a Möbius line and the tangent line is trivial.
3. **Antipodal pairs.** The zero section consists exactly of $(u,-u)$ upstairs and the corresponding unordered pairs downstairs. In disc coordinates the homotopy $(u,m)\mapsto(u,(1-s)m)$, for $0\leq s\leq1$, fixes every zero vector throughout. It gives a strong deformation retraction onto $S^n$ upstairs, commutes with the orthogonal action and exchange, and descends to a strong deformation retraction onto $\mathbb{RP}^n$ downstairs.
4. **Collisions.** The inverse endpoint formula extends continuously to the closed unit disc bundle. At a boundary vector $m$ both endpoints equal $m$. Attach the unit sphere bundle to a separate copy of $S^n$ by $(u,m)\mapsto m$ upstairs, or $(L,m)\mapsto m$ downstairs. The pushouts are respectively $S^n\times S^n$ and $\operatorname{SP}^2(S^n)$: interior points need no identification, and two boundary points represent the same collision exactly when they have the same $m$. This gives continuous bijections from compact spaces to Hausdorff spaces (the finite exchange orbits can be separated by invariant open sets). Only after collapsing the entire diagonal does each space become the corresponding Thom space, the closed disc bundle modulo its whole sphere bundle. This is the ordinary one-point compactification of the open configuration space: neighbourhoods of the collapsed set have compact complements in the interior, and conversely. In the symmetric square it is the collision locus that is collapsed, not the set of pairs containing a chosen base point.

## Depends on

- [Unit sphere in Euclidean space](../annulus-theorem/sph.md)
- [The unit sphere modulo antipodes](../../continua-infinite-dimensional/topology-of-infinite-dimensional-banach-and-hilb/projective-hilbert-space.md)
- [Unit tangent bundle](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/unit-tangent-bundle.md) (the ordered boundary)
- [Quotient topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md) (the topology on unordered pairs)
- [One-point compactification pointed at infinity](../../not-yet-classified/pointed-top-cat/one-point-pointed.md)

## Proof depends on

- [Velocities tangent to a level set](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/tangent-spaces-of-level-sets/level-set-tangent-vel-of-curve.md), for the inclusion of tangent velocities in the kernel.
- [Realisation of kernel vectors as velocities](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/tangent-spaces-of-level-sets/level-set-curve-of-tangent-vel.md), for the reverse inclusion at the regular level one of squared norm.
- [Dimension of an orthogonal complement](../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md), applied to the chord line.
- [Continuity by descent along a quotient map](../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md), for passing the pair map and its inverse to the quotient.
- [Product of a quotient map with the identity on a locally compact space](../../not-yet-classified/quotient-product/prod-map-left.md), for descending the equivariant homotopy with the interval parameter.
- [Compact subsets of a Hausdorff space are closed](../../general-topology/hausdorff-separation/compact-in-hausdorff-closed.md), to obtain the pushout homeomorphisms and the neighbourhoods at infinity.

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=290), ENS, 2006–07, exercise E.167(4),(6), p. 290 and solution pp. 313–315: the orthogonal action and the smooth chord-direction fibration. With the difference $x-y$, the positive half-chord belongs to the first endpoint.
- M. C. Crabb, [*On the fibrewise topological complexity of sphere and projective bundles*](https://arxiv.org/pdf/2305.12836v1#page=3), §2, Lemma 2.1 and proof, p. 3: the map of closed pairs and its interior identification. In Crabb’s disc coordinate $w$, the midpoint is $2w/(1+\lVert w\rVert^2)$; the attachment above follows by restricting to the boundary.
- Sadok Kallel, [*Symmetric products, duality and homological dimension of configuration spaces*](https://arxiv.org/pdf/0904.1024#page=8), *Geometry & Topology Monographs* **13** (2008), §2, Lemma 2.1 and Example 2.2, pp. 506–507 in the linked version: the chord-line fibres and the equivariant retraction. Compare §1.1, p. 502, and §3, p. 509, for the distinction between the based symmetric-power quotient and the collision quotient.
