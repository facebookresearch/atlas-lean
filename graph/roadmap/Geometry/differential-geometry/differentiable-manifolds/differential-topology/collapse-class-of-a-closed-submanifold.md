# Collapse class of a closed submanifold of Euclidean space

Let $M\subset\mathbb R^m$ be a compact smooth submanifold without boundary, with [normal bundle](normal-bundle-of-a-submanifold-of-euclidean-space.md) $\nu$. For a [tubular neighbourhood](tubular-neighbourhoods-of-a-submanifold-of-euclidean-space.md) $e\colon\nu\to\mathbb R^m$ of $M$, an open embedding, let

$$
c_e\colon(\mathbb R^m)^+\longrightarrow\nu^+
$$

be its [collapse map](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/collapse-maps-of-products-and-families.md) between the one-point compactifications, based at $\infty$: it sends $e(z)$ to $z$ for $z\in\nu$, and every point outside $e(\nu)$ to $\infty$.

The maps $c_e$, for all tubular neighbourhoods $e$ of $M$, are homotopic as based maps. As $M$ [has a tubular neighbourhood](existence-of-tubular-neighbourhoods.md), they define a class

$$
c_M\in[S^m,\nu^+]_*,\qquad S^m=(\mathbb R^m)^+,
$$

the *collapse class* of $M$, which depends on the submanifold $M$ only. Its target $\nu^+$ is [the Thom space of $\nu$](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/thom-space-of-a-real-vector-bundle-over-a-compact-base.md), the quotient of the unit disk bundle of $\nu$ by its unit sphere bundle; when the unit sphere bundle is empty, that is, when $\dim M=m$ or $M=\varnothing$, the Thom space is the disk bundle with a disjoint base point.

## Depends on

- [Normal bundle of a submanifold of Euclidean space](normal-bundle-of-a-submanifold-of-euclidean-space.md)
- [Tubular neighbourhoods of a submanifold of Euclidean space](tubular-neighbourhoods-of-a-submanifold-of-euclidean-space.md)
- [Existence of tubular neighbourhoods in Euclidean space](existence-of-tubular-neighbourhoods.md), for the definition of $c_M$
- [Collapse maps of products and of families of open embeddings](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/collapse-maps-of-products-and-families.md), for $c_e$
- [One-point compactification based at infinity](../../../../Topology/not-yet-classified/pointed-top-cat/one-point-pointed.md)
- [The one-point compactification of a real vector space as a sphere](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/one-point-vector-space-sphere.md), for $S^m=(\mathbb R^m)^+$
- [Thom space of a real vector bundle over a compact base](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/thom-space-of-a-real-vector-bundle-over-a-compact-base.md), for the description of $\nu^+$

## Proof depends on

- [Any two tubular neighbourhoods are joined by a smooth family](smooth-families-joining-tubular-neighbourhoods.md)
- [Collapse maps of families of open embeddings](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/collapse-maps-of-products-and-families.md)
- [Inverse function theorem on manifolds](../diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md), for the openness of $(z,t)\mapsto(e_t(z),t)$

## Expansion

One step may need its own page: for a smooth family of tubular neighbourhoods, $(z,t)\mapsto(e_t(z),t)$ is an open embedding of $\nu\times[0,1]$ into $\mathbb R^m\times[0,1]$. The collapse maps of families of open embeddings then give the homotopy.

## Related topics

- [Pontryagin–Thom theorem for unoriented and oriented cobordism](thom-transversality-theorem/thom-isomorphism-and-cobordism/pontryagin-thom-collapse-real-cobordism.md): the collapse onto the Thom space of the normal bundle, for unoriented and oriented cobordism

## Sources

- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Annals of Mathematics Studies 76, Princeton University Press, 1974, §18: background for the Thom space and the collapse onto the Thom space of a normal bundle.
- The statement that the based homotopy class of the collapse map does not depend on the tubular neighbourhood, and its proof, are derived here.
