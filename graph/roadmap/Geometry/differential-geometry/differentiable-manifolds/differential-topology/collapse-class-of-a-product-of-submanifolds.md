# Collapse class of a product of submanifolds

Let $M\subset\mathbb R^m$ and $N\subset\mathbb R^n$ be compact smooth submanifolds without boundary, with [normal bundles](normal-bundle-of-a-submanifold-of-euclidean-space.md) $\nu$ and $\nu'$. Then $M\times N\subset\mathbb R^m\times\mathbb R^n=\mathbb R^{m+n}$ is a compact smooth submanifold without boundary with the normal bundle $\nu\times\nu'$, by the exchange $((x,y),(v,w))\leftrightarrow((x,v),(y,w))$. With the [homeomorphisms](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/collapse-of-a-product-embedding-under-compactification.md) $(\mathbb R^m\times\mathbb R^n)^+\cong S^m\wedge S^n$ and $(\nu\times\nu')^+\cong\nu^+\wedge\nu'^+$, where $S^m=(\mathbb R^m)^+$, the [collapse classes](collapse-class-of-a-closed-submanifold.md) satisfy

$$
c_{M\times N}=c_M\wedge c_N\in[S^m\wedge S^n,\ \nu^+\wedge\nu'^+]_* .
$$

In particular, for $k\ge0$ the submanifold $M\times\{0\}\subset\mathbb R^m\times\mathbb R^k$ has the normal bundle $\nu\times\mathbb R^k$ and the collapse class $c_M\wedge\mathrm{id}_{S^k}$.

## Depends on

- [Normal bundle of a submanifold of Euclidean space](normal-bundle-of-a-submanifold-of-euclidean-space.md)
- [Collapse class of a closed submanifold of Euclidean space](collapse-class-of-a-closed-submanifold.md)
- [Collapse of a product embedding under compactification](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/collapse-of-a-product-embedding-under-compactification.md), for the two comparison homeomorphisms in the inverse direction
- [Smash product of based spaces](../../../../Topology/algebraic-topology/stable-homotopy-theory/smash-product-of-based-spaces.md)

## Proof depends on

- [Tubular neighbourhoods of a submanifold of Euclidean space](tubular-neighbourhoods-of-a-submanifold-of-euclidean-space.md)
- [Existence of tubular neighbourhoods in Euclidean space](existence-of-tubular-neighbourhoods.md)
- [Collapse of a product embedding under compactification](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/collapse-of-a-product-embedding-under-compactification.md), for compatibility of the collapse maps
- [A continuous surjection from a compact space to a Hausdorff space is quotient](../../../../Topology/compactness/maps-from-compact-to-hausdorff/quotient-map.md), for the smash product of two homotopy classes

## Expansion

The proof has two steps: the product of a tubular neighbourhood of $M$ and one of $N$ is a tubular neighbourhood of $M\times N$, and the collapse map of a product of open embeddings is the smash product of their collapse maps. For the last claim, the identity of $\mathbb R^k$ is a tubular neighbourhood of $\{0\}\subset\mathbb R^k$.

## Sources

- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Annals of Mathematics Studies 76, Princeton University Press, 1974, §18: background for the collapse onto the Thom space of a normal bundle.
- The product formula and its proof are derived here.
