# Collapse of a product embedding under compactification

Let $e\colon U\to X$ and $f\colon V\to Y$ be open embeddings of locally compact Hausdorff
spaces, that is, homeomorphisms onto open subspaces. The spaces may be compact or empty.
Write $X^+$ for the one-point compactification based at $\infty$. The added point is
isolated when $X$ is compact, and $\varnothing^+$ is a singleton.

The collapse map $c_e\colon X^+\to U^+$ is the continuous based map that takes $e(u)$
to $u$ and every point outside $e(U)$, including $\infty$, to $\infty$. Use the same
convention for $f$ and $e\times f$.

Write $H_{X,Y}\colon X^+\wedge Y^+\to (X\times Y)^+$ for the canonical based
homeomorphism that sends the class of $(x,y)\in X\times Y$ to $(x,y)$ and the collapsed
wedge to $\infty$. Use this normalization also for $H_{U,V}$.

Then the collapse of the product agrees with the smash of the collapse maps. As based
maps from $X^+\wedge Y^+$ to $(U\times V)^+$,

$$
c_{e\times f}\circ H_{X,Y}=H_{U,V}\circ(c_e\wedge c_f).
$$

## Depends on

- [Local compactness](../../../compactness/compact-neighbourhood-bases/fitting-a-compact-neighbourhood-inside-a-given-o.md) and [Hausdorff separation](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [One-point compactification based at infinity](../../../not-yet-classified/pointed-top-cat/one-point-pointed.md) and [its open sets](../../../compactness/one-point-compactification/open-sets-after-adjoining-infinity.md)
- [Extension by infinity off a domain](../../../not-yet-classified/partial-proper-map/open-proper-extension-fun.md) for the inverse on the open image
- [Smash product of based spaces](../smash-product-of-based-spaces.md) for the quotient and the map induced by a pair of based maps

## Proof depends on

- [Continuity of extension by infinity for an open-domain proper map](../../../not-yet-classified/partial-proper-map/open-proper-extension-fun-continuous.md)
- [Compactly generated topology](../../../compactness/the-compactly-generated-topology/final-topology-from-compact-hausdorff-test-maps.md) on the product of the two compactifications
- [The pairs representing the basepoint](../../../not-yet-classified/basic/mk-eq-point-iff.md)
- [Equality of pointed maps out of a smash product](../../../not-yet-classified/basic/hom-ext.md)

## Sources

- The statement is derived here.
