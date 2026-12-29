# Collapse maps of products and of families of open embeddings

For a locally compact Hausdorff space $X$ let $X^+$ be its [one-point compactification](../../../not-yet-classified/pointed-top-cat/one-point-pointed.md), based at the point $\infty$; for compact $X$ this point is isolated. For an open embedding $e\colon U\to X$ of locally compact Hausdorff spaces, the *collapse map* $c_e\colon X^+\to U^+$ sends $e(u)$ to $u$ and every other point to $\infty$. It is the [extension by infinity](../../../not-yet-classified/partial-proper-map/open-proper-extension-fun.md) of the homeomorphism $e^{-1}\colon e(U)\to U$, and so it is continuous.

1. **Products.** For locally compact Hausdorff spaces $X$ and $Y$ the map $x\wedge y\mapsto(x,y)$, for $x\in X$ and $y\in Y$, defines a based homeomorphism $X^+\wedge Y^+\cong(X\times Y)^+$. If $e\colon U\to X$ and $e'\colon U'\to Y$ are open embeddings of locally compact Hausdorff spaces, then under these homeomorphisms

    $$
    c_{e\times e'}=c_e\wedge c_{e'} .
    $$

2. **Families.** Let $E\colon U\times[0,1]\to X\times[0,1]$ be an open embedding of the form $E(u,t)=(e_t(u),t)$. Then every $e_t$ is an open embedding, and $(x,t)\mapsto c_{e_t}(x)$ is a continuous map $X^+\times[0,1]\to U^+$. So $c_{e_0}$ and $c_{e_1}$ are homotopic as based maps.

## Depends on

- [One-point compactification based at infinity](../../../not-yet-classified/pointed-top-cat/one-point-pointed.md)
- [Extension by infinity off a domain](../../../not-yet-classified/partial-proper-map/open-proper-extension-fun.md)
- [Smash product of based spaces](../smash-product-of-based-spaces.md)

## Proof depends on

- [Continuity of extension by infinity for an open-domain proper map](../../../not-yet-classified/partial-proper-map/open-proper-extension-fun-continuous.md)
- [Properness of projection along a compact factor](proper-compact-projection.md)
- [A continuous surjection from a compact space to a Hausdorff space is quotient](../../../compactness/maps-from-compact-to-hausdorff/quotient-map.md)

## Expansion

A good expansion gives separate pages for the homeomorphism of the first item, as the collapse map of the open subset $X\times Y$ of $X^+\times Y^+$, and for the second item, through the collapse map of $E$ itself.

## Sources

- The statement is derived here.
