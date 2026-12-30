# Tubular neighbourhoods and the collapse class of a closed submanifold

Let $M\subset\mathbb R^m$ be a compact smooth submanifold without boundary, and let $\nu$ be its normal bundle, with the fibre $\nu_x=(T_xM)^\perp\cong\mathbb R^m/T_xM$ at $x\in M$. A *tubular neighbourhood* of $M$ is a smooth open embedding $e\colon\nu\to\mathbb R^m$ of the total space such that $e(x,0)=x$ for $x\in M$, and such that for every $x\in M$ the derivative of $e$ at $(x,0)$ along the fibre, followed by $\mathbb R^m\to\mathbb R^m/T_xM\cong\nu_x$, is the identity of $\nu_x$.

1. $M$ has a tubular neighbourhood.
2. Any two tubular neighbourhoods of $M$ are joined by finitely many smooth families $\nu\times[0,1]\to\mathbb R^m$, $(z,t)\mapsto e_t(z)$, of tubular neighbourhoods.
3. The [collapse maps](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/collapse-maps-of-products-and-families.md) $c_e\colon(\mathbb R^m)^+\to\nu^+$ of all tubular neighbourhoods $e$ of $M$ are homotopic as based maps. Their class $c_M\in[S^m,\nu^+]_*$, where $S^m=(\mathbb R^m)^+$, depends on the submanifold $M$ only. The target $\nu^+$ is the Thom space of $\nu$, the quotient of its unit disk bundle by its unit sphere bundle.
4. If $N\subset\mathbb R^n$ is another compact smooth submanifold without boundary, with normal bundle $\nu'$, then $M\times N\subset\mathbb R^{m+n}$ has the normal bundle $\nu\times\nu'$, and

    $$
    c_{M\times N}=c_M\wedge c_N\in[S^m\wedge S^n,\ \nu^+\wedge\nu'^+]_* .
    $$

    In particular $M\times\{0\}\subset\mathbb R^m\times\mathbb R^k$ has the collapse class $c_M\wedge\mathrm{id}_{S^k}$.

## Depends on

- [Collapse maps of products and of families of open embeddings](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/collapse-maps-of-products-and-families.md)
- [The one-point compactification of a real vector space as a sphere](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/one-point-vector-space-sphere.md), for $S^m=(\mathbb R^m)^+$

## Proof depends on

- [Inverse function theorem on manifolds](../diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)

## Expansion

First find the places of the first two items in M. Hirsch, *Differential Topology*. A good expansion gives a page for each item; the second one uses fibrewise shrinking, to move one tubular neighbourhood into another, and then the difference quotients of the change of coordinates along the fibres.

## Related topics

- [Smooth retraction onto a closed embedded manifold in $\mathbb{R}^n$](tubular-smooth-retraction.md): a neighbourhood of a closed submanifold with a smooth retraction, without the coordinates along the fibres.
- [Pontryagin–Thom theorem for unoriented and oriented cobordism](thom-transversality-theorem/thom-isomorphism-and-cobordism/pontryagin-thom-collapse-real-cobordism.md): the collapse onto the Thom space of the normal bundle, for unoriented and oriented cobordism

## Sources

- The statement and its proof are derived here.
