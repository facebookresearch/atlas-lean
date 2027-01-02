# Existence of tubular neighbourhoods in Euclidean space

Let $M\subset\mathbb R^m$ be a compact smooth submanifold without boundary, with [normal bundle](normal-bundle-of-a-submanifold-of-euclidean-space.md) $\nu$. There is $\varepsilon_0>0$ such that for every $\varepsilon$ with $0<\varepsilon\le\varepsilon_0$ the map

$$
\nu\longrightarrow\mathbb R^m,\qquad (x,v)\longmapsto x+\frac{\varepsilon v}{\sqrt{\varepsilon^2+\|v\|^2}},
$$

is a [tubular neighbourhood](tubular-neighbourhoods-of-a-submanifold-of-euclidean-space.md) of $M$. In particular $M$ has a tubular neighbourhood.

## Depends on

- [Normal bundle of a submanifold of Euclidean space](normal-bundle-of-a-submanifold-of-euclidean-space.md)
- [Tubular neighbourhoods of a submanifold of Euclidean space](tubular-neighbourhoods-of-a-submanifold-of-euclidean-space.md)

## Proof depends on

- [Inverse function theorem on manifolds](../diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)

## Expansion

First find the place of this theorem in M. Hirsch, *Differential Topology*. The proof has three steps, each a possible page: the map $(x,v)\mapsto x+v$ has an invertible derivative along the zero section; by compactness it is injective, with invertible derivatives, on the vectors shorter than some $\varepsilon_0$; and $(x,v)\mapsto(x,\varepsilon v/\sqrt{\varepsilon^2+\|v\|^2})$ is a diffeomorphism of $\nu$ onto the vectors shorter than $\varepsilon$.

## Related topics

- [Smooth retraction onto a closed embedded manifold in $\mathbb{R}^n$](tubular-smooth-retraction.md): a neighbourhood of a closed submanifold with a smooth retraction, without the coordinates along the fibres

## Sources

- M. W. Hirsch, [*Differential Topology*](https://doi.org/10.1007/978-1-4684-9449-5), Springer GTM 33, 1976, Ch. 4: background for the existence of tubular neighbourhoods.
- The statement for the explicit map, and its proof, are derived here.
