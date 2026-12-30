# Tubular neighbourhoods of a submanifold of Euclidean space

Let $M\subset\mathbb R^m$ be a smooth submanifold without boundary, with [normal bundle](normal-bundle-of-a-submanifold-of-euclidean-space.md) $\nu$, whose fibre at $x\in M$ is $\nu_x=(T_xM)^\perp\cong\mathbb R^m/T_xM$. A *tubular neighbourhood* of $M$ is a smooth map $e\colon\nu\to\mathbb R^m$ from the total space that is a diffeomorphism onto an open subset of $\mathbb R^m$, such that

1. $e(x,0)=x$ for every $x\in M$;
2. for every $x\in M$ the derivative of $e$ at $(x,0)$ along the fibre, followed by $\mathbb R^m\to\mathbb R^m/T_xM\cong\nu_x$, is the identity of $\nu_x$. That is,

    $$
    \frac{d}{ds}\Big|_{s=0}e(x,sv)-v\in T_xM\qquad(v\in\nu_x).
    $$

So $e(\nu)$ is an open neighbourhood of $M$ in $\mathbb R^m$. A smooth map $\nu\to\mathbb R^m$ is a diffeomorphism onto an open subset if and only if it is injective and its derivative is invertible at every point of $\nu$.

A *smooth family of tubular neighbourhoods* of $M$ is a map $\nu\times[0,1]\to\mathbb R^m$, $(z,t)\mapsto e_t(z)$, that extends to a smooth map on an open neighbourhood of $\nu\times[0,1]$ in $\nu\times\mathbb R$ and for which every $e_t$ with $t\in[0,1]$ is a tubular neighbourhood of $M$. It *joins* $e_0$ to $e_1$.

## Depends on

- [Normal bundle of a submanifold of Euclidean space](normal-bundle-of-a-submanifold-of-euclidean-space.md)

## Proof depends on

- [Inverse function theorem on manifolds](../diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)

## Expansion

The page has one claim to prove, the description of the diffeomorphisms onto open subsets by injectivity and invertible derivatives. An expansion compares the second condition and the notion of a family with the definitions in M. Hirsch, *Differential Topology*.

## Sources

- M. W. Hirsch, [*Differential Topology*](https://doi.org/10.1007/978-1-4684-9449-5), Springer GTM 33, 1976, Ch. 4: background for the notion of a tubular neighbourhood.
- The two conditions and the definition of a smooth family in the form stated are fixed here, and the description of the diffeomorphisms onto open subsets is derived here.
