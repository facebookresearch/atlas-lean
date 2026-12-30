# Any two tubular neighbourhoods are joined by a smooth family

Let $M\subset\mathbb R^m$ be a compact smooth submanifold without boundary, and let $e$ and $e'$ be two [tubular neighbourhoods](tubular-neighbourhoods-of-a-submanifold-of-euclidean-space.md) of $M$, smooth maps $\nu\to\mathbb R^m$ on the total space of the [normal bundle](normal-bundle-of-a-submanifold-of-euclidean-space.md). Then there is a smooth family $\nu\times[0,1]\to\mathbb R^m$, $(z,t)\mapsto e_t(z)$, of tubular neighbourhoods of $M$ with $e_0=e$ and $e_1=e'$.

## Depends on

- [Normal bundle of a submanifold of Euclidean space](normal-bundle-of-a-submanifold-of-euclidean-space.md)
- [Tubular neighbourhoods and smooth families of them](tubular-neighbourhoods-of-a-submanifold-of-euclidean-space.md)

## Proof depends on

- [Hadamard's lemma](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md), for the difference quotients along the fibres
- [Smoothness of fixed interval integrals](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md), for their smoothness up to $t=0$
- [A cutoff that rises from zero to one](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md), to make one smooth family out of two

## Expansion

First find the place of this theorem in M. Hirsch, *Differential Topology*. A good expansion has pages for two steps:

- fibrewise shrinking: for $\delta>0$ the maps $(x,v)\mapsto\bigl(x,v/\sqrt{1+s\|v\|^2/\delta^2}\bigr)$, $0\le s\le1$, join a tubular neighbourhood to one whose image lies in the image of the other;
- the change of coordinates: if $e(\nu)\subset e'(\nu)$ and $f=e'^{-1}\circ e$, then the maps $(x,v)\mapsto t^{-1}f(x,tv)$, $0<t\le1$, extend smoothly to $t=0$ by the identity of $\nu$, and their composites with $e'$ are tubular neighbourhoods.

## Sources

- M. W. Hirsch, [*Differential Topology*](https://doi.org/10.1007/978-1-4684-9449-5), Springer GTM 33, 1976, Ch. 4: background for the uniqueness of tubular neighbourhoods up to isotopy.
- The statement for smooth families as defined on the linked page, and its proof, are derived here.
