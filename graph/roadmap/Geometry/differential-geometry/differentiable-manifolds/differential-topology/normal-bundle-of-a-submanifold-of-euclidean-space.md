# Normal bundle of a submanifold of Euclidean space

Let $M\subset\mathbb R^m$ be a smooth submanifold without boundary, of dimension $d$: a subset with the structure of a smooth manifold without boundary, modelled on $\mathbb R^d$, for which the inclusion is a [smooth embedding](smooth-embeddings/smooth-embedding.md). For $x\in M$ regard the tangent space $T_xM$ as a linear subspace of $\mathbb R^m$, the image of the differential of the inclusion, and let $\nu_x=(T_xM)^\perp$ be its orthogonal complement for the standard inner product. The *normal bundle* of $M$ is

$$
\nu=\{(x,v)\in M\times\mathbb R^m : v\in\nu_x\},\qquad (x,v)\mapsto x .
$$

The spaces $\nu_x$ form a [smooth subbundle](../vector-bundles/smooth-sections-and-local-frames/is-cont-mdiff-subbundle.md) of rank $m-d$ of the trivial bundle $M\times\mathbb R^m$. So $\nu$ is a smooth vector bundle over $M$, and its total space is a smooth manifold without boundary of dimension $m$; the inclusion $\nu\to\mathbb R^m\times\mathbb R^m$ is a smooth embedding. At a point $(x,0)$ of the zero section

$$
T_{(x,0)}\nu=T_xM\oplus\nu_x\subset\mathbb R^m\oplus\mathbb R^m .
$$

The orthogonal projection $\mathbb R^m\to\nu_x$ has kernel $T_xM$ and induces an isomorphism $\mathbb R^m/T_xM\cong\nu_x$.

## Depends on

- [Smooth embeddings](smooth-embeddings/smooth-embedding.md)
- [Smooth subbundles by adapted frames](../vector-bundles/smooth-sections-and-local-frames/is-cont-mdiff-subbundle.md)
- [Vector bundle with $C^n$ transition maps](../vector-bundles/smooth-vector-bundles/vector-bundle-with-cn-transition-maps.md)
- [Charts on the total space of a fibre bundle](../vector-bundles/smooth-vector-bundles/charts-on-the-total-space-of-a-fibre-bundle.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md), for $\nu_x=(T_xM)^\perp$
- [Quotient module](../../../../Algebra/modules/quotient-module.md), for $\mathbb R^m/T_xM$

## Proof depends on

- [The local frame criterion for subbundles](../vector-bundles/smooth-sections-and-local-frames/is-cont-mdiff-subbundle-iff-exists-linea.md)
- [Injective differential gives an immersion](immersions/immersion-at-of-injective-mfderiv.md)
- [First isomorphism theorem for modules](../../../../Algebra/modules/first-isomorphism-theorem-modules.md), for $\mathbb R^m/T_xM\cong\nu_x$

## Expansion

A good expansion constructs local smooth frames of the spaces $\nu_x$, by projecting constant vectors of $\mathbb R^m$ orthogonally to the tangent spaces, takes the charts of the total space from these frames, and checks that the inclusion into $\mathbb R^m\times\mathbb R^m$ is an immersion and a homeomorphism onto its image.

## Sources

- J. M. Lee, [*Introduction to Smooth Manifolds*](https://doi.org/10.1007/978-1-4419-9982-5), 2nd ed., Springer GTM 218, 2013, Ch. 6: background for the normal bundle of a submanifold of Euclidean space.
- The smooth structure in the form stated, and the description of the tangent spaces along the zero section, are derived here.
