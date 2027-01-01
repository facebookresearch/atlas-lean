# Linear Hom bundles and the dual of a complex vector bundle

Let $E,F$ be numerable complex vector bundles of positive integer ranks $r,s$ over a
compactly generated space $B$. Use products in compactly generated spaces. Take the
family of complex-linear maps $T:E_b\to F_b$ with projection to $b\in B$.

On each member of a common numerable trivializing cover, let $u_b:E_b\to\mathbb C^r$
and $v_b:F_b\to\mathbb C^s$ be the fibre coordinates. Represent $T$ by the $s\times r$
matrix of $v_b\circ T\circ u_b^{-1}$.
For coordinate changes $u'_b=P u_b$ and $v'_b=Q v_b$ the matrix changes by

$$
M\longmapsto QMP^{-1}.
$$

These charts give the total space a unique topology making them local trivializations.
The resulting bundle $\operatorname{Hom}_{\mathbb C}(E,F)$ is numerable of rank $rs$ and
its isomorphism class depends only on $[E]$ and $[F]$.

Taking $F=B\times\mathbb C$ with its global chart gives the dual
$E^\vee=\operatorname{Hom}_{\mathbb C}(E,B\times\mathbb C)$ of rank $r$. Its row coordinates
change by $M\mapsto MP^{-1}$, with no complex conjugation.

## Depends on

- [Complex vector bundles of fixed rank](complex-vector-bundles.md)
- [Isomorphism classes of complex vector bundles](complex-bundle-quotient.md)
- [Numerable trivializations of a fibre bundle](numerable-trivializations-of-a-fibre-bundle.md)
- [Total space of an indexed family](../../../../SetTheory/sets-functions-relations/total-spaces-of-indexed-families/definition-of-total-spaces-of-indexed-families.md)
- [Linear map](../../../../Algebra/modules/linear-map.md), over $\mathbb C$.

## Proof depends on

- [Common numerable trivializations](common-numerable-bundle-charts.md)
- [Coordinate vectors of a finite function space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/standard-bases-of-function-spaces/coordinate-vectors-of-a-finite-function-space.md)
- [Continuity into a product](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md)
- [Compact neighbourhoods inside a given neighbourhood](../../../compactness/compact-neighbourhood-bases/fitting-a-compact-neighbourhood-inside-a-given-o.md), in compact Hausdorff test spaces.
- [Compact generation of a product with a locally compact Hausdorff right factor](../../../not-yet-classified/compactly-generated-product/u-compactly-generated-space-prod-of-loca-2.md)

## Sources

[Miller](README.md#complex-bundle-conventions), for Hom and dual conventions. Mathlib's
`Bundle.ContinuousLinearMap.vectorBundle` constructs the bundle of continuous linear maps
in the linear case, and `Bundle.Trivial.vectorBundle` gives the trivial bundle. The
assertions about numerability and classes are derived here.
