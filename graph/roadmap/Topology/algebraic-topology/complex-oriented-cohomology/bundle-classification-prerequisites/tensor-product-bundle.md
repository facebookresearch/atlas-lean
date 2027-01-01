# Tensor product of numerable complex vector bundles

Let $E,F$ be numerable complex vector bundles of positive integer ranks $r,s$ over a
compactly generated space $B$. Use products in compactly generated spaces. Take the
family of fibres $E_b\otimes_{\mathbb C} F_b$ with projection to $b\in B$.

On each member of a common numerable trivializing cover, let $u_b:E_b\to\mathbb C^r$
and $v_b:F_b\to\mathbb C^s$ be the fibre coordinates. Use the fibre map

$$
e\otimes d\longmapsto u_b(e)\otimes v_b(d)
$$

extended linearly, with the standard tensor basis identifying the target with $\mathbb C^{rs}$.
For changes of coordinates $P,Q$ in the two factors the new transition is $P\otimes Q$.

These charts give the total space a unique topology making them local trivializations.
The resulting bundle $E\otimes_{\mathbb C} F$ is numerable of rank $rs$ and its isomorphism
class depends only on $[E]$ and $[F]$.

## Depends on

- [Complex vector bundles of fixed rank](complex-vector-bundles.md)
- [Isomorphism classes of complex vector bundles](complex-bundle-quotient.md)
- [Numerable trivializations of a fibre bundle](numerable-trivializations-of-a-fibre-bundle.md)
- [Total space of an indexed family](../../../../SetTheory/sets-functions-relations/total-spaces-of-indexed-families/definition-of-total-spaces-of-indexed-families.md)
- [Tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md)
- [Tensor product of linear maps](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/tensor-product-of-semilinear-maps.md), over the identity of $\mathbb C$.

## Proof depends on

- [Common numerable trivializations](common-numerable-bundle-charts.md)
- [Coordinate vectors of a finite function space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/standard-bases-of-function-spaces/coordinate-vectors-of-a-finite-function-space.md)
- [Continuity into a product](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md)
- [Compact neighbourhoods inside a given neighbourhood](../../../compactness/compact-neighbourhood-bases/fitting-a-compact-neighbourhood-inside-a-given-o.md), in compact Hausdorff test spaces.
- [Compact generation of a product with a locally compact Hausdorff right factor](../../../not-yet-classified/compactly-generated-product/u-compactly-generated-space-prod-of-loca-2.md)

## Sources

[Miller](README.md#complex-bundle-conventions), for the tensor product convention.
`ComplexTopologicalKTheory.BundleTensorProduct` specifies tensor fibres and compatible charts
for a given output bundle. The construction of the topology, numerability and independence
of representatives are derived here.
