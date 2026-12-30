# Whitney sum of complex vector bundles

Let $p:E\to B$ and $q:F\to B$ be complex vector bundles of positive integer ranks $r,s$
over a topological space $B$. The fibrewise direct sum $E\oplus F$ has total space
$E\times_B F=\{(e,d):p(e)=q(d)\}$ with the subspace topology from $E\times F$ and
projection to the common base point. The fibre over $b$ is $E_b\oplus F_b$.

On a common trivializing set let $u_b:E_b\to\mathbb C^r$ and $v_b:F_b\to\mathbb C^s$
be the two fibre coordinates. Then

$$
(e,d)\longmapsto (b,u_b(e),v_b(d)),\qquad b=p(e)=q(d),
$$

gives bundle charts of rank $r+s$. If the two coordinates change by matrices $P,Q$ at $b$,
the sum coordinates change by the block diagonal matrix with blocks $P,Q$.

For numerable bundles in compactly generated spaces take the fibre product in that category.
These charts give a numerable bundle, and its isomorphism class depends only on $[E]$ and $[F]$.

## Depends on

- [Complex vector bundles of fixed rank](complex-vector-bundles.md)
- [Isomorphism classes of complex vector bundles](complex-bundle-quotient.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Numerable trivializations of a fibre bundle](numerable-trivializations-of-a-fibre-bundle.md)

## Proof depends on

- [Common numerable trivializations](common-numerable-bundle-charts.md)
- [Continuity into a product](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md)
- [Compact neighbourhoods inside a given neighbourhood](../../../compactness/compact-neighbourhood-bases/fitting-a-compact-neighbourhood-inside-a-given-o.md), in compact Hausdorff test spaces.
- [Compact generation of a product with a locally compact Hausdorff right factor](../../../not-yet-classified/compactly-generated-product/u-compactly-generated-space-prod-of-loca-2.md)

## Sources

[Miller](README.md#complex-bundle-conventions), for the direct sum convention. Mathlib's
`VectorBundle.prod` gives the ordinary product bundle over a common base.
`ComplexTopologicalKTheory.FiniteComplexBundle.sum` and `ComplexTopologicalKTheory.bundleClass_sum`
give addition on finite-rank bundles and their classes. Numerability is derived here.
