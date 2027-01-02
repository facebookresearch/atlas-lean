# Complex vector bundles of fixed rank

Let $B$ be a topological space and $r>0$ an integer. A complex vector bundle of rank $r$
over $B$ consists of a continuous projection $p:E\to B$ and a complex vector space
structure on each fibre $E_b=p^{-1}(\{b\})$, admitting the following local trivializations.
There is an open cover of $B$ and, for each member $U$, a homeomorphism

$$
p^{-1}(U)\longrightarrow U\times\mathbb C^r,\qquad e\longmapsto (p(e),u_{p(e)}(e)),
$$

where each $u_b:E_b\to\mathbb C^r$ is a complex-linear bijection. The model fibre has its
usual topology. Neither the cover nor the choice of trivializations is part of the bundle.

In compactly generated spaces use products in that category. A bundle there is **numerable**
if it admits a numerable open cover by such trivializing sets. The general definition over
an arbitrary topological space does not require numerability.

## Depends on

- [Continuous map](../../../topological-spaces/continuous-map.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Linear equivalences](../../../../Algebra/modules/semilinear-equivalences/statement.md), over the identity of $\mathbb C$.
- [Numerable covers by positive loci](numerable-covers-by-positive-loci.md)
- [Numerable trivializations of a fibre bundle](numerable-trivializations-of-a-fibre-bundle.md), for the compactly generated convention.

## Proof depends on

None.

## Sources

- [Mitchell and Miller](README.md#complex-bundle-conventions), for the ordinary and numerable conventions respectively.
- The fixed-rank convention restricts `ComplexTopologicalKTheory.FiniteComplexBundle` to bundles with fibre dimension $r$ everywhere. The ambient definition allows the dimension to vary between components.
- Mathlib's `FiberBundle` and `VectorBundle` use an indexed family of fibres with a trivialization atlas and continuous linear changes of coordinates. Here the model is $\mathbb C^r$.
