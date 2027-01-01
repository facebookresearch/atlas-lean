# Pullback on isomorphism classes of complex vector bundles

Let $f:A\to B$ be a continuous map of topological spaces and let $p:E\to B$ be a complex
vector bundle of integer rank $r>0$. With the subspace topology from $A\times E$, the projection

$$
f^*E=A\times_B E=\{(a,e):f(a)=p(e)\}\longrightarrow A,\qquad (a,e)\longmapsto a,
$$

is a complex vector bundle of rank $r$. Its fibre at $a$ is identified with $E_{f(a)}$.
A chart with fibre coordinates $u_b:E_b\to\mathbb C^r$ over an open set $U\subseteq B$
gives the chart $(a,e)\mapsto(a,u_{f(a)}(e))$ over $f^{-1}(U)$.

The rule

$$
f^*:\operatorname{Vect}^{\mathbb C}_r(B)\longrightarrow\operatorname{Vect}^{\mathbb C}_r(A),
\qquad [E]\longmapsto[f^*E]
$$

is well defined. For compactly generated spaces take the compactly generated topology on
the fibre product. The same charts apply, and a numerable bundle has numerable pullback.

## Depends on

- [Isomorphism classes of complex vector bundles](complex-bundle-quotient.md)
- [Continuous map](../../../topological-spaces/continuous-map.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Numerable trivializations of a fibre bundle](numerable-trivializations-of-a-fibre-bundle.md)
- [Final topology from compact Hausdorff test maps](../../../compactness/the-compactly-generated-topology/final-topology-from-compact-hausdorff-test-maps.md)

## Proof depends on

- [Isomorphism over a fixed base](complex-bundle-isomorphism.md)
- [Continuity into a product](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md)
- [Compact neighbourhoods inside a given neighbourhood](../../../compactness/compact-neighbourhood-bases/fitting-a-compact-neighbourhood-inside-a-given-o.md), in compact Hausdorff test spaces.
- [Compact generation of a product with a locally compact Hausdorff right factor](../../../not-yet-classified/compactly-generated-product/u-compactly-generated-space-prod-of-loca-2.md)

## Sources

For the pullback and numerability conventions see
[Mitchell and Miller](README.md#complex-bundle-conventions).
Mathlib's `Bundle.Pullback` gives the indexed fibres and `VectorBundle.pullback`
the ordinary vector bundle structure. On ordinary classes use the rank-$r$ restriction of
`ComplexTopologicalKTheory.pullbackClasses`. The assertion about numerability is derived here.
