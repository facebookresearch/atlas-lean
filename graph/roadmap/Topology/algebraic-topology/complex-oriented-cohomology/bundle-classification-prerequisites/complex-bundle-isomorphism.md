# Isomorphism of complex vector bundles over a fixed base

Fix a topological space $B$ and an integer $r>0$. For rank-$r$ complex vector bundles
$p:E\to B$ and $q:F\to B$, write $E\cong_B F$ if there is a homeomorphism $u:E\to F$
such that $q\circ u=p$ and, for each $b\in B$, the restriction $u_b:E_b\to F_b$ to
the fibres over $b$ is complex linear.

This is the restriction of bundle isomorphism to rank $r$. It fixes the base but need
not preserve any chosen frame.

## Depends on

- [Complex vector bundles of fixed rank](complex-vector-bundles.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Proof depends on

- [Composition of continuous maps](../../../topological-spaces/continuity-at-a-point-and-on-a-set/continuous-maps-composite-continuous.md)
- Identities, inverses and compositions of [linear equivalences](../../../../Algebra/modules/semilinear-equivalences/statement.md).

## Sources

- [Mitchell](README.md#complex-bundle-conventions), for the isomorphism convention.
- `ComplexTopologicalKTheory.BundleFamily.Iso` gives the fibrewise linear bijections with continuous forward and inverse maps on total spaces. `ComplexTopologicalKTheory.bundleIsoSetoid` uses their existence for bundles of arbitrary finite rank.
