# Isomorphism classes of complex vector bundles

For a topological space $B$ and integer $r>0$, write $\operatorname{Vect}^{\mathbb C}_r(B)$
for the quotient of the rank-$r$ complex vector bundles over $B$ by isomorphism over $B$.
Take the bundle data in a fixed universe and form the quotient in a larger universe.

The class of a bundle $E\to B$ is denoted by $[E]$. Thus $[E]=[F]$ means there is a
homeomorphism from $E$ to $F$ over the identity of $B$ that is complex linear on each fibre.
This is a quotient set, with no topology specified. Numerability is not a condition on
membership.

## Depends on

- [Complex vector bundles of fixed rank](complex-vector-bundles.md)
- [Isomorphism of complex vector bundles over a fixed base](complex-bundle-isomorphism.md)
- [Quotient set](../../../../SetTheory/sets-functions-relations/quotient-set.md)

## Proof depends on

None.

## Sources

- [Mitchell](README.md#complex-bundle-conventions), for classes over a fixed base.
- Use the rank-$r$ part of `ComplexTopologicalKTheory.BundleClasses`, before group completion. The equality criterion for the ambient quotient is `ComplexTopologicalKTheory.bundleClass_eq_iff`.
