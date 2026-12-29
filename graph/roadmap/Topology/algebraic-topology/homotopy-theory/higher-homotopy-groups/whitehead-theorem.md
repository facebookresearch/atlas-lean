# Whitehead’s theorem: a weak homotopy equivalence of CW complexes is a homotopy equivalence

Let $f : X \to Y$ be a [weak homotopy equivalence](weak-homotopy-equivalence.md) between [CW complexes](../cw-complex.md). Then $f$ is a [homotopy equivalence](../mapping-cylinders/homotopy-equivalence.md).

If $f$ is the inclusion of a [subcomplex](../cw-subcomplex.md) $X$ of $Y$, then $X$ is a deformation retract of $Y$: there is a homotopy from $\mathrm{id}_Y$ to a map with image in $X$ that fixes every point of $X$ throughout.

## Depends on

- [Weak homotopy equivalence: a map f: X → Y inducing isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for all n ≥ 0 and all basepoints x_0](weak-homotopy-equivalence.md)
- [CW complexes](../cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../cw-subcomplex.md)
- [Homotopy equivalence](../mapping-cylinders/homotopy-equivalence.md)

## Proof depends on

- [Long exact sequence of homotopy groups of a pair](homotopy-les-pair.md)
- [Compression lemma: for a CW pair (X, A) and a pair (Y, B) with B nonempty, if π_n(Y, B, y_0) = 0 for all y_0 and every n such that X − A has n-cells, then every map (X, A) → (Y, B) is homotopic rel A to a map into B](homotopy-compression-lemma.md)
- [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](../cellular-approximation-theorem.md)
- [Mapping cylinder](../mapping-cylinders/mapping-cylinder.md)
- [The mapping cylinder deformation retracts onto its target](../mapping-cylinders/deformation-retraction.md)
- [A homotopy equivalence f: X → Y induces isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for every n and every basepoint](homotopy-equivalence-homotopy-groups.md)

## Expansion

A good expansion treats the inclusion of a subcomplex with the compression lemma, and reduces the general case to it with the mapping cylinder of a cellular map. It also shows that this mapping cylinder is a CW complex that contains $X$ and $Y$ as subcomplexes.

## Sources

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf>, Theorem 4.5, p. 346, and p. 352 for arbitrary weak homotopy equivalences (not read; unverified).

The proof is derived here.
