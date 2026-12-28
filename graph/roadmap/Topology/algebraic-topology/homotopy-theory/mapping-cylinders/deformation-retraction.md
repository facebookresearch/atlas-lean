# The mapping cylinder deformation retracts onto its target

Let $f\colon X\to Y$ be a continuous map of topological spaces. In its
[mapping cylinder](mapping-cylinder.md) $M_f$, let $i\colon X\to M_f$ and
$j\colon Y\to M_f$ be the continuous maps $i(x)=[(x,0)]$ and $j(y)=[y]$.
Then $j$ is a [homeomorphism](../../../topological-spaces/homeomorphism.md)
onto its image with the subspace topology. The continuous map $r\colon M_f\to Y$ given by

$$r([(x,s)])=f(x),\qquad r([y])=y\qquad (s\in[0,1])$$

satisfies $r\circ i=f$ and $r\circ j=\mathrm{id}_Y$. There is a
[deformation retraction](../homotopy-relative-to-a-subspace.md) of $M_f$ onto
$j(Y)$: a homotopy from $\mathrm{id}_{M_f}$ to $j\circ r$ fixing every point
of $j(Y)$ throughout.

## Proof sketch

Write $I=[0,1]$ and let $q\colon (X\times I)\sqcup Y\to M_f$ be the quotient
map. The formulas for $r$ agree at $(x,1)\sim f(x)$, so the continuous map
on the disjoint union [factors through the quotient](../../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-factorisation.md).
Its values give both composite identities. The restriction of $r$ to $j(Y)$
is a continuous inverse to $j\colon Y\to j(Y)$.

Define $H\colon I\times M_f\to M_f$ by sliding each cylinder point up to
height one while keeping the target fixed:

$$H(t,[(x,s)])=[(x,(1-t)s+t)],\qquad H(t,[y])=[y].$$

At $s=1$ the height stays one, so these formulas respect the identifications.
Since $I$ is locally compact, [the product of its identity with $q$ is a quotient map](../../../not-yet-classified/quotient-product/prod-map-right.md).
Thus [continuity can be checked before taking the quotient](../../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md),
where the two formulas are continuous on their respective summands. At time
zero the map is the identity, and at time one the relation $[(x,1)]=j(f(x))$
gives $j\circ r$.

## Informally uses

- [Factoring continuous maps through a quotient map](../../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-factorisation.md)

## Sources

- ATLAS, `MappingCylinder.deformation_retracts_onto_target` and the explicit homotopy `MappingCylinder.deformation` in `MathlibExt.Topology.Homotopy.MappingCylinder`.
- [Allen Hatcher, *Algebraic Topology* (online edition, Chapter 0, pp. 2–3 and proof of Corollary 0.21, p. 17)][hatcher2022online] (not read; unverified).

[hatcher2022online]: https://pi.math.cornell.edu/~hatcher/AT/AT.pdf
