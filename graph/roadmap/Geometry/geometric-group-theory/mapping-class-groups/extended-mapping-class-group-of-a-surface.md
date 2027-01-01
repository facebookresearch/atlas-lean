# Extended mapping class group of an orientable surface

Let $S$ be a connected orientable surface of finite type, with its punctures (or marked points) and its compact boundary $\partial S$, as on the page of the [mapping class group](mapping-class-group-of-a-surface.md) $\mathrm{Mod}(S)$.

**Definition (Extended mapping class group).** The **extended mapping class group** $\mathrm{Mod}^{\pm}(S)$ allows orientation-reversing homeomorphisms: let $\operatorname{Homeo}(S, \partial S)$ denote the group of all homeomorphisms $f : S \to S$ restricting to the identity on $\partial S$ and preserving the set of punctures as a set, equipped with the compact-open topology, and let $\operatorname{Homeo}_0(S, \partial S)$ be the connected component of the identity. Then

$$
\mathrm{Mod}^{\pm}(S) = \pi_0\bigl(\operatorname{Homeo}(S, \partial S)\bigr) = \operatorname{Homeo}(S, \partial S) / \operatorname{Homeo}_0(S, \partial S).
$$

It contains $\mathrm{Mod}(S)$ as an index-$2$ subgroup when $\partial S = \emptyset$. When $\partial S \ne \emptyset$, a homeomorphism that fixes $\partial S$ pointwise preserves the orientation, so $\mathrm{Mod}^{\pm}(S) = \mathrm{Mod}(S)$.

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [Classification of compact surfaces](../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md), for a model of the closed surface with a reflection and for the collapse of a surface with boundary to a graph
- [The relative fundamental class of an oriented compact manifold](../../../Topology/algebraic-topology/orientation-duality/relative-fundamental-class.md), with integer coefficients, for the case $\partial S \ne \emptyset$
- [Long exact sequence of a pair in singular homology](../../../Topology/algebraic-topology/homology-cohomology/singular-homology/homology-long-exact-sequence-pair.md) and [its naturality](../../../Topology/algebraic-topology/homology-cohomology/singular-homology/homology-long-exact-sequence-pair-naturality.md), for the pair of the surface and its boundary

## Sources

- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 2 (Section 2.1) (not read; unverified).
