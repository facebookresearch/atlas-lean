# Submersions

- [Submersion](submersion/README.md)
- [Changing the target chart of a submersion at a point](exists-dom-chart-of-cod-chart.md)
- [Local first integrals of an involutive distribution](local-first-integrals.md)
- [Composition of submersions at a point with chosen complements](comp.md)
- [Composition of submersions with chosen complements](comp-3.md)
- [Composition of submersions at a point](submersion-at-comp.md)
- [Composition of submersions](submersion-comp.md)
- [Surjective differential into a finite-dimensional manifold gives a submersion](of-surjective-mfderiv.md)
- [Surjective differential gives a submersion between finite-dimensional manifolds](submersion-at-of-surjective-mfderiv.md)
- [Lifting a vector field through a surjective submersion](vector-fields-related-by-a-submersion.md)
- [Smoothness of the maximal flow](smooth-dependence-of-the-maximal-flow.md)
- [Flows of related vector fields](flows-of-related-vector-fields.md)
- [Complete lifts of coordinate fields](complete-lifts-of-coordinate-fields.md)
- [An ordered flow product over Euclidean space](ordered-flow-product-over-euclidean-space.md)
- [Ehresmann local product at a fibre](ehresmann-local-product-at-a-fibre.md)
- [Fixed-fibre charts on a connected base](fixed-fibre-charts-on-a-connected-base.md)
- [Horizontal lifts for a submersion](horizontal-lifts-for-a-submersion.md)
- [A horizontal distribution from a metric](horizontal-distribution-from-a-metric.md)
- [Horizontal transport with compact model fibre](transport-with-compact-model-fibre.md)
- [Written In Ext Chart At proj](written-in-ext-chart-at-proj.md)
- [Has MFDeriv At proj](has-mfderiv-at-proj.md)
- [Mfderiv proj](mfderiv-proj.md)
- [Surjective mfderiv proj](surjective-mfderiv-proj.md)
- [Is Submersion At Of Complement proj](is-submersion-at-of-complement-proj.md)
- [Is Submersion Of Complement proj](is-submersion-of-complement-proj.md)
- [Is Submersion proj](is-submersion-proj.md)
- [Exists cont MDiff On section](exists-cont-mdiff-on-section.md)
- [Surjective mfderiv of section](surjective-mfderiv-of-section.md)
- [Of exists section](of-exists-section.md)
- [Forall is Submersion At iff forall exists section](forall-is-submersion-at-iff-forall-exist.md)
- [Map nhds eq](map-nhds-eq.md)
- [Is Open Map of forall is Submersion At](is-open-map-of-forall-is-submersion-at.md)
- [Is Quotient Map of forall is Submersion At](is-quotient-map-of-forall-is-submersion.md)
- [Is Quotient Map](is-quotient-map.md)
- [Cont MDiff iff cont MDiff comp of forall is Submersion At](cont-mdiff-iff-cont-mdiff-comp-of-forall.md)
- [Exists Unique cont MDiff comp eq of forall is Submersion At](exists-unique-cont-mdiff-comp-eq-of-fora.md)
- [Exists Unique diffeomorph comp eq of forall is Submersion At](exists-unique-diffeomorph-comp-eq-of-for.md)
- [Godement’s criterion for a smooth quotient by an equivalence relation](smooth-quotients-from-the-orbit-relation.md)

## Proper submersions

A submersion chart describes a neighbourhood of one source point. An [Ehresmann chart](ehresmann-local-product-at-a-fibre.md) describes the whole inverse image of a neighbourhood in the base. The distinction matters even for finite fibres: Paulin’s map $x\mapsto x^3-3x$ on $\mathbb R\setminus\{-1,1\}$ is a surjective submersion whose fibre cardinality is not locally constant (§2.1, p. 137).

For a continuous map $p:E\to B$ of manifolds, properness means that [compact sets have compact inverse images](../../../../../Topology/compactness/properness-test-on-compact-subsets.md). Such a map is [closed](../../../../../Topology/compactness/proper-maps-send-closed-sets-to-closed-sets.md). If an open set $W$ contains the fibre at $b$, the [set of values whose whole fibres lie in $W$](../../../../../Topology/compactness/open-sets-containing-whole-fibres.md) is an open neighbourhood of $b$. For a proper submersion the image is also [open](submersion/is-open-map.md). On each connected component it meets, the [fixed-fibre formulation](fixed-fibre-charts-on-a-connected-base.md) uses a single model. It does not assert a global product. The double cover of a circle in Dundas, Example 9.5.2, illustrates the distinction.

The [ordered flows](ordered-flow-product-over-euclidean-space.md) give a construction without a choice of horizontal distribution. Alternatively, Paulin uses [related fields](vector-fields-related-by-a-submersion.md) near a compact fibre. For [transport](transport-with-compact-model-fibre.md), choose a [horizontal distribution](horizontal-lifts-for-a-submersion.md), for instance [one from a metric](horizontal-distribution-from-a-metric.md). In the proper case the model fibre is compact. Transport along a chosen path compares the endpoint fibres, with no assertion of path independence.

### Finite differentiability

Paulin’s 2018–2019 notes (§2.6, Theorem 2.5) state without proof that for $r\in\{1,2,\ldots\}\cup\{\infty\}$ a proper surjective $C^r$ submersion between $C^r$ manifolds has $C^r$ local trivializations. These are $C^r$ diffeomorphisms $p^{-1}(U)\to U\times F$ over open base neighbourhoods $U$, for a $C^r$ manifold $F$. This is not the finite-order conclusion of the connection argument in Cisneros-Molina and Menegon, Theorem 6.3: for a proper $C^\ell$ submersion between paracompact smooth manifolds, $2\le\ell\le\infty$, that theorem gives $C^{\ell-1}$ trivializations over the image.

## Sources for proper submersions

- Frédéric Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=137), 2026–2027 course, PDF dated 10 December 2026, §2.1, pp. 136–140, the cubic example, Theorem 2.1 and Lemma 2.2.
- Frédéric Paulin, [*Groupes et géométries*, lecture of 20 October 2026](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/NotescoursGroupGeo20oct26.pdf#page=2), handwritten p. 19, statement of the smooth theorem.
- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=80), §3.6, p. 80, Theorem 3.5 and the cubic (not read; unverified); exercise E.88, p. 118 (not read; unverified); solution, pp. 134–135 (not read; unverified).
- Frédéric Paulin, [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=25), preliminary 2018–2019 course notes, PDF dated 1 June 2023, §2.6, pp. 49–50, definition and Theorem 2.5.
- Ivan Kolář, Peter W. Michor and Jan Slovák, [*Natural Operations in Differential Geometry*](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=80), authors’ PDF dated 2 May 2005, Lemma 9.2, p. 77, and §§9.8–9.10, pp. 80–82.
- Bjørn Ian Dundas, [*Differential Topology*](https://margalit.droppages.net/classes/math6452Fall2019/Dundas.pdf#page=165), 10 January 2013, §§8.2–8.3, pp. 144–148, and §9.5, Example 9.5.2, Theorem 9.5.6 and Lemma 9.5.8, pp. 165–168.
- J. L. Cisneros-Molina and A. Menegon, [*Milnor fibration theorem for differentiable maps*](https://link.springer.com/content/pdf/10.1007/s40687-024-00431-4.pdf#page=9), *Res. Math. Sci.* **11** (2024), article 19, §6, pp. 9–11, especially Theorem 6.3.
- Tau Ceti Project, [*Smooth principal bundles, connections, and holonomy*, B1.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/SmoothBundlesConnections/README.md#L750-L781), for the choice of a model fibre on each component.
