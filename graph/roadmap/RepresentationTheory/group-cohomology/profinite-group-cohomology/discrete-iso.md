# Continuous cohomology of a discrete group is group cohomology

For a group `G` with the
discrete topology and a topological representation `X` of `G` over a commutative ring `k` with a
topology, the continuous cohomology `Hⁿ_cts(G, X)`, as a `k`-module, is isomorphic to the group
cohomology `Hⁿ(G, X)` of the underlying representation `X.toRep`. The isomorphism is induced by
`TopRep.homogeneousCochainsIso X`, as forgetting topologies preserves homology. This is the `TODO`
"Show that it coincides with `groupCohomology` for discrete groups" of Mathlib's
`Mathlib.RepresentationTheory.Homological.ContCohomology.Basic`.
