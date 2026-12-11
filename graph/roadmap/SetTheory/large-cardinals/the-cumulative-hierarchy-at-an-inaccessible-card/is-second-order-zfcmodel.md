# Is Second Order ZFCModel

Full second-order ZFC closure for a transitive set `M`. The power-set clause uses the
ambient `powerset`, not a power set computed inside `M`. Separation ranges over all
predicates on sets, and replacement over all functions from a member of `M` into `M`.

The clauses require transitivity and extensionality for membership restricted to `M`;
closure under the empty set, unordered pairing, union and the ambient power set; an
infinity witness in `M` containing `∅` and closed under `y ↦ y ∪ {y}`; and a
membership-minimal element of each nonempty member of `M`. They also require the subsets
and ranges from separation and replacement to belong to `M`. Finally, for each member
of `M` consisting of nonempty sets, a choice graph in `M` contains exactly one Kuratowski
pair for each input set, pairing it with a selected element and containing no other pairs.
