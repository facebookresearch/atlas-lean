/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.UniversalHashing
public import MathlibExt.InformationTheory.UniversalSeedCapacity

/-!
# Indexed universality and the raw collision count bound

`MathlibExt.InformationTheory.UniversalSeedCapacity.CollisionBound` is a counting condition on
a table `S → X → Y`: distinct keys agree on at most `|S| / |Y|` seed labels. It holds for an
empty seed type. This file identifies it with the indexed universality `IsUniversalOn` on the
full seed set, after reindexing the outputs by `Fin |Y|`, once the seed type is nonempty and
the output type has at least one element.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.UniversalHashing

open MathlibExt.InformationTheory.UniversalSeedCapacity

/-- **Indexed universality on all seeds is the collision count bound.** For finite types of
seed labels $S$, keys $X$ and outputs $Y$ and a table $(s, x) \mapsto \mathrm{table}\,s\,x$,
reindex the outputs by `Fintype.equivFin Y`. The resulting family is universal on the full
seed set (`IsUniversalOn`) if and only if $Y$ is nonempty, $S$ is nonempty and the table
satisfies `CollisionBound`.

Source: derived here, by unfolding both definitions. -/
theorem isUniversalOn_univ_iff_collisionBound {S X Y : Type*} [Fintype S]
    [Fintype Y] [DecidableEq Y] (table : S → X → Y) :
    IsUniversalOn (Finset.univ : Finset S) (fun s x ↦ Fintype.equivFin Y (table s x)) ↔
      0 < Fintype.card Y ∧ Nonempty S ∧ CollisionBound table := by
  simp [IsUniversalOn, CollisionBound, agreements, mul_comm, Finset.univ_nonempty_iff]

end Cslib.Algorithms.Lean.UniversalHashing
