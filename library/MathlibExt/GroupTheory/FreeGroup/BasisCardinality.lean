/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
public import Mathlib.SetTheory.Cardinal.Defs

/-!
# Cardinality of a free basis

The construction of an isomorphism from a bijection of generators and the recovery of a bijection
from an isomorphism give the classification by cardinality. For a subset of a group, the unique
extension property identifies the group with the free group on that subset.
-/

open Cardinal

universe u v

namespace FreeGroup

/-- **Free groups on two sets are isomorphic exactly when the sets have the same cardinality.**
The sets $X$ and $Y$ may be infinite. The cardinalities are compared in a common universe.

See also J. S. Milne, Group Theory, version 4.01 (November 6, 2025) (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem nonempty_mulEquiv_iff_lift_cardinalMk_eq {X : Type u} {Y : Type v} :
    Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y := by
  rw [Cardinal.lift_mk_eq']
  exact ⟨Nonempty.map Equiv.ofFreeGroupEquiv, Nonempty.map freeGroupCongr⟩

/-- **All free generating sets of a free group have the same cardinality.**
Let $S$ and $T$ be subsets of a group $F$. Suppose that for each of these subsets every map to
any group extends uniquely to a homomorphism from $F$. Then $S$ and $T$ have the same cardinality,
even when infinite. It suffices to test groups in the universe of $F$: the extension property
already identifies $F$ with the free group on the given subset.

See also Clara Löh, Geometric Group Theory, lecture notes, Universität Regensburg, summer semester
2022 (version of July 29, 2022) (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem cardinalMk_eq_of_unique_lift {F : Type u} [Group F] {S T : Set F}
    (hS : ∀ {G : Type u} [Group G] (f : S → G), ∃! g : F →* G, ∀ s : S, g s = f s)
    (hT : ∀ {G : Type u} [Group G] (f : T → G), ∃! g : F →* G, ∀ t : T, g t = f t) :
    #S = #T := by
  let b := FreeGroupBasis.ofUniqueLift S Subtype.val hS
  let c := FreeGroupBasis.ofUniqueLift T Subtype.val hT
  simpa using nonempty_mulEquiv_iff_lift_cardinalMk_eq.mp ⟨b.repr.symm.trans c.repr⟩

end FreeGroup
