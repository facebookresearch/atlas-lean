/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TorsionFreeFiniteRankFaithfulIrreducibleKourovka9Problem12

open MathlibExt.GroupTheory.LocallyFiniteSimpleFiniteRankKourovka1Problem23Wanted
open MathlibExt.GroupTheory.TorsionFreeFiniteRankFaithfulIrreducibleKourovka9Problem12Wanted

-- A faithful representation of the group provided by the theorem cannot have a finite carrier.
private theorem infinite_carrier :
    ∃ (G : Type) (_ : Group G), Group.IsSolvable G ∧ (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
      HasFiniteRank G ∧ ¬ Group.FG G ∧
      ∃ (k : Type) (_ : Field k) (_ : Finite k) (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (ρ : Representation k G V), Function.Injective ρ ∧ ρ.IsIrreducible ∧ Infinite V := by
  obtain ⟨G, grp, hs, ht, hr, hn, k, fld, fk, V, add, mod, ρ, hi, hir⟩ :=
    existsTorsionFreeFiniteRankFaithfulIrreducible_holds
  refine ⟨G, grp, hs, ht, hr, hn, k, fld, fk, V, add, mod, ρ, hi, hir, ?_⟩
  refine ⟨fun h ↦ hn ?_⟩
  have : Finite G :=
    Finite.of_injective (fun g ↦ ⇑(ρ g)) (fun _ _ e ↦ hi (DFunLike.coe_injective e))
  infer_instance
