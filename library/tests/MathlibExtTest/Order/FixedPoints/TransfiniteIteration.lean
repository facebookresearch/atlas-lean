/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Order.FixedPoints.TransfiniteIteration

/-!
# Tests for fixed points on a powerset by transfinite iteration

* Mathlib's `OrdinalApprox.lfpApprox f ⊥` and `OrdinalApprox.gfpApprox f ⊤` satisfy the recursion
  equations of the iterates from `∅` and from `Set.univ`, so the theorem's hypotheses can be met;
  applied to them, it gives the least and greatest fixed points of `f` as their union and
  intersection over the ordinals below the successor cardinal of `#S`.
* For the constant map with value `B`, the families `∅, B, B, …` and `Set.univ, B, B, …` satisfy
  the recursion equations, and the theorem gives `B` as both their union and their intersection
  over those ordinals.
-/

open Cardinal Order OrdinalApprox

universe u

namespace MathlibExtTest.Order.FixedPoints.TransfiniteIteration

variable {S : Type u} (f : Set S →o Set S)

-- `lfpApprox f ⊥` satisfies the recursion equations of the iterates from `∅`.
theorem lfpApprox_bot_isIterate :
    lfpApprox f ⊥ 0 = ∅ ∧ (∀ a, lfpApprox f ⊥ (a + 1) = f (lfpApprox f ⊥ a)) ∧
      ∀ a, IsSuccLimit a → lfpApprox f ⊥ a = ⋃ b < a, lfpApprox f ⊥ b := by
  refine ⟨lfpApprox_zero f, lfpApprox_add_one f bot_le, fun a ha => ?_⟩
  rw [lfpApprox_of_isSuccLimit f ha]
  ext x
  simp only [Set.mem_iUnion, Set.iSup_eq_iUnion, Subtype.exists, Set.mem_Iio, exists_prop]

-- `gfpApprox f ⊤` satisfies the recursion equations of the iterates from `Set.univ`.
theorem gfpApprox_top_isIterate :
    gfpApprox f ⊤ 0 = Set.univ ∧ (∀ a, gfpApprox f ⊤ (a + 1) = f (gfpApprox f ⊤ a)) ∧
      ∀ a, IsSuccLimit a → gfpApprox f ⊤ a = ⋂ b < a, gfpApprox f ⊤ b := by
  refine ⟨gfpApprox_zero f, gfpApprox_add_one f le_top, fun a ha => ?_⟩
  rw [gfpApprox_of_isSuccLimit f ha]
  ext x
  simp only [Set.mem_iInter, Set.iInf_eq_iInter, Subtype.forall, Set.mem_Iio]

-- Applied to them, the theorem gives the least and greatest fixed points of `f`.
example : f.lfp = ⋃ a < (succ #S).ord, lfpApprox f ⊥ a ∧
    f.gfp = ⋂ a < (succ #S).ord, gfpApprox f ⊤ a :=
  OrderHom.lfp_eq_biUnion_and_gfp_eq_biInter f _ _ (lfpApprox_bot_isIterate f).1
    (lfpApprox_bot_isIterate f).2.1 (lfpApprox_bot_isIterate f).2.2
    (gfpApprox_top_isIterate f).1 (gfpApprox_top_isIterate f).2.1
    (gfpApprox_top_isIterate f).2.2

-- For the constant map with value `B`, the families `∅, B, B, …` and `Set.univ, B, B, …` have
-- union and intersection `B` over the ordinals below the successor cardinal of `#S`.
example (B : Set S) :
    ⋃ a < (succ #S).ord, (if a = 0 then ∅ else B) = B ∧
      ⋂ a < (succ #S).ord, (if a = 0 then Set.univ else B) = B := by
  set f : Set S →o Set S := OrderHom.const (Set S) B
  have hlfp : f.lfp = B := le_antisymm (f.lfp_le le_rfl) (by rw [← f.map_lfp]; rfl)
  have hgfp : f.gfp = B := le_antisymm (by rw [← f.map_gfp]; rfl) (f.le_gfp le_rfl)
  -- A limit ordinal `a` has `1 < a`, and the families take the value `B` at `1`.
  have hone : ∀ a, IsSuccLimit a → (1 : Ordinal.{u}) < a := fun a ha => by
    simpa using ha.succ_lt ha.bot_lt
  obtain ⟨h1, h2⟩ := OrderHom.lfp_eq_biUnion_and_gfp_eq_biInter f
    (fun a => if a = 0 then ∅ else B) (fun a => if a = 0 then Set.univ else B)
    (by simp) (fun a => by simp [f]) (fun a ha => by
      have ha0 : a ≠ 0 := ha.ne_bot
      simp only [ha0, ↓reduceIte]
      refine le_antisymm (Set.subset_iUnion₂_of_subset 1 (hone a ha) (by simp)) ?_
      refine Set.iUnion₂_subset fun b _ => ?_
      split_ifs <;> simp)
    (by simp) (fun a => by simp [f]) (fun a ha => by
      have ha0 : a ≠ 0 := ha.ne_bot
      simp only [ha0, ↓reduceIte]
      refine le_antisymm ?_ (Set.iInter₂_subset_of_subset 1 (hone a ha) (by simp))
      refine Set.subset_iInter₂ fun b _ => ?_
      split_ifs <;> simp)
  exact ⟨h1.symm.trans hlfp, h2.symm.trans hgfp⟩

end MathlibExtTest.Order.FixedPoints.TransfiniteIteration
