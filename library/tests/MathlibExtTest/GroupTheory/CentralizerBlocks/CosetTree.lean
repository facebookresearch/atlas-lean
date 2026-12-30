/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.CosetTree

/-!
# Tests for the coset tree of an amalgam

Take the common group to be trivial and both factors arbitrary.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.CosetTree

variable {G : Bool → Type} [∀ i, Group (G i)]

private def trivialMap (i : Bool) : Unit →* G i := 1

private theorem trivial_inj (i : Bool) : Function.Injective (trivialMap (G := G) i) :=
  fun _ _ _ ↦ Subsingleton.elim _ _

local notation "Φ" => trivialMap (G := G)

example (v w : Vertex Φ) : ∃! p : (graph Φ).Walk v w, p.IsPath :=
  (isTree trivial_inj).existsUnique_path v w

-- This turn really has distinct endpoints when the chosen factor element is nonidentity.
example (a : G false) (ha : a ≠ 1) (g : Monoid.PushoutI Φ)
    (h₁ : g • point Φ true 1 = point Φ true 1)
    (h₂ : g • point Φ false 1 = point Φ false 1)
    (h₃ : g • point Φ true (Monoid.PushoutI.of false a) =
      point Φ true (Monoid.PushoutI.of false a)) :
    g = 1 := by
  have hm : Malnormal (Φ false).range := by
    rintro x y hn ⟨z, rfl⟩
    exact (hn rfl).elim
  have hs : point Φ false 1 = point Φ false (Monoid.PushoutI.of false a) :=
    point_eq.mpr ⟨a, by simp⟩
  refine free_turn trivial_inj hm (adjacent Bool.false_ne_true _) ?_ ?_ h₁ h₂ h₃
  · rw [hs]
    exact adjacent Bool.false_ne_true _
  · intro he
    have h := point_eq.mp he
    rw [inv_one, one_mul] at h
    have h' := Subgroup.mem_inf.mpr ⟨show Monoid.PushoutI.of (φ := Φ) false a ∈
      (Monoid.PushoutI.of (φ := Φ) false).range from ⟨a, rfl⟩, h⟩
    rw [Monoid.PushoutI.inf_of_range_eq_base_range trivial_inj Bool.false_ne_true] at h'
    obtain ⟨d, hd⟩ := h'
    rw [← Monoid.PushoutI.of_apply_eq_base Φ false d] at hd
    exact ha (Monoid.PushoutI.of_injective trivial_inj false hd).symm

end MathlibExt.GroupTheory.CentralizerBlocks.CosetTree
