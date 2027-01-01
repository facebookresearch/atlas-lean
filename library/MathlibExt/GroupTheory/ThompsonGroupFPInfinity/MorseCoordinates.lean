/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.MorseBlock

/-!
# Critical coordinates and complementary upper chains

The three classes of basis labels have disjoint support. In positive degree,
a chain with zero lower and critical coordinates is supported on upper cells;
in degree zero all labels are critical.
-/

@[expose] public section

noncomputable section

namespace ThompsonCubical.Morse

open ThompsonPL

/-- The free group-ring module on the unmatched cells. -/
abbrev Reduced (n : ℕ) := Critical n →₀ GroupRing

/-- Insert critical coordinates into the full free module. -/
def coreIn (n : ℕ) : Reduced n →ₗ[GroupRing] Chains n :=
  Finsupp.lmapDomain GroupRing GroupRing Subtype.val

/-- Read the critical coordinates. -/
def coreOut (n : ℕ) : Chains n →ₗ[GroupRing] Reduced n :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

/-- Reading the critical coordinates undoes their insertion. -/
theorem coreOut_in {n : ℕ} (x : Reduced n) : coreOut n (coreIn n x) = x := by
  ext1 k
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective ..

/-- Inserting critical coordinates produces no lower coordinates. -/
theorem lower_coreIn {n : ℕ} (x : Reduced n) : lowerOut n (coreIn n x) = 0 := by
  ext1 v
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, e⟩
  have h := k.property
  rw [e, paired_lower] at h
  contradiction

/-- An upper-cell chain has no critical coordinates. -/
theorem core_upperIn {n : ℕ} (a : Pair n →₀ GroupRing) : coreOut (n + 1) (upperIn n a) = 0 := by
  ext1 k
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨u, e⟩
  have h := paired u
  rw [e, k.property] at h
  contradiction

/-- An upper-cell chain has no lower coordinates in its own degree. -/
theorem lower_upperIn {n : ℕ} (a : Pair n →₀ GroupRing) : lowerOut (n + 1) (upperIn n a) = 0 := by
  ext1 v
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨u, e⟩
  have h := paired u
  rw [e, paired_lower] at h
  contradiction

/-- Vanishing lower and critical coordinates characterize upper support in positive degree. -/
theorem upper_supported {n : ℕ} (x : Chains (n + 1)) (hL : lowerOut (n + 1) x = 0)
    (hK : coreOut (n + 1) x = 0) : ∃ a, upperIn n a = x := by
  let e : Pair n ↪ Label (n + 1) := ⟨Subtype.val, Subtype.val_injective⟩
  have hr : x ∈ Set.range (Finsupp.embDomain e) := by
    apply (Finsupp.mem_range_embDomain_iff ..).mpr
    intro σ hσ
    rcases cases_succ σ with hu | ⟨v, rfl⟩ | ⟨k, rfl⟩
    · exact hu
    · exact False.elim (Finsupp.mem_support_iff.mp hσ (DFunLike.congr_fun hL v))
    · exact False.elim (Finsupp.mem_support_iff.mp hσ (DFunLike.congr_fun hK k))
  obtain ⟨a, ha⟩ := hr
  exact ⟨a, (Finsupp.embDomain_eq_mapDomain e a).symm.trans ha⟩

/-- In degree zero the critical coordinates determine the whole chain. -/
theorem coreOut_zero_injective : Function.Injective (coreOut 0) := by
  intro x y h
  ext1 σ
  exact DFunLike.congr_fun h ⟨σ, zero_critical σ⟩

end ThompsonCubical.Morse
