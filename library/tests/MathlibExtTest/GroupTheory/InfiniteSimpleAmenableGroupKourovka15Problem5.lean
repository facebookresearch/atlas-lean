/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.InfiniteSimpleAmenableGroupKourovka15Problem5
import MathlibExt.GroupTheory.JuschenkoMonod.Amenability
import MathlibExt.GroupTheory.JuschenkoMonod.CubeMass
import MathlibExt.GroupTheory.JuschenkoMonod.DiscreteWeights
import MathlibExt.GroupTheory.JuschenkoMonod.FiniteGeneration
import MathlibExt.GroupTheory.JuschenkoMonod.TowerSimplicity
import MathlibExt.GroupTheory.JuschenkoMonod.PermutationInvariance
import MathlibExt.GroupTheory.JuschenkoMonod.ToggleCorrelation

/-! # Tests for the Thue–Morse alternating group and finite-subset weights

The group contains a three-cycle that realizes any point's time-seven translate. The
coefficient tests specialize the product vector to the empty set and the singleton at zero.
-/

open MathlibExt.GroupTheory.JuschenkoMonod
open MathlibExt.GroupTheory.InfiniteSimpleAmenableGroupKourovka15Problem5Wanted
open scoped Topology symmDiff

example : Filter.Tendsto (fun n => permutationCorrelation n (Equiv.swap (0 : ℤ) 1))
    Filter.atTop (𝓝 1) := by
  let g : wobblingGroup := ⟨Equiv.swap (0 : ℤ) 1, 1, fun j => by
    by_cases h₀ : j = 0 <;> by_cases h₁ : j = 1 <;> simp_all [Equiv.swap_apply_def]⟩
  exact permutationCorrelation_tendsto g

example : (∑' E : Finset ℤ, subsetWeight 2 E * subsetWeight 2 (E ∆ {0})) /
    (∑' E : Finset ℤ, subsetWeight 2 E ^ 2) =
    (1 - Real.exp (-2) ^ 2) / (1 + Real.exp (-2) ^ 2) := by
  simpa [siteCoefficient] using toggleCorrelation (by decide : 0 < 2) 0

example (Y : SymbolicDynamics.FullShift.Subshift Bool ℤ) : TotallySeparatedSpace Y.carrier :=
  inferInstance

example : (∑ E ∈ ({0} : Finset ℤ).powerset, cubeMass {0} (fun _ => 1) E) = 1 :=
  cubeMass_sum _ _

example : infiniteFGSimpleAmenableGroup := infiniteFGSimpleAmenableGroup_holds

example : Group.FG ThueMorseAlternatingGroup ∧ IsSimpleGroup ThueMorseAlternatingGroup ∧
    IsAmenable ThueMorseAlternatingGroup :=
  ⟨thueMorseAlternatingGroup_fg, thueMorseAlternatingGroup_simple,
    thueMorseAlternatingGroup_amenable⟩

example : Infinite ThueMorseAlternatingGroup := thueMorseAlternatingGroup_infinite

example (x : thueMorseSubshift.carrier) : ∃ g : ThueMorseAlternatingGroup,
    g.val.val x = restrictedShift thueMorseSubshift 7 x ∧ g.val.val x ≠ x := by
  let T := restrictedShift thueMorseSubshift 1
  have free := thueMorseOrbit_injective x
  obtain ⟨t, ht⟩ := exists_cycle_to_translate T x free (show (7 : ℤ) ≠ 0 by decide)
  refine ⟨⟨t.cycle, t.cycle_mem⟩, ?_, ?_⟩
  · simpa only [T, restrictedShift_zpow] using ht
  · change t.cycle.val x ≠ x
    rw [ht]
    simpa [orbitPoint, T] using free.ne (show (7 : ℤ) ≠ 0 by decide)

example (n : ℕ) : subsetWeight n ∅ = 1 := by simp [subsetWeight]

example (n : ℕ) : subsetWeight n {0} = (1 - Real.exp (-n)) / (1 + Real.exp (-n)) := by
  simp [subsetWeight, siteCoefficient]

example : 0 < subsetWeight 1 {0} ∧ subsetWeight 1 {0} < 1 := by
  have ha : 0 < Real.exp (-1) := Real.exp_pos _
  have hb : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  simp only [subsetWeight, siteCoefficient, Finset.prod_singleton, Int.natAbs_zero,
    Nat.cast_zero, Nat.cast_one, neg_zero, zero_div, Real.exp_zero, mul_one]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
