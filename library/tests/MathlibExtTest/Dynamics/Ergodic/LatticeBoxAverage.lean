/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.LatticeBoxAverage

/-!
# Checks for the weighted box averages of `ℤ ^ d` actions
-/

open MeasureTheory Filter Topology MathlibExt.Dynamics.Ergodic.LatticeBoxAverage
open MathlibExt.Dynamics.Ergodic.LatticeBoxAverage.Internal

namespace MathlibExtTest.Dynamics.Ergodic.LatticeBoxAverage

-- A box of side three in the plane has nine points, among them its lowest corner.
example : (box (0 : Fin 2 → ℤ) 3).card = 9 := by simp [card_box]

example : (0 : Fin 2 → ℤ) ∈ box 0 3 ∧ (fun _ => 3 : Fin 2 → ℤ) ∉ box 0 3 := by
  simp [mem_box]

-- Constant weights are slowly varying weights.
theorem isSlowWeight_one (d : ℕ) : IsSlowWeight (d := d) (fun _ _ => 1) 1 1 where
  bound _ _ := by simp
  slow N _ _ _ := by simp
  mean := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    simp [card_box, this]

-- The unweighted averages over squares converge to the integral.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddAction (Fin 2 → ℤ) Ω] [MeasurableConstVAdd (Fin 2 → ℤ) Ω]
    [ErgodicVAdd (Fin 2 → ℤ) Ω μ] {f : Ω → ℝ} (hf : Measurable f) (hfi : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ x ∈ box (0 : Fin 2 → ℤ) N, f (x +ᵥ ω)) / (N : ℝ) ^ 2)
      atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  filter_upwards [ae_tendsto_boxAvg (isSlowWeight_one 2) hf hfi] with ω hω
  simpa [boxAvg] using hω

-- The set of the maximal inequality is empty for the zero function.
example {Ω : Type*} [AddAction (Fin 2 → ℤ) Ω] (n : ℕ) : boxMax 2 (fun _ : Ω => 0) n 1 = ∅ := by
  ext ω
  simp only [boxMax, Finset.sum_const_zero, one_mul, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_exists, not_and, not_lt]
  intro N _ _
  positivity

end MathlibExtTest.Dynamics.Ergodic.LatticeBoxAverage
