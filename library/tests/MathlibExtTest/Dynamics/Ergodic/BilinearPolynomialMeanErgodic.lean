/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.BilinearPolynomialMeanErgodic

import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Count

/-! Uses of the mean ergodic theorem for bilinear polynomial averages. -/

@[expose] public section

namespace MathlibExtTest.Dynamics.Ergodic.BilinearPolynomialMeanErgodic

open MeasureTheory Polynomial Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Dynamics.PointwiseErgodicTheoremsWanted.PointwiseErgodicTheorems

/--
info: 'MathlibExt.Dynamics.PointwiseErgodicTheoremsWanted.PointwiseErgodicTheorems.theorem_1_17_i' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_1_17_i

-- The endpoint `p = 1`: products of square integrable functions along `n` and `n ^ 2`.
example {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∃ h : α → ℂ, MemLp h 1 μ ∧
      Tendsto (fun N : ℝ≥0 => eLpNorm (A T N X (X ^ 2) f g - h) 1 μ) atTop (𝓝 0) :=
  theorem_1_17_i hT (by rw [degree_X_pow]; exact le_rfl) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [ENNReal.inv_two_add_inv_two, inv_one]) (by simp) hf hg

-- An infinite measure: the shift of the integers with the counting measure.
example {f g : ℤ → ℂ} (hf : MemLp f 2 (Measure.count : Measure ℤ)) (hg : MemLp g 2 Measure.count) :
    ∃ h : ℤ → ℂ, MemLp h 1 Measure.count ∧ Tendsto (fun N : ℝ≥0 =>
      eLpNorm (A (MeasurableEquiv.addRight (1 : ℤ)) N X (X ^ 3 - X) f g - h) 1 Measure.count)
        atTop (𝓝 0) := by
  have hT : MeasurePreserving (MeasurableEquiv.addRight (1 : ℤ)) Measure.count Measure.count :=
    ⟨measurable_from_top, by
      ext s hs
      rw [MeasurableEquiv.map_apply, Measure.count_apply hs,
        Measure.count_apply (measurable_from_top hs)]
      exact congrArg _ (Set.encard_preimage_of_bijective
        (Equiv.addRight (1 : ℤ)).bijective s)⟩
  have hdeg : (2 : WithBot ℕ) ≤ (X ^ 3 - X : ℤ[X]).degree := by
    have h : (X ^ 3 - X : ℤ[X]).degree = 3 := by compute_degree!
    rw [h]; decide
  exact theorem_1_17_i hT hdeg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ENNReal.inv_two_add_inv_two, inv_one]) (by simp) hf hg

end MathlibExtTest.Dynamics.Ergodic.BilinearPolynomialMeanErgodic
