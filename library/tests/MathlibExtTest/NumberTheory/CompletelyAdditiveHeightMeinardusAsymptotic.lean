/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.NumberTheory.CompletelyAdditiveHeightMeinardusAsymptotic

/-!
# Tests for Meinardus' theorem
-/

open Filter MetaMathlibExt

section

variable {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (hb0 : ∃ k, 1 ≤ k ∧ b k ≠ 0) {G : ℂ → ℂ}

include hb hb0

-- A pole at one with residue one gives the exponent `π √(2n/3)` of the partition function.
example (hM : MeinardusHypotheses b 1 1 G) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (weightedPartitionCoeff b n))
      (fun n : ℕ => Real.pi * √(2 * n / 3)) := by
  have h := (meinardus_asymptotic hb hb0 one_pos one_pos hM).2
  have hz : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]
    norm_cast
  have h6 : √(6 : ℝ) = √2 * √3 := by
    rw [← Real.sqrt_mul zero_le_two]
    norm_num
  refine h.congr_right (.of_forall fun n => ?_)
  norm_num [Real.Gamma_two, hz, h6, ← Real.sqrt_eq_rpow, Real.sqrt_sq Real.pi_pos.le]
  field_simp
  rw [Real.sq_sqrt zero_le_two]

-- A pole at two gives growth of order `n ^ (2/3)` in the exponent.
example {A : ℝ} (hA : 0 < A) (hM : MeinardusHypotheses b 2 A G) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (weightedPartitionCoeff b n))
      (fun n : ℕ =>
        3 / 2 * (2 * A * (riemannZeta 3).re) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  have h := (meinardus_asymptotic hb hb0 two_pos hA hM).2
  have hg : Real.Gamma 3 = 2 := by simp [Nat.factorial]
  norm_num [hg, mul_comm A] at h
  norm_num
  exact h

-- The constant in front is positive, so the coefficients are eventually positive.
example {α A : ℝ} (hα : 0 < α) (hA : 0 < A) (hM : MeinardusHypotheses b α A G) :
    ∀ᶠ n in atTop, 0 < weightedPartitionCoeff b n := by
  obtain ⟨C₁, hC₁, h⟩ := (meinardus_asymptotic hb hb0 hα hA hM).1
  refine h.eventually_pos ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  positivity

end
