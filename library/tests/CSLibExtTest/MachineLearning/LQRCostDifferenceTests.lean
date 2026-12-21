/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LQRCostDifference

/-! # Tests for `CSLibExt.MachineLearning.LQRCostDifference` -/

open Matrix

namespace CSLibExtTest.MachineLearning.LQRCostDifference

open CSLibExt.MachineLearning.LinearQuadraticRegulator

-- The scalar matrix `c` as a `1 × 1` matrix.
private abbrev sc (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := c • 1

private theorem sc_mul (a b : ℝ) : sc a * sc b = sc (a * b) := by
  ext i j; fin_cases i; fin_cases j; simp [mul_comm]

private theorem sc_add (a b : ℝ) : sc a + sc b = sc (a + b) := by
  ext i j; fin_cases i; fin_cases j; simp

private theorem sc_sub (a b : ℝ) : sc a - sc b = sc (a - b) := by
  ext i j; fin_cases i; fin_cases j; simp

private theorem sc_transpose (a : ℝ) : (sc a)ᵀ = sc a := by
  ext i j; fin_cases i; fin_cases j; simp

-- A scalar matrix of modulus less than `1` is convergent.
private theorem isConvergent_sc {c : ℝ} (hc : |c| < 1) : IsConvergent (sc c) := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  have hμc : μ = c := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv0 (funext hcon)
    have hi' := congrFun h i
    have hlhs : (Matrix.toLin' ((sc c).map (RCLike.map ℝ ℂ)) v) i = (c : ℂ) * v i := by
      fin_cases i
      simp [Matrix.mulVec, dotProduct]
    rw [hlhs, Pi.smul_apply, smul_eq_mul] at hi'
    exact (mul_right_cancel₀ hi hi').symm
  rw [hμc, Complex.norm_real, Real.norm_eq_abs]
  exact hc

-- Test section: with `L' = L` the cost difference vanishes, and so does the Stein series of the
-- advantage matrix.
example {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] {A : Matrix σ σ ℝ}
    {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (hR : Rᵀ = R)
    {L : Matrix ι σ ℝ} (hL : IsConvergent (A - B * L)) :
    steinSeries (A - B * L)
        ((L - L)ᵀ * (R + Bᵀ * steinSeries (A - B * L) (Q + Lᵀ * R * L) * B) * (L - L) +
          (L - L)ᵀ * ((R + Bᵀ * steinSeries (A - B * L) (Q + Lᵀ * R * L) * B) * L -
            Bᵀ * steinSeries (A - B * L) (Q + Lᵀ * R * L) * A) +
          ((R + Bᵀ * steinSeries (A - B * L) (Q + Lᵀ * R * L) * B) * L -
            Bᵀ * steinSeries (A - B * L) (Q + Lᵀ * R * L) * A)ᵀ * (L - L)) = 0 := by
  have h := (cost_difference_eq_steinSeries hQ hR hL hL).1
  rw [sub_self] at h
  exact h.symm

-- Test section: the scalar plant `x ↦ 2 x + u` with `Q = R = 1`. The gain `L = 2` gives
-- `A - B L = 0` and `P_L = 5`; the gain `L' = 3/2` gives `F = 1/2` and `P_{L'} = 13/3`. Here
-- `D = -1/2`, `R + Bᵀ P_L B = 6`, `E_L = 2` and the advantage matrix is `-1/2`, so the theorem
-- yields the Stein series `-2/3 = -(1/2) / (1 - 1/4)` of `F = 1/2` and `-1/2`.
private theorem stein_eq {c w x : ℝ} (hc : |c| < 1) (hx : x = c * x * c + w) :
    steinSeries (sc c) (sc w) = sc x := by
  refine (eq_steinSeries (isConvergent_sc hc) ?_).symm
  ext i j
  fin_cases i; fin_cases j
  simp
  linarith

example : steinSeries (sc (1 / 2)) (sc (-1 / 2)) = sc (-2 / 3) := by
  have hF2 : sc 2 - sc 1 * sc 2 = sc 0 := by
    ext i j; fin_cases i; fin_cases j; norm_num
  have hF : sc 2 - sc 1 * sc (3 / 2) = sc (1 / 2) := by
    ext i j; fin_cases i; fin_cases j; norm_num
  have h := (cost_difference_eq_steinSeries (A := sc 2) (B := sc 1) (Q := sc 1) (R := sc 1)
    (L := sc 2) (L' := sc (3 / 2)) (by simp) (by simp)
    (by rw [hF2]; exact isConvergent_sc (by norm_num))
    (by rw [hF]; exact isConvergent_sc (by norm_num))).1
  have hW2 : sc 1 + (sc 2)ᵀ * sc 1 * sc 2 = sc 5 := by
    ext i j; fin_cases i; fin_cases j; norm_num
  have hW : sc 1 + (sc (3 / 2))ᵀ * sc 1 * sc (3 / 2) = sc (13 / 4) := by
    ext i j; fin_cases i; fin_cases j; norm_num
  have hP2 : steinSeries (sc 0) (sc 5) = sc 5 := stein_eq (by norm_num) (by ring)
  have hP : steinSeries (sc (1 / 2)) (sc (13 / 4)) = sc (13 / 3) :=
    stein_eq (by norm_num) (by norm_num)
  rw [hF2, hW2, hP2, hF, hW, hP] at h
  simp only [sc_mul, sc_add, sc_sub, sc_transpose] at h
  rw [show (13 / 3 - 5 : ℝ) = -2 / 3 by norm_num] at h
  rw [h]
  congr 2
  norm_num

end CSLibExtTest.MachineLearning.LQRCostDifference
