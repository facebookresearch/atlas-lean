/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HewerPolicyIteration
import Mathlib.Algebra.Order.Star.Real

/-! # Tests for `CSLibExt.MachineLearning.HewerPolicyIteration` -/

open Matrix

namespace CSLibExtTest.MachineLearning.HewerPolicyIteration

open CSLibExt.MachineLearning.LinearQuadraticRegulator

-- Test section: at a gain that is the greedy gain of its own cost matrix, policy iteration stays
-- put. If `P` is a positive semidefinite fixed point of the Riccati map whose gain `K` is
-- stabilizing, then `P_K = P`, so the greedy gain of `P_K` is `K` again.
example {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (hfix : riccatiMap A B Q R P = P) (hK : IsConvergent (A - B * riccatiGain A B R P)) :
    riccatiGain A B R
        (steinSeries (A - B * riccatiGain A B R P)
          (Q + (riccatiGain A B R P)ᵀ * R * riccatiGain A B R P)) = riccatiGain A B R P ∧
      IsConvergent (A - B * riccatiGain A B R P) := by
  have hPK : steinSeries (A - B * riccatiGain A B R P)
      (Q + (riccatiGain A B R P)ᵀ * R * riccatiGain A B R P) = P := by
    refine (eq_steinSeries hK ?_).symm
    rw [← add_assoc]
    exact eq_lyapunov_of_fixed hR hP hfix
  have h := (riccatiGain_stabilizing_and_improves hQ hR hK).1
  rw [hPK] at h ⊢
  exact ⟨rfl, h⟩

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

private theorem sc_inv {a : ℝ} (ha : a ≠ 0) : (sc a)⁻¹ = sc a⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [sc_mul, inv_mul_cancel₀ ha]; simp)

private theorem sc_posDef {a : ℝ} (ha : 0 < a) : (sc a).PosDef :=
  PosDef.one.smul ha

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

-- The Stein series of scalars, from a solution of the scalar Stein equation.
private theorem stein_eq {c w x : ℝ} (hc : |c| < 1) (hx : x = c * x * c + w) :
    steinSeries (sc c) (sc w) = sc x := by
  refine (eq_steinSeries (isConvergent_sc hc) ?_).symm
  ext i j
  fin_cases i; fin_cases j
  simp
  linarith

-- Test section: the scalar plant `x ↦ 2 x + u` with `Q = R = 1`. The gain `L = 2` gives
-- `A - B L = 0` and `P_L = 5`; its greedy gain is `L' = 10 / 6 = 5/3`, with `A - B L' = 1/3` and
-- `P_{L'} = (1 + 25/9) / (1 - 1/9) = 17/4 ≤ 5`.
example :
    riccatiGain (sc 2) (sc 1) (sc 1)
        (steinSeries (sc 2 - sc 1 * sc 2) (sc 1 + (sc 2)ᵀ * sc 1 * sc 2)) = sc (5 / 3) ∧
      steinSeries (sc 2 - sc 1 * sc (5 / 3)) (sc 1 + (sc (5 / 3))ᵀ * sc 1 * sc (5 / 3)) =
        sc (17 / 4) ∧ (17 / 4 : ℝ) ≤ 5 := by
  have hP : steinSeries (sc 2 - sc 1 * sc 2) (sc 1 + (sc 2)ᵀ * sc 1 * sc 2) = sc 5 := by
    simp only [sc_mul, sc_add, sc_sub, sc_transpose]
    exact stein_eq (by norm_num) (by norm_num)
  have hgain : riccatiGain (sc 2) (sc 1) (sc 1) (sc 5) = sc (5 / 3) := by
    simp only [riccatiGain, sc_mul, sc_add, sc_transpose]
    rw [sc_inv (by norm_num), sc_mul]
    norm_num
  have hP' : steinSeries (sc 2 - sc 1 * sc (5 / 3)) (sc 1 + (sc (5 / 3))ᵀ * sc 1 * sc (5 / 3)) =
      sc (17 / 4) := by
    simp only [sc_mul, sc_add, sc_sub, sc_transpose]
    exact stein_eq (by norm_num [abs_of_pos]) (by norm_num)
  refine ⟨by rw [hP, hgain], hP', ?_⟩
  have h := (riccatiGain_stabilizing_and_improves (A := sc 2) (B := sc 1)
    (sc_posDef one_pos).posSemidef (sc_posDef one_pos) (L := sc 2)
    (by rw [sc_mul, sc_sub]; exact isConvergent_sc (by norm_num))).2
  rw [hP, hgain, hP', sc_sub] at h
  have h00 := h.diag_nonneg (i := 0)
  simp at h00
  linarith

end CSLibExtTest.MachineLearning.HewerPolicyIteration
