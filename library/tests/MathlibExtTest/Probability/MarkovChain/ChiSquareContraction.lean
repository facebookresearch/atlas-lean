/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.ChiSquareContraction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # A two-state chain with a negative nonconstant eigenvalue -/

open Matrix ProbabilityTheory MathlibExt.Probability.AbsoluteSpectralGap
open MathlibExt.Probability.MarkovMixing (tvDist)

private noncomputable def K : Matrix (Fin 2) (Fin 2) ℝ := !![1/4, 3/4; 3/4, 1/4]
private noncomputable abbrev π : Fin 2 → ℝ := fun _ ↦ 1/2

private lemma stoch : K ∈ rowStochastic ℝ (Fin 2) := by
  apply mem_rowStochastic_iff_sum.mpr; constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [K]
  · intro i; fin_cases i <;> norm_num [K, Fin.sum_univ_two]

private lemma rev : IsDetailedBalance π K := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [K, π]

private lemma factor : l2ContractionFactor π K = 1/2 := by
  have hs := contractionFactor_spec π K (fun _ ↦ by norm_num [π])
    (by norm_num [π, Fin.sum_univ_two]) stoch rev
  obtain ⟨r, he, f, heig⟩ := hs.2.1.1
  have hmean := f.property.2
  simp only [π, Fin.sum_univ_two] at hmean
  have hf : f.val 1 = -f.val 0 := by linarith
  have h0 : f.val 0 ≠ 0 := by
    intro h; apply f.property.1; funext i; fin_cases i <;> simp [hf, h]
  have h := congrFun heig 0
  norm_num [K, mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, hf] at h
  have hr : r = -(1/2 : ℝ) := by
    apply mul_right_cancel₀ h0; linarith
  rw [← hs.1, he, hr]; norm_num

-- The chain switches states with probability 3/4. The sign of its nonconstant eigenvalue
-- alternates under iteration; its modulus, not the signed value, controls the error bounds.
example (t : ℕ) (x : Fin 2) :
    (∑ y, ((K ^ t) x y)^2 / π y) - 1 ≤ (1 / 4 : ℝ)^t ∧
    tvDist ((K ^ t).row x) π ≤ (1 / 2 : ℝ)^(t + 1) := by
  have hpos (i : Fin 2) : 0 < π i := by norm_num [π]
  have h := chi_square_contraction_and_transition_bounds hpos
    (by norm_num [π, Fin.sum_univ_two]) stoch rev t
  have hc := h.2.1 x
  have hv := h.2.2.2.1 x
  rw [factor] at hc hv
  constructor
  · simpa only [π, pow_mul, row_apply, show (1 / 2 : ℝ)^2 = 1/4 by norm_num,
      show (1 - 1/2 : ℝ) / (1/2) = 1 by norm_num, mul_one] using hc
  · simpa only [π, show (1 - 1/2 : ℝ) / (1/2) = 1 by norm_num, Real.sqrt_one, mul_one,
      pow_succ, mul_comm, one_mul] using hv
