/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.BergmanIntegerApproximation
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace BergmanIntegerApproximationTest
open MathlibExt.Analysis.InnerProductSpace.BergmanSpace Polynomial Complex Real Set
open scoped _root_.lp Polynomial ENNReal

-- At 1/2 + i, constants 0 and 1 have the same squared error 5/4. Rounding selects 1
-- the imaginary component is not discarded from the distance.
private noncomputable def tie : ℓ²(ℕ, ℂ) := lp.single 2 0 ((1 / 2 : ℂ) + I)

example : (roundedTaylor tie 0).coeff 0 = 1 := by
  rw [coeff_roundedTaylor]; norm_num [tie, lp.single_apply, round_eq]

example : ‖tie - integerPolynomial 0‖ ^ 2 = 5 / 4 ∧
    ‖tie - integerPolynomial 1‖ ^ 2 = 5 / 4 := by
  have s (z : ℂ) : ‖(lp.single 2 0 z : ℓ²(ℕ, ℂ))‖ = ‖z‖ := by simp
  have one : integerPolynomial 1 = lp.single 2 0 (1 : ℂ) := by
    apply lp.ext; funext k; rw [integerPolynomial_apply]; by_cases h : k = 0
    · subst k; simp [lp.single_apply]
    · simp [lp.single_apply, coeff_one, h]
  have zero : integerPolynomial 0 = 0 := by apply lp.ext; funext k; simp [integerPolynomial_apply]
  rw [one, zero, sub_zero, tie, ← lp.single_sub, s, s]
  constructor <;> rw [Complex.sq_norm, Complex.normSq_apply] <;> norm_num

-- An integer polynomial's literal disk integral agrees with its weighted coefficient energy:
-- 1 + 3 z² has norm squared 1 + 9/3 = 4, not 10 (the squared boundary L² norm for normalized
-- arc length).
example : π⁻¹ * (∫ z in Metric.ball (0 : ℂ) 1, ‖1 + 3 * z ^ 2‖^2) = 4 := by
  let P : ℤ[X] := 1 + 3 * X ^ 2
  have agree (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      (∑' k, integerPolynomial P k * (√(k + 1 : ℝ) : ℂ) * z ^ k) = 1 + 3 * z ^ 2 := by
    have h : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    rw [← bergmanEval_eq_tsum _ h, bergmanEval_integerPolynomial]; simp [P]
  have normP : ‖integerPolynomial P‖^2 = 4 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (integerPolynomial P)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← h.tsum_eq, tsum_eq_sum (s := Finset.range 3)]
    · simp [Finset.sum_range_succ, integerPolynomial_apply, P, Polynomial.coeff_X_pow,
        Polynomial.coeff_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, Real.sqrt_nonneg, div_pow]
      norm_num [Real.sq_sqrt]
    · intro k hk; have t : k ≠ 0 := by simp at hk; omega
      have u : k ≠ 2 := by simp at hk; omega
      simp [integerPolynomial_apply, P, Polynomial.coeff_X_pow, t, u, Polynomial.coeff_one]
  rw [← normP, ← bergman_disk_integral]; congr 1
  apply MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro z hz; exact congrArg (fun v : ℂ ↦ ‖v‖^2) (agree z hz).symm

-- The lacunary series ∑ z^(2^j) is not a polynomial, but its integer Taylor truncations
-- approximate it in A²: the energy on its support is bounded by ∑ (1/2)^j.

private def powers : Set ℕ := Set.range (fun j : ℕ ↦ 2 ^ j)
private noncomputable def sparseCoeff (k : ℕ) : ℂ := by
  classical exact powers.indicator (fun k : ℕ ↦ (√(k + 1 : ℝ) : ℂ)⁻¹) k

private lemma sparse_mem : Memℓp sparseCoeff 2 := by
  classical
  apply memℓp_gen; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have inj : Function.Injective (fun j : ℕ ↦ 2 ^ j) := Nat.pow_right_injective (by decide)
  let e := Equiv.ofInjective _ inj
  have bound : Summable (fun j : ℕ ↦ ((2: ℝ) ^ j + 1)⁻¹) := by
    apply Summable.of_nonneg_of_le (fun j ↦ by positivity) (f := fun j : ℕ ↦ (1 / 2: ℝ) ^ j)
    · intro j; rw [one_div, inv_pow]; apply inv_anti₀ (by positivity); linarith
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have sub : Summable (fun k : powers ↦ ((k.val : ℝ) + 1)⁻¹) := by
    apply e.summable_iff.mp; change Summable (fun j : ℕ ↦ (((2 ^ j : ℕ): ℝ) + 1)⁻¹)
    simpa using bound
  refine ((summable_subtype_iff_indicator (f := fun k : ℕ ↦ ((k: ℝ) + 1)⁻¹) (s :=
    powers)).mp sub).congr (fun k ↦ ?_)
  by_cases h : k ∈ powers
  · simp [sparseCoeff, h, Complex.norm_real, abs_of_nonneg, Real.sqrt_nonneg]
    exact (Real.sq_sqrt (by positivity)).symm
  · simp [sparseCoeff, h]
private noncomputable def sparse : ℓ²(ℕ, ℂ) := ⟨sparseCoeff, sparse_mem⟩

example : (⨅ P : ℤ[X], ‖sparse - integerPolynomial P‖ ^ 2) = 0 := by
  classical
  apply (iInf_integer_error_eq_zero_iff sparse).mpr; intro k
  have nz : (√(k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
    (by positivity))
  by_cases h : k ∈ powers
  · exact ⟨1, by simp [sparse, sparseCoeff, h, nz]⟩
  · exact ⟨0, by simp [sparse, sparseCoeff, h]⟩

example (P : ℤ[X]) : sparse ≠ integerPolynomial P := by
  classical
  intro eq; let k := 2 ^ (P.natDegree + 1)
  have pos : P.natDegree < k := by dsimp [k]; have := (P.natDegree + 1).lt_two_pow_self; omega
  have atK := congrArg (fun b : ℓ²(ℕ, ℂ) ↦ b k) eq
  have h : k ∈ powers := ⟨_, rfl⟩
  have nz : (√(k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
    (by positivity))
  simp [sparse, sparseCoeff, h, nz, integerPolynomial_apply,
    coeff_eq_zero_of_natDegree_lt pos] at atK

end BergmanIntegerApproximationTest
