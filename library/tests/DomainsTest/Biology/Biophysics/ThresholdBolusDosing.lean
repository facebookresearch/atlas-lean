/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ThresholdBolusDosing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Tests: the threshold effect at and between its thresholds, the tumor matrix for three
compartments, the dosing profile on a cycle, explicit solutions of the frozen-effect system
(decay through a resonant transit compartment, growth with one transit compartment), the
per-cycle law in the drug-free regime, and the two closed forms of the exponent at parameters
where the logarithms are integers. -/

namespace DomainsTest.Biology.Biophysics.ThresholdBolusDosing

open Real Set Filter Topology
open Polynomial (X C)
open scoped Matrix
open Domains.Biology.Biophysics.ThresholdBolusDosing

/-- The effect is `0` up to `θlo = 1`, linear with slope `2` up to `θhi = 3`, and saturates at
`2 (3 - 1) = 4`. -/
example : thresholdEffect 2 1 3 (1 / 2) = 0 ∧ thresholdEffect 2 1 3 1 = 0 ∧
    thresholdEffect 2 1 3 2 = 2 ∧ thresholdEffect 2 1 3 3 = 4 ∧ thresholdEffect 2 1 3 5 = 4 := by
  norm_num [thresholdEffect]

/-- With three compartments the tumor matrix is the lower triangular matrix of the page. -/
example (β₁ k₁ g : ℝ) :
    tumorMatrix 3 β₁ k₁ g = !![β₁ - g, 0, 0; g, -k₁, 0; 0, k₁, -k₁] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tumorMatrix]

/-- Its characteristic polynomial at proliferation rate `1`, transit rate `1` and the frozen
concentration `2`, where the effect `thresholdEffect 2 1 3 2` is `2`, is `(X + 1)³`. -/
example : (tumorMatrix 3 1 1 (thresholdEffect 2 1 3 2)).charpoly = (X + C 1) ^ 3 := by
  have h := ((per_cycle_tumor_growth_exponent (β₁ := 1) (k₁ := 1) (q := 2) (θlo := 1) (θhi := 3)
    (ζ := 1) (lam := 1) (τ := 1) one_pos two_pos one_pos (by norm_num) one_pos one_pos
    one_pos).2.1 3 2).2.1
  have hγ : thresholdEffect 2 1 3 2 = 2 := by norm_num [thresholdEffect]
  rw [h, hγ]
  norm_num
  ring

/-- Doses every `2`: at `t = 3`, one unit of time into the second cycle, the concentration is
`ζ e^{-lam}`. -/
example (ζ lam : ℝ) (hζ : 0 < ζ) (hlam : 0 < lam) :
    periodicBolusConcentration ζ lam 2 3 = ζ * exp (-lam) := by
  have h := (per_cycle_tumor_growth_exponent (β₁ := 0) (q := 1) (θlo := 1) (θhi := 2) one_pos
    one_pos one_pos one_lt_two hζ hlam two_pos).1 1 3 (by norm_num)
  rw [h]
  norm_num

-- The tumor matrix with two compartments acting on a vector.
private theorem tumorMatrix_two_mulVec (β₁ k₁ g : ℝ) (v : Fin 2 → ℝ) :
    tumorMatrix 2 β₁ k₁ g *ᵥ v = ![(β₁ - g) * v 0, g * v 0 - k₁ * v 1] := by
  ext i
  fin_cases i
  · simp [tumorMatrix, Matrix.mulVec, dotProduct]
  · simp [tumorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Decay through a resonant transit compartment: with `β₁ = 0`, effect `1` and `k₁ = 1`, both
eigenvalues are `-1`, and the solution `(e^{-t}, t e^{-t})` tends to `0`. -/
example : Tendsto (fun t : ℝ => ![exp (-t), t * exp (-t)]) atTop (𝓝 0) := by
  have hγ : thresholdEffect 1 1 2 2 = 1 := by norm_num [thresholdEffect]
  have h := ((per_cycle_tumor_growth_exponent (β₁ := 0) (ζ := 1) (lam := 1) (τ := 1) one_pos
    one_pos one_pos one_lt_two one_pos one_pos one_pos).2.1 2 2).2.2.1
  rw [hγ] at h
  refine h (by norm_num) _ fun t _ => ?_
  rw [tumorMatrix_two_mulVec, hasDerivAt_pi, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · have h1 : HasDerivAt (fun x => exp (-x)) (exp (-t) * (-1)) t := (hasDerivAt_neg t).exp
    exact h1.congr_deriv (by ring)
  · have h2 : HasDerivAt (fun x => x * exp (-x)) (1 * exp (-t) + t * (exp (-t) * (-1))) t :=
      (hasDerivAt_id' t).mul (hasDerivAt_neg t).exp
    exact h2.congr_deriv (by ring)

/-- Growth with one transit compartment: with `β₁ = 2`, effect `1` and `k₁ = 1`, the solution
`(e^t, sinh t)` from `(1, 0)` gives `e^t ≤ e^t + sinh t ≤ 1 + 2 (e^t - 1)` for `t ≥ 0`. -/
example {t : ℝ} (ht : 0 ≤ t) : exp t ≤ exp t + sinh t ∧ exp t + sinh t ≤ 1 + 2 * (exp t - 1) := by
  have hγ : thresholdEffect 1 1 2 2 = 1 := by norm_num [thresholdEffect]
  have h := ((per_cycle_tumor_growth_exponent (β₁ := 2) (ζ := 1) (lam := 1) (τ := 1) one_pos
    one_pos one_pos one_lt_two one_pos one_pos one_pos).2.1 2 2).2.2.2
  rw [hγ] at h
  have hx : ∀ s, 0 < s → HasDerivAt (fun s : ℝ => ![exp s, sinh s])
      (tumorMatrix 2 2 1 1 *ᵥ ![exp s, sinh s]) s := by
    intro s _
    rw [tumorMatrix_two_mulVec, hasDerivAt_pi, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · exact (hasDerivAt_exp s).congr_deriv (by ring)
    · exact (hasDerivAt_sinh s).congr_deriv (by rw [cosh_eq, sinh_eq]; ring)
  have hc : ContinuousOn (fun s : ℝ => ![exp s, sinh s]) (Ici 0) :=
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn
  have h0 : (0 : Fin 2 → ℝ) ≤ ![exp 0, sinh 0] := fun i => by fin_cases i <;> simp
  obtain ⟨-, -, hlo, hhi⟩ := h (by norm_num) _ hc hx h0 t ht
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hlo hhi
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, exp_zero, sinh_zero,
    one_mul, div_one, add_zero] at hlo hhi
  exact ⟨hlo, by linarith⟩

/-- Drug-free regime: when the dose `ζ` does not exceed `θlo`, `e^{β₁ t}` solves the equation of
`x₁` on the first cycle, and the per-cycle law gives `Ψ = β₁ τ`. -/
example {β₁ ζ lam τ : ℝ} (hζ : 0 < ζ) (hζlo : ζ ≤ 1) (hlam : 0 < lam) (hτ : 0 < τ) :
    cycleExponent β₁ 1 1 2 ζ lam τ = β₁ * τ := by
  have h := per_cycle_tumor_growth_exponent (β₁ := β₁) (k₁ := 1) one_pos one_pos one_pos
    one_lt_two hζ hlam hτ
  have hcycle := (h.2.2.1 0 (fun t => exp (β₁ * t)) (by fun_prop) fun t ht => by
    have hu : periodicBolusConcentration ζ lam τ t ≤ 1 := by
      rw [h.1 0 t ⟨ht.1.le, ht.2⟩]
      have hexp : exp (-lam * (t - (0 : ℕ) * τ)) ≤ 1 := by
        rw [exp_le_one_iff]
        have ht0 : 0 < t := by simpa using ht.1
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        nlinarith
      nlinarith [exp_pos (-lam * (t - (0 : ℕ) * τ))]
    have hγ : thresholdEffect 1 1 2 (periodicBolusConcentration ζ lam τ t) = 0 := by
      unfold thresholdEffect
      split_ifs with h1 h2
      · rfl
      · rw [show periodicBolusConcentration ζ lam τ t = 1 by linarith]
        ring
      · linarith
    rw [hγ]
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul β₁).exp).1
  simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, mul_zero, exp_zero] at hcycle
  have := congrArg log hcycle
  rwa [log_exp, log_exp, eq_comm] at this

/-- The closed forms when the dose lies between the thresholds: with `θlo = 1`, `θhi = 4`,
`ζ = e`, `lam = 1` and `τ = 2`, the concentration reaches `θlo` at time `1` and
`Ψ = 2 β₁ - q (e - 2)`. -/
example (β₁ q : ℝ) (hq : 0 < q) :
    cycleExponent β₁ q 1 4 (exp 1) 1 2 = 2 * β₁ - q * (exp 1 - 2) := by
  have he : exp 1 < 4 := by linarith [exp_one_lt_three]
  have he1 : 1 < exp 1 := one_lt_exp_iff.mpr one_pos
  obtain ⟨h1, -⟩ := (per_cycle_tumor_growth_exponent (β₁ := β₁) (k₁ := 1) one_pos hq one_pos
    (by norm_num) (exp_pos 1) one_pos two_pos).2.2.2.2.1 he1 he.le (by simp)
  rw [h1]
  simp
  ring

/-- The closed form above the upper threshold: with `θlo = 1`, `θhi = e`, `ζ = e²`, `lam = 1`
and `τ = 3`, the concentration falls to `θhi` at time `1` and to `θlo` at time `2`, and
`Ψ = 3 β₁ + q (3 - 2 e)`. -/
example (β₁ q : ℝ) (hq : 0 < q) :
    cycleExponent β₁ q 1 (exp 1) (exp 2) 1 3 = 3 * β₁ + q * (3 - 2 * exp 1) := by
  have he1 : 1 < exp 1 := one_lt_exp_iff.mpr one_pos
  have h := (per_cycle_tumor_growth_exponent (β₁ := β₁) (k₁ := 1) one_pos hq one_pos he1
    (exp_pos 2) one_pos (by norm_num : (0 : ℝ) < 3)).2.2.2.2.2 (exp_lt_exp.mpr one_lt_two)
    (by norm_num)
  rw [h]
  simp
  ring

end DomainsTest.Biology.Biophysics.ThresholdBolusDosing
