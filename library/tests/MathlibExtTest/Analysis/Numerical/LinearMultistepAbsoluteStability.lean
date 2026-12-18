/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LinearMultistepAbsoluteStability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Strict-root, singular-step, and real-interval tests for multistep absolute stability. -/

namespace MathlibExt.Analysis.Numerical

open Polynomial LinearMultistepData

private noncomputable def euler (β : Fin 2 → ℝ) : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 1] β (by norm_num [Fin.last]) (Or.inl (by norm_num))

private theorem euler_rho (β : Fin 2 → ℝ) : (euler β).rho = X - 1 := by
  ext j
  rcases j with _ | _ | j <;> norm_num [euler, coeff_rho, coeff_sub, coeff_X, coeff_one]

private theorem explicit_sigma : (euler ![1, 0]).sigma = 1 := by
  ext j
  rcases j with _ | _ | j <;> norm_num [euler, coeff_sigma, coeff_one]

private theorem backward_sigma : (euler ![0, 1]).sigma = X := by
  ext j
  rcases j with _ | _ | j <;> norm_num [euler, coeff_sigma, coeff_X]

-- The test-equation equivalence composes with the update without rewriting coefficients.
section

variable {k : ℕ} {hk : 0 < k} {α β : Fin (k + 1) → ℝ} {hα : α (Fin.last k) ≠ 0}
  {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}

local notation "M" => linearMultistepMethod k hk α β hα h₀

example (h : ℝ) (lam : ℂ) (y : ℕ → ℂ) (n : ℕ)
    (hdeg : ((M).stabilityPolynomial (h * lam)).degree = k) :
    (∑ j, (α j : ℂ) * y (n + j.val)) = h * ∑ j, (β j : ℂ) * (lam * y (n + j.val)) ↔
      y (n + k) = -(∑ j : Fin k, ((M).stabilityPolynomial (h * lam)).coeff j * y (n + j.val)) /
        ((M).stabilityPolynomial (h * lam)).coeff k :=
  (testEquation_iff (hk := hk) (hα := hα) (h₀ := h₀) h lam y n).trans
    ((M).testEquation_update_iff _ y n hdeg)

end

-- At the singular backward Euler parameter the polynomial is a nonzero constant: its root
-- condition alone holds vacuously, but the method cannot determine the newest sample.
example : (∀ z : ℂ, ¬ ((euler ![0, 1]).stabilityPolynomial 1).IsRoot z) ∧
    (1 : ℂ) ∉ (euler ![0, 1]).absoluteStabilityRegion := by
  have hp : (euler ![0, 1]).stabilityPolynomial 1 = -1 := by
    simp [stabilityPolynomial, euler_rho, backward_sigma]
  constructor
  · intro z
    simp [hp, IsRoot]
  · intro hw
    have h := (mem_absoluteStabilityRegion.mp hw).1
    simp [hp] at h

-- An open interval strictly inside the real stability interval qualifies; it need not be maximal.
example : (euler ![1, 0]).IsIntervalOfAbsoluteStability ((-1 : ℝ) : EReal) 0 := by
  refine ⟨by exact_mod_cast (by norm_num : (-1 : ℝ) < 0), ?_⟩
  intro x ha hb
  have hx₁ : (-1 : ℝ) < x := by exact_mod_cast ha
  have hx₂ : x < 0 := by exact_mod_cast hb
  rw [absoluteStabilityRegion_of_explicitEuler (euler_rho _) explicit_sigma]
  simp only [Set.mem_ofPred_eq]
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

-- Backward Euler is stable along the whole negative real half-line.
example : (euler ![0, 1]).IsIntervalOfAbsoluteStability ⊥ 0 := by
  refine ⟨EReal.bot_lt_coe 0, fun x _ hx ↦ ?_⟩
  have hx₀ : x < 0 := by exact_mod_cast hx
  have hx₁ : (1 : ℂ) ≠ (x : ℂ) := by
    exact_mod_cast (show (1 : ℝ) ≠ x by linarith)
  rw [mem_absoluteStabilityRegion]
  constructor
  · apply (degree_stabilityPolynomial_eq_iff (k := 1) (hk := by decide)
      (α := ![-1, 1]) (β := ![0, 1]) (hα := by norm_num [Fin.last])
      (h₀ := Or.inl (by norm_num)) (x : ℂ)).2
    simpa [Fin.last] using sub_ne_zero.mpr hx₁
  · intro z hz
    have he : z - 1 - (x : ℂ) * z = 0 := by
      simpa [IsRoot, stabilityPolynomial, euler_rho, backward_sigma] using hz
    have hprod : (1 - (x : ℂ)) * z = 1 := by linear_combination he
    have hp := congrArg (fun v : ℂ ↦ ‖v‖) hprod
    rw [norm_mul, norm_one] at hp
    have hgt : 1 < ‖1 - (x : ℂ)‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 1 - x)]
      linarith
    by_contra! hn
    linarith [le_mul_of_one_le_right (norm_nonneg (1 - (x : ℂ))) hn]

-- A genuinely complex boundary point has root i; strict stability excludes it.
example : (-1 + Complex.I) ∉ (euler ![1, 0]).absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_of_explicitEuler (euler_rho _) explicit_sigma]
  simp

open Filter Topology in
example {h : ℝ} (hh : 0 < h) (lam : ℂ) :
    (h : ℂ) * lam ∈ (euler ![1, 0]).absoluteStabilityRegion ↔
      ∀ y₀ : ℂ, Tendsto (fun n : ℕ ↦ (1 + (h : ℂ) * lam) ^ n * y₀) atTop (𝓝 0) :=
  explicitEuler_mem_iff_decay (euler_rho _) explicit_sigma hh lam

private theorem twoStep_last : (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by
  norm_num [Fin.last]

private theorem twoStep_first : (![1, 0, 1] : Fin 3 → ℝ) 0 ≠ 0 := by norm_num

private noncomputable def twoStep : LinearMultistepData 2 :=
  linearMultistepMethod 2 (by decide) ![1, 0, 1] ![1, 0, 0] twoStep_last (Or.inl twoStep_first)

-- At w = 1 the recurrence is yₙ₊₂ = 0: the root zero is allowed with multiplicity two.
-- At w = 2 the same method has a root at one, which is excluded.
private theorem twoStep_poly (w : ℂ) : twoStep.stabilityPolynomial w = X ^ 2 + C (1 - w) := by
  ext j
  rw [coeff_stabilityPolynomial, twoStep, coeff_rho, coeff_sigma, coeff_add, coeff_X_pow, coeff_C]
  rcases j with _ | _ | _ | j <;> norm_num

example : (1 : ℂ) ∈ twoStep.absoluteStabilityRegion ∧
    (2 : ℂ) ∉ twoStep.absoluteStabilityRegion := by
  constructor
  · simp [IsAbsolutelyStable, twoStep_poly, IsRoot]
  · intro h
    have hb := (mem_absoluteStabilityRegion.mp h).2 1 (by norm_num [twoStep_poly, IsRoot])
    norm_num at hb

end MathlibExt.Analysis.Numerical
