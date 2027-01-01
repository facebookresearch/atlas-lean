/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Coefficient
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Simultaneous upper bounds for products of shifted zeta powers

For fixed nonnegative weights, RH gives a uniform estimate on `[T, 2T]` for large
`T`, shifts of absolute value at most `T/2` and `2 ≤ l ≤ log T / 10`. The exponent
in the upper bound is twice the real part of a joint Dirichlet polynomial plus a
constant times `log T / l`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex Set Filter

variable {m : ℕ} {β : Fin m → ℝ}

/-- Product of the shifted zeta norms on the critical line with exponents `2 β k`. -/
noncomputable def weight (β α : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∏ k, ‖riemannZeta (1 / 2 + ((t + α k : ℝ) : ℂ) * I)‖ ^ (2 * β k)

private lemma rpow_le_exp_of_log_le {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a ≠ 0 → Real.log a ≤ u) : a ^ b ≤ Real.exp (b * u) := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    rcases hb.eq_or_lt with rfl | hb
    · simp
    · rw [Real.zero_rpow hb.ne']
      positivity
  rw [Real.rpow_def_of_pos h, Real.exp_le_exp, mul_comm]
  exact mul_le_mul_of_nonneg_left (hu h.ne') hb

/-- Under the Riemann hypothesis, for fixed nonnegative real weights a constant `D ≥ 1`
bounds the product by `exp(D log T / l + 2 Re P)` with `P` the shifted polynomial cut off
at `exp l`. This holds for sufficiently large `T`, all shifts of absolute value at most
`T/2`, all `T ≤ t ≤ 2T` and all `2 ≤ l ≤ log T / 10`. -/
theorem exists_weight_bound (rh : RiemannHypothesis) (hβ : ∀ k, 0 ≤ β k) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ α : Fin m → ℝ, (∀ k, |α k| ≤ T / 2) →
      ∀ t ∈ Icc T (2 * T),
      ∀ l : ℝ, 2 ≤ l → l ≤ Real.log T / 10 →
        weight β α t ≤ Real.exp (D * Real.log T / l +
          2 * (poly β α l (Finset.Icc 1 ⌊Real.exp l⌋₊) t).re) := by
  obtain ⟨C, hc, h⟩ := exists_log_majorant rh
  let b := ∑ k, β k
  have hb : 0 ≤ b := Finset.sum_nonneg fun k _ => hβ k
  let D := 1 + 2 * b * C
  have hD : 1 ≤ D := by unfold D; nlinarith
  refine ⟨D, hD, ?_⟩
  filter_upwards [h] with T ht
  intro α hα t ht' l hl hl'
  have hL : 0 ≤ Real.log T := by linarith
  have hv (k) : T / 2 ≤ t + α k ∧ t + α k ≤ 5 * T / 2 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hα k)
    constructor <;> linarith [ht'.1, ht'.2]
  have hw (u : Fin m → ℝ) (hu : ∀ k, riemannZeta (1 / 2 + ((t + α k : ℝ) : ℂ) * I) ≠ 0 →
      Real.log ‖riemannZeta (1 / 2 + ((t + α k : ℝ) : ℂ) * I)‖ ≤ u k) :
      weight β α t ≤ Real.exp (∑ k, 2 * β k * u k) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ =>
      rpow_le_exp_of_log_le (norm_nonneg _) (by have := hβ k; positivity) ?_
    exact fun h => hu k (norm_ne_zero_iff.mp h)
  have hl₀ : 0 < l := by linarith
  refine (hw (fun k => (logPoly l (t + α k)).re + C * Real.log T / l)
    (fun k => ht _ _ (hv k).1 (hv k).2 hl hl')).trans (Real.exp_le_exp.mpr ?_)
  rw [poly_eq_sum, re_sum]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_add,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have h₂ : 2 * b * C ≤ D := by unfold D; linarith
  have hx := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hL) hl₀.le
  unfold b at hx
  simp only [div_eq_mul_inv] at hx ⊢
  linarith

end MathlibExt.NumberTheory.ShiftedZetaMoments
