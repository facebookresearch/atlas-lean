/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.Residues
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rational weights for the prime race

If the boundary weights give quadratic forms with nonnegative real parts, there is a nonnegative
function of finite support that bounds the mass sums over ordered differences for every finite
set of real ordinates and every real `R ≥ 1`. The proof combines rational weights at `R` and at
one.
-/

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Complex Finset Filter Metric
open scoped ComplexConjugate

private def v (R t : ℝ) : ℂ := R / ((R : ℂ) + t * I)
private def b (R t : ℝ) : ℂ := t * I / ((R : ℂ) + t * I)

private lemma dne {R : ℝ} (hR : 0 < R) (t : ℝ) : (R : ℂ) + t * I ≠ 0 := by
  intro h
  exact hR.ne' (by simpa using congrArg re h)

private lemma b_lt {R : ℝ} (hR : 0 < R) (t : ℝ) : ‖b R t‖ < 1 := by
  rw [b, norm_div, div_lt_one (norm_pos_iff.mpr (dne hR t)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp [normSq_apply, hR.ne']

private lemma kernel_series {R : ℝ} (hR : 0 < R) (u w : ℝ) :
    HasSum (fun j : ℕ => (v R u * b R u ^ j) * conj (v R w * b R w ^ j)) (v R (u - w)) := by
  have h : ‖b R u * conj (b R w)‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (b_lt hR u).le).trans_lt (b_lt hR w)
  have hk : v R (u - w) * (1 - b R u * conj (b R w)) = v R u * conj (v R w) := by
    have alg (a x y : ℂ) (h1 : a + x ≠ 0) (h2 : a + y ≠ 0) (h3 : a + (x + y) ≠ 0) :
        a / (a + (x + y)) * (1 - x / (a + x) * (y / (a + y))) =
          a / (a + x) * (a / (a + y)) := by
      field_simp
      ring
    have h2 : conj ((R : ℂ) + w * I) ≠ 0 := by simpa using dne hR (-w)
    have h3 := dne hR (u - w)
    rw [ofReal_sub, sub_mul, sub_eq_add_neg, ← mul_neg] at h3
    simp only [b, v, map_div₀, map_mul, map_add, conj_ofReal, conj_I, ofReal_sub, sub_mul] at h2 ⊢
    rw [sub_eq_add_neg ((u : ℂ) * I), ← mul_neg]
    exact alg _ _ _ (dne hR u) h2 h3
  have hne : 1 - b R u * conj (b R w) ≠ 0 := by
    intro hz
    rw [← sub_eq_zero.mp hz, norm_one] at h
    exact lt_irrefl _ h
  have hs := (hasSum_geometric_of_norm_lt_one h).mul_left (v R u * conj (v R w))
  rw [← hk, mul_inv_cancel_right₀ hne] at hs
  apply hs.congr_fun
  intro j
  rw [hk, map_mul, map_pow, mul_pow]
  ring

private lemma kernel_nonneg (hw : NonnegativeForms weight) {R : ℝ} (hR : 0 < R) (S : Finset ℝ) :
    0 ≤ ∑ u ∈ S, ∑ w ∈ S, (weight (u - w) * v R (u - w)).re := by
  have h := hasSum_sum (s := S) fun u _ => hasSum_sum (s := S) fun w _ =>
    (kernel_series hR u w).mul_left (weight (u - w))
  simp only [← re_sum]
  apply (hasSum_re h).nonneg
  intro j
  simpa only [mul_comm (weight _)] using hw S (fun u => v R u * b R u ^ j)

/-- For real `R` and `t`, the multiplicity at ordinate `t` times `R / (R² + t²)`. -/
@[expose] public def mass (R t : ℝ) : ℝ := (mult t : ℝ) * R / (R ^ 2 + t ^ 2)

private def combine (R t : ℝ) : ℝ :=
  (R - 1 / 2) / R * (weight t * v R t).re + (weight t * v 1 t).re

private lemma combine_nonneg (hw : NonnegativeForms weight) {R : ℝ} (hR : 1 ≤ R) (S : Finset ℝ) :
    0 ≤ ∑ u ∈ S, ∑ w ∈ S, combine R (u - w) := by
  have hp : 0 < R := by linarith
  simp only [combine, sum_add_distrib, ← mul_sum]
  exact add_nonneg (mul_nonneg (div_nonneg (by linarith) hp.le) (kernel_nonneg hw hp S))
    (kernel_nonneg hw one_pos S)

private lemma real_kernel {R t : ℝ} (hR : 0 < R) (ht : t ≠ 0) :
    (R - 1 / 2) / R * (weight t * v R t).re =
      (mult t : ℝ) * ((1 / 2) / ((1 / 2) ^ 2 + t ^ 2) - R / (R ^ 2 + t ^ 2)) := by
  have h : (((R - 1 / 2) / R : ℝ) : ℂ) * (weight t * v R t) =
      (mult t : ℂ) * ((rho t)⁻¹ - ((R : ℂ) + t * I)⁻¹) := by
    rw [weight, ite_eq_right ht, add_zero, v, ofReal_div, ofReal_sub, ofReal_div, ofReal_one,
      ofReal_ofNat]
    have hn := rho_ne t
    generalize he : rho t = w at hn ⊢
    field_simp [dne hR t, hR.ne']
    rw [← he, rho]
    ring
  have hr := congrArg re h
  rw [mul_re, mul_re (mult t : ℂ), sub_re, inv_re, inv_re] at hr
  simpa [rho, normSq_apply, pow_two] using hr

private lemma combine_le {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    combine R t + mass R t ≤ if |t| ≤ 2 then 6 * ((mult t : ℝ) + 1) else 0 := by
  have hp : 0 < R := by linarith
  by_cases ht : t = 0
  · subst t
    have hv (x : ℝ) (hx : 0 < x) : v x 0 = 1 := by simp [v, hx.ne']
    rw [combine, weight_zero, hv R hp, hv 1 one_pos, mass, mult_zero]
    norm_num
    field_simp
    linarith
  have he := real_kernel one_pos ht
  norm_num only [one_pow, div_one] at he
  have h : combine R t + mass R t = (mult t : ℝ) *
      (3 * ((1 / 2) / ((1 / 2) ^ 2 + t ^ 2)) - 2 * (1 / (1 + t ^ 2))) := by
    rw [combine, real_kernel hp ht, mass]
    linear_combination 2 * he
  rw [h]
  split
  · have hm : (1 / 2) / ((1 / 2) ^ 2 + t ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
    have hh : 0 ≤ 1 / (1 + t ^ 2) := by positivity
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (mult t)) hh,
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (mult t))]
  · rename_i ht'
    have hh : 4 < t ^ 2 := by nlinarith [sq_abs t, lt_of_not_ge ht']
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    field_simp
    linarith

/-- For any `T ≥ 0`, there are only finitely many real `t` with `|t| ≤ T` and
`completed (t * I) = 0`. -/
public lemma finite_ordinates (T : ℝ) (hT : 0 ≤ T) :
    {t : ℝ | |t| ≤ T ∧ completed (t * I) = 0}.Finite := by
  have h : AnalyticOnNhd ℂ completed (closedBall 0 T) := fun z _ => completed_entire.analyticAt z
  have hc := h.preimage_zero_mem_codiscreteWithin completed_zero_ne (mem_closedBall_self hT)
    (isConnected_closedBall hT)
  refine (((isCompact_closedBall 0 T).finite_sdiff_of_mem_codiscreteWithin hc).image im).subset ?_
  rintro t ⟨ht, hz⟩
  exact ⟨t * I, ⟨by simpa [mem_closedBall, dist_zero_right] using ht, fun h => h hz⟩, by simp⟩

/-- If `NonnegativeForms weight` holds, there is a nonnegative real function `A` of finite
support such that for every real `R ≥ 1` and finite set `S` of reals, the sum of
`mass R (u - w)` over all ordered pairs from `S` is at most the corresponding sum of
`A (u - w)`. -/
public theorem mass_average (hw : NonnegativeForms weight) :
    ∃ A : ℝ → ℝ, (∀ t, 0 ≤ A t) ∧ (Function.support A).Finite ∧
      ∀ R : ℝ, 1 ≤ R → ∀ S : Finset ℝ,
        ∑ u ∈ S, ∑ w ∈ S, mass R (u - w) ≤ ∑ u ∈ S, ∑ w ∈ S, A (u - w) := by
  classical
  let E := insert 0 {t : ℝ | |t| ≤ 2 ∧ completed (t * I) = 0}
  let A (t : ℝ) : ℝ := if t ∈ E then 6 * ((mult t : ℝ) + 1) else 0
  refine ⟨A, fun t => by unfold A; split <;> positivity,
    ((finite_ordinates 2 (by norm_num)).insert 0).subset (fun t ht => by
      by_contra hn; exact ht (ite_eq_right hn)), ?_⟩
  intro R hR S
  have h (t : ℝ) : combine R t + mass R t ≤ A t := by
    by_cases h : t ∈ E
    · simp only [A, h, ↓reduceIte]
      exact (combine_le hR t).trans (by split <;> first | rfl | positivity)
    have ht : t ≠ 0 := fun he => h (he.symm ▸ Set.mem_insert _ _)
    by_cases h2 : |t| ≤ 2
    · have hz : completed (t * I) ≠ 0 := fun hz => h (Set.mem_insert_of_mem _ ⟨h2, hz⟩)
      have hm : mult t = 0 := by
        by_contra hn
        exact hz (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)
      simp [combine, weight, mass, hm, ht, A, h]
    · simpa [h2, A, h] using combine_le hR t
  have hsum := sum_le_sum (s := S) fun u _ => sum_le_sum (s := S) fun w _ => h (u - w)
  simp only [sum_add_distrib] at hsum
  exact (le_add_of_nonneg_left (combine_nonneg hw hR S)).trans hsum

end MathlibExt.NumberTheory.ChebyshevRace
