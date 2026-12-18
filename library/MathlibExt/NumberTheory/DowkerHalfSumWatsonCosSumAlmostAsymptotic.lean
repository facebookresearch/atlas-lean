/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.WatsonAlternatingBounds
public import MathlibExt.NumberTheory.WatsonCoshIntegral
public import MathlibExt.NumberTheory.WatsonCotangentDerivatives
public import MathlibExt.NumberTheory.DowkerHalfSumWatsonCosSumSixthLimits

import Mathlib.NumberTheory.ZetaValues

/-!
# Almost-asymptotic expansion of Watson's cosine sum

`MetaMathlibExt.watson_cos_sum_almost_asymptotic` follows from signed midpoint and
trapezoidal errors for the tangent.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

section Helpers

open Real
open Finset hiding Icc Ico Ioo
noncomputable section

private def mid (h : ℝ) (m : ℕ) :=
  ∑ i ∈ range m, tan ((i : ℝ) * h + h / 2)

private def trap (h : ℝ) (m : ℕ) :=
  ∑ i ∈ range m, (tan ((i : ℝ) * h) + tan (((i : ℝ) + 1) * h)) / 2

private lemma double_cot (x : ℝ) : 2 * cot (2 * x) = cot x - tan x := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, tan_eq_sin_div_cos, sin_two_mul, cos_two_mul']
  by_cases hs : sin x = 0
  · simp [hs]
  by_cases hc : cos x = 0
  · simp [hc]
  field_simp

private lemma reflect_cot (x : ℝ) : cot (π / 2 - x) = tan x := by
  rw [cot_eq_cos_div_sin, cos_pi_div_two_sub, sin_pi_div_two_sub, tan_eq_sin_div_cos]

private lemma pairs (f : ℝ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i =
      (∑ i ∈ range n, f (2 * i)) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    push_cast
    ring

-- Splitting the finer cotangent grid into even and odd points gives the constant
-- of summation for the frequency recurrence.
private lemma constant_eq (n : ℕ) (h : ℝ) (hh : (n : ℝ) * h = π / 2) :
    (∑ i ∈ range n, cot (i * h)) = mid h n - 2 * trap (h / 2) n := by
  have hp := pairs (fun x => cot (x * (h / 2))) n
  have he (i : ℕ) : 2 * (i : ℝ) * (h / 2) = i * h := by ring
  have ho : (∑ i ∈ range n, cot ((2 * (i : ℝ) + 1) * (h / 2))) = mid h n := by
    rw [← sum_range_reflect, mid]
    refine sum_congr rfl fun i hi => ?_
    rw [show n - 1 - i = n - (i + 1) by omega, Nat.cast_sub (mem_range.mp hi)]
    push_cast
    rw [show (2 * ((n : ℝ) - (i + 1)) + 1) * (h / 2) = π / 2 - (i * h + h / 2) by
      linarith only [hh], reflect_cot]
  simp only [he, ho] at hp
  rw [two_mul n, sum_range_add] at hp
  have hs : (∑ i ∈ range n, cot (((n + i : ℕ) : ℝ) * (h / 2))) =
      ∑ i ∈ range n, tan (((i : ℝ) + 1) * (h / 2)) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [show n - 1 - i = n - (i + 1) by omega, Nat.cast_add, Nat.cast_sub (mem_range.mp hi)]
    push_cast
    rw [show ((n : ℝ) + (n - (i + 1))) * (h / 2) = π / 2 - (i + 1) * (h / 2) by
      linarith only [hh], reflect_cot]
  rw [hs] at hp
  have hd : 2 * (∑ i ∈ range n, cot (i * h)) =
      ∑ i ∈ range n, (cot (i * (h / 2)) - tan (i * (h / 2))) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    convert double_cot (i * (h / 2)) using 2
    ring_nf
  rw [sum_sub_distrib] at hd
  rw [trap, ← sum_div, sum_add_distrib]
  linarith

private lemma base_eq (n : ℕ) (hn : 0 < n) (h : ℝ) (hh : (n : ℝ) * h = π / 2) :
    watsonCosSum n 0 = ∑ i ∈ range n, cot (i * h) := by
  have ha (i : ℕ) : π * i / n = 2 * (i * h) := by
    apply (div_eq_iff (by exact_mod_cast hn.ne')).2
    linear_combination -2 * (i : ℝ) * hh
  have hd (x : ℝ) : 1 / sin (2 * x) = cot x - cot (2 * x) := by
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_two_mul, cos_two_mul]
    by_cases hs : sin x = 0
    · simp [hs]
    by_cases hc : cos x = 0
    · simp [hc]
    field_simp
    ring
  have hz : (∑ i ∈ Finset.Ico 1 n, cot (2 * (i * h))) = 0 := by
    have hr := sum_Ico_reflect (fun i => cot (2 * (i * h))) 1 (n := n) (m := n) (by omega)
    have he : (∑ i ∈ Finset.Ico 1 n, cot (2 * ((n - i : ℕ) * h))) =
        -∑ i ∈ Finset.Ico 1 n, cot (2 * (i * h)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.cast_sub (mem_Ico.mp hi).2.le,
        show 2 * (((n : ℝ) - i) * h) = π - 2 * (i * h) by linarith only [hh]]
      simp [cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div]
    have hr' : (∑ i ∈ Finset.Ico 1 n, cot (2 * ((n - i : ℕ) * h))) =
        ∑ i ∈ Finset.Ico 1 n, cot (2 * (i * h)) := by simpa using hr
    linarith
  rw [watsonCosSum, show Finset.Icc 1 (n - 1) = Finset.Ico 1 n by ext; simp; omega,
    sum_range_eq_add_Ico _ hn]
  simp [ha, hd, sum_sub_distrib, hz, show cot 0 = 0 by simp [cot_eq_cos_div_sin]]

-- Adjacent frequencies cancel the cosecant. The remaining sine sum telescopes.
private lemma step_eq (n k : ℕ) (hk : k < n) (h : ℝ) (hp : 0 < h)
    (hh : (n : ℝ) * h = π / 2) :
    watsonCosSum n (k + 1) - watsonCosSum n k = -2 * cot ((2 * k + 1) * h) := by
  let x := (2 * (k : ℝ) + 1) * h
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hx : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi (by unfold x; positivity)
    (by unfold x; nlinarith)).ne'
  let f (i : ℕ) := cos (2 * i * x - x) / sin x
  have he : watsonCosSum n (k + 1) - watsonCosSum n k =
      ∑ i ∈ Finset.Ico 1 n, (f (i + 1) - f i) := by
    unfold watsonCosSum
    rw [show Finset.Icc 1 (n - 1) = Finset.Ico 1 n by ext; simp; omega, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi₁
    have hs := (sin_pos_of_pos_of_lt_pi (show 0 < π * i / n by positivity)
      ((div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left (by exact_mod_cast hi₂) pi_pos))).ne'
    dsimp [f]
    push_cast
    rw [← sub_mul, ← sub_div, cos_sub_cos, cos_sub_cos]
    have ha : (2 * π * ((k : ℝ) + 1) * i / n + 2 * π * k * i / n) / 2 = 2 * i * x := by
      dsimp [x]
      field_simp
      linear_combination -2 * (2 * (k : ℝ) + 1) * hh
    rw [ha, show (2 * π * ((k : ℝ) + 1) * i / n - 2 * π * k * i / n) / 2 = π * i / n by ring,
      show (2 * ((i : ℝ) + 1) * x - x + (2 * i * x - x)) / 2 = 2 * i * x by ring,
      show (2 * ((i : ℝ) + 1) * x - x - (2 * i * x - x)) / 2 = x by ring]
    rw [mul_assoc, mul_one_div, div_self hs]
    field_simp
  rw [he, sum_Ico_sub f (by omega : 1 ≤ n)]
  have ha : 2 * n * x - x = ((2 * k + 1 : ℕ) : ℝ) * π - x := by
    push_cast
    dsimp [x]
    linear_combination 2 * (2 * (k : ℝ) + 1) * hh
  dsimp [f]
  rw [ha, cos_nat_mul_pi_sub, pow_succ, pow_mul, neg_one_sq, one_pow, Nat.cast_one,
    show 2 * 1 * x - x = x by ring, cot_eq_cos_div_sin]
  change _ = -2 * (cos x / sin x)
  ring

private lemma quadrature (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (h : ℝ) (hp : 0 < h)
    (hh : (n : ℝ) * h = π / 2) :
    watsonCosSum n k = mid h k + mid h (n - k) - 2 * trap (h / 2) n := by
  induction k with
  | zero => simp [base_eq n hn h hh, constant_eq n h hh, mid]
  | succ k ih =>
    have hs := step_eq n k hk h hp hh
    rw [show (2 * (k : ℝ) + 1) * h = 2 * (k * h + h / 2) by ring, neg_mul, double_cot] at hs
    have hi := ih (by omega)
    rw [show n - k = n - (k + 1) + 1 by omega, mid, mid, sum_range_succ,
      Nat.cast_sub hk] at hi
    push_cast at hi
    rw [show ((n : ℝ) - (k + 1)) * h + h / 2 = π / 2 - (k * h + h / 2) by linarith only [hh],
      tan_eq_sin_div_cos (π / 2 - _), sin_pi_div_two_sub, cos_pi_div_two_sub,
      ← cot_eq_cos_div_sin] at hi
    rw [mid, mid, sum_range_succ]
    linarith

-- Differentiate powers together so that every coefficient stays nonnegative.
private def jet : ℕ → ℕ → ℝ → ℝ
  | 0, p, x => tan x ^ p
  | k + 1, p, x => p * (jet k (p - 1) x + jet k (p + 1) x)

private lemma jet_deriv (k p : ℕ) {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (jet k p) (jet (k + 1) p x) x := by
  induction k generalizing p with
  | zero =>
    have ht : HasDerivAt tan (1 + tan x ^ 2) x := by
      simpa [← inv_one_add_tan_sq hx, one_div] using hasDerivAt_tan hx
    apply (ht.pow p).congr_deriv
    cases p with
    | zero => simp [jet]
    | succ p =>
      simp only [jet, Nat.add_sub_cancel, pow_succ]
      ring
  | succ k ih =>
    exact ((ih (p - 1)).add (ih (p + 1))).const_mul (p : ℝ)

private lemma jet_pos (k p : ℕ) {x : ℝ} (hx : 0 < x) (hu : x < π / 2) :
    0 ≤ jet k p x ∧ (0 < p → 0 < jet k p x) := by
  induction k generalizing p with
  | zero =>
    have ht := tan_pos_of_pos_of_lt_pi_div_two hx hu
    simp only [jet]
    constructor
    · positivity
    · intro
      positivity
  | succ k ih =>
    rw [jet]
    have hl := (ih (p - 1)).1
    have hr := (ih (p + 1)).2 (by omega)
    exact ⟨mul_nonneg (by positivity) (add_nonneg hl hr.le),
      fun hp => mul_pos (by positivity) (add_pos_of_nonneg_of_pos hl hr)⟩

private def D (k : ℕ) := jet k 1

private lemma D_deriv (k : ℕ) {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (D k) (D (k + 1) x) x := jet_deriv k 1 hx

private lemma increasing {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Ioo a b, 0 < g x) : f a < f b := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx))
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp (he ▸ hg c hc))

private lemma cos_ne {x : ℝ} (hx : 0 ≤ x) (hu : x < π / 2) : cos x ≠ 0 :=
  (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hu⟩).ne'

private lemma D_lt (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : y < π / 2) (h : x < y) :
    D k x < D k y :=
  increasing h (g := D (k + 1))
    (fun _ ht => D_deriv k (cos_ne (hx.trans ht.1) (ht.2.trans_lt hy)))
    (fun _ ht => (jet_pos _ 1 (hx.trans_lt ht.1) (ht.2.trans hy)).2 one_pos)

-- Normalizing by the factorial makes differentiation lower the index by one.
private def B (k : ℕ) (x : ℝ) := bernoulliFun k x / k.factorial

private lemma B_deriv (k : ℕ) (x : ℝ) : HasDerivAt (B (k + 1)) (B k x) x := by
  apply ((hasDerivAt_bernoulliFun (k + 1) x).div_const _).congr_deriv
  rw [B, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  field_simp

private lemma B_zero (k : ℕ) (hk : 0 < k) : B (2 * k + 1) 0 = 0 := by
  have he := bernoulliFun_eval_one_sub (k := 2 * k + 1) (x := 0)
  rw [sub_zero, bernoulliFun_endpoints_eq_of_ne_one (by omega), pow_succ, pow_mul,
    neg_one_sq, one_pow] at he
  rw [B, show bernoulliFun (2 * k + 1) 0 = 0 by linarith, zero_div]

private lemma B_half (k : ℕ) : B (2 * k + 1) (1 / 2) = 0 := by
  simp [B, one_div, bernoulliFun_eval_half_eq_zero]

private lemma bowl {f g j : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (j x) x) (hj : ∀ x ∈ Ioo 0 (1 / 2), 0 < j x)
    (ha : f 0 = 0) (hb : f (1 / 2) = 0) (x : ℝ) (hx : x ∈ Ioo 0 (1 / 2)) :
    f x < 0 := by
  obtain ⟨a, hax, he⟩ := exists_hasDerivAt_eq_slope f g hx.1
    (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
  obtain ⟨b, hbx, he'⟩ := exists_hasDerivAt_eq_slope f g hx.2
    (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
  have h := increasing (hax.2.trans hbx.1) (g := j) (fun y _ => hg y)
    (fun y hy => hj y ⟨hax.1.trans hy.1, hy.2.trans hbx.2⟩)
  rw [he, he', ha, hb, sub_zero, sub_zero, zero_sub] at h
  by_contra! hn
  exact (not_lt_of_ge (le_trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn)
    (sub_nonneg.mpr hx.2.le)) (div_nonneg hn hx.1.le))) h

private lemma B_sign (k : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 (1 / 2)) :
    (-1 : ℝ) ^ k * B (2 * k + 1) x < 0 := by
  induction k generalizing x with
  | zero => simpa [B, bernoulliFun_one] using sub_neg.mpr hx.2
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    apply bowl (f := fun t => (-1 : ℝ) ^ (k + 1) * B (2 * k + 1 + 1 + 1) t)
      (fun t => (B_deriv _ t).const_mul _) (fun t => (B_deriv _ t).const_mul _)
      _ _ _ x hx
    · intro t ht
      rw [pow_succ]
      linarith [ih t ht]
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, B_zero _ (by omega), mul_zero]
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, B_half, mul_zero]

private def L (x : ℝ) := -log (cos x)

private lemma L_deriv {x : ℝ} (hx : cos x ≠ 0) : HasDerivAt L (tan x) x := by
  apply ((hasDerivAt_cos x).log hx).neg.congr_deriv
  simp [tan_eq_sin_div_cos, neg_div]

-- Pair points at equal distances from the ends of one cell. The odd derivatives
-- of this symmetric sum are negative on the left half of the cell.
private def J (a h : ℝ) (k : ℕ) (t : ℝ) :=
  h ^ k * (D k (a + h * t) + (-1) ^ k * D k (a + h - h * t))

private lemma J_deriv (k : ℕ) {a h t : ℝ} (hl : cos (a + h * t) ≠ 0)
    (hr : cos (a + h - h * t) ≠ 0) :
    HasDerivAt (J a h k) (J a h (k + 1) t) t := by
  have ht := (hasDerivAt_id' t).const_mul h
  apply (((((D_deriv k hl).comp t (ht.const_add a)).add
    (((D_deriv k hr).comp t (ht.const_sub (a + h))).const_mul ((-1 : ℝ) ^ k)))).const_mul
      (h ^ k)).congr_deriv
  simp only [J, pow_succ]
  ring

-- The Bernoulli corrections telescope under differentiation. The shift u is zero
-- for the trapezoidal rule and one half for the midpoint rule.
private def P (a h u : ℝ) : ℕ → ℝ → ℝ
  | 0, t => (L (a + h * t) - L (a + h - h * t)) / h - B 1 (t + u) * J a h 0 t
  | k + 1, t => P a h u k t + B (2 * k + 2) (t + u) * J a h (2 * k + 1) t -
      B (2 * k + 3) (t + u) * J a h (2 * k + 2) t

private lemma P_deriv (k : ℕ) (u : ℝ) {a h t : ℝ} (hp : 0 < h)
    (hl : cos (a + h * t) ≠ 0) (hr : cos (a + h - h * t) ≠ 0) :
    HasDerivAt (P a h u k) (-(B (2 * k + 1) (t + u) * J a h (2 * k + 1) t)) t := by
  have hd (i : ℕ) := ((B_deriv i (t + u)).comp t ((hasDerivAt_id' t).add_const u)).mul
    (J_deriv i hl hr)
  induction k with
  | zero =>
    have ht := (hasDerivAt_id' t).const_mul h
    apply (((((L_deriv hl).comp t (ht.const_add a)).sub
      ((L_deriv hr).comp t (ht.const_sub (a + h)))).div_const h).sub (hd 0)).congr_deriv
    have hb : B 0 (t + u) = 1 := by simp [B]
    have hj : J a h 0 t = tan (a + h * t) + tan (a + h - h * t) := by simp [J, D, jet]
    simp only [Function.comp_apply, hb, hj, Nat.mul_zero]
    field_simp
    ring
  | succ k ih =>
    apply ((ih.add (hd (2 * k + 1))).sub (hd (2 * k + 2))).congr_deriv
    simp only [Function.comp_apply, Nat.mul_succ]
    ring

-- Corrected primitive at a mesh point, in units of the mesh width.
private def E (h u : ℝ) (k : ℕ) (x : ℝ) :=
  L x / h + ∑ i ∈ range k, B (2 * i + 2) u * h ^ (2 * i + 1) * D (2 * i + 1) x

private lemma P_zero (a h u : ℝ) (hu : u = 0 ∨ u = 1 / 2) (k : ℕ) :
    P a h u k 0 = E h u k a - E h u k (a + h) - (u - 1 / 2) * (tan a + tan (a + h)) := by
  induction k with
  | zero => simp [P, E, B, J, D, jet, sub_div]
  | succ k ih =>
    have hb : B (2 * k + 3) u = 0 := by
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
      rcases hu with rfl | rfl
      · exact B_zero _ (by omega)
      · exact B_half _
    rw [P, ih, zero_add, hb, zero_mul]
    simp only [E, sum_range_succ, J, mul_zero, add_zero, sub_zero, pow_succ (-1 : ℝ),
      pow_mul (-1 : ℝ)]
    ring

private lemma P_half (a h u : ℝ) (hu : u = 0 ∨ u = 1 / 2) (k : ℕ) :
    P a h u k (1 / 2) = -2 * u * tan (a + h / 2) := by
  have ha : a + h * (1 / 2) = a + h / 2 := by ring
  have hb : a + h - h * (1 / 2) = a + h / 2 := by ring
  induction k with
  | zero =>
    simp [-one_div, P, B, J, D, jet, ha, hb]
    ring
  | succ k ih =>
    have hz : B (2 * k + 3) (1 / 2 + u) = 0 := by
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
      rcases hu with rfl | rfl
      · rw [add_zero, B_half]
      · rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, B,
          bernoulliFun_endpoints_eq_of_ne_one (by omega)]
        exact B_zero _ (by omega)
    rw [P, ih, hz, zero_mul, sub_zero]
    simp [-one_div, J, ha, hb, pow_succ (-1 : ℝ), pow_mul (-1 : ℝ)]

private lemma cell (k : ℕ) {a h u s : ℝ} (ha : 0 ≤ a) (hp : 0 < h) (hb : a + h < π / 2)
    (hu : u = 0 ∨ u = 1 / 2)
    (hs : ∀ t ∈ Ioo 0 (1 / 2), 0 < s * B (2 * k + 1) (t + u)) :
    0 < s * (E h u k (a + h) - E h u k a +
      (u - 1 / 2) * (tan a + tan (a + h)) - 2 * u * tan (a + h / 2)) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 (1 / 2)) :=
    (P_deriv k u hp (a := a) (t := t) (cos_ne (by nlinarith [ht.1]) (by nlinarith [ht.2]))
      (cos_ne (by nlinarith [ht.2]) (by nlinarith [ht.1]))).const_mul s
  have he := increasing (show (0 : ℝ) < 1 / 2 by norm_num) hd (by
    intro t ht
    have hj : J a h (2 * k + 1) t < 0 := by
      rw [J, pow_succ (-1 : ℝ), pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul,
        ← sub_eq_add_neg]
      apply mul_neg_of_pos_of_neg (by positivity)
      exact sub_neg.mpr (D_lt _ (by nlinarith [ht.1]) (by nlinarith [ht.1]) (by nlinarith [ht.2]))
    rw [mul_neg, ← mul_assoc, neg_pos]
    exact mul_neg_of_pos_of_neg (hs t ht) hj)
  rw [P_zero a h u hu, P_half a h u hu] at he
  linarith

private lemma rules (k m : ℕ) (hm : 0 < m) (h : ℝ) (hp : 0 < h) (hb : m * h < π / 2) :
    0 < (-1 : ℝ) ^ k * (E h (1 / 2) k (m * h) - E h (1 / 2) k 0 - mid h m) ∧
    0 < (-1 : ℝ) ^ k * (trap h m - (E h 0 k (m * h) - E h 0 k 0)) := by
  have bound (i : ℕ) (hi : i ∈ range m) : (i : ℝ) * h + h < π / 2 := by
    have : (i : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.mp hi
    nlinarith
  have tel (u : ℝ) : (∑ i ∈ range m, (E h u k (i * h + h) - E h u k (i * h))) =
      E h u k (m * h) - E h u k 0 := by
    simpa [add_mul] using sum_range_sub (fun i : ℕ => E h u k (i * h)) m
  constructor
  · rw [← tel, mid, ← sum_sub_distrib, mul_sum]
    apply sum_pos _ ⟨0, mem_range.mpr hm⟩
    intro i hi
    have hs (t : ℝ) (ht : t ∈ Ioo 0 (1 / 2)) :
        0 < (-1 : ℝ) ^ k * B (2 * k + 1) (t + 1 / 2) := by
      have h₁ := B_sign k (1 / 2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [B, show t + 1 / 2 = 1 - (1 / 2 - t) by ring, bernoulliFun_eval_one_sub,
        pow_succ (-1 : ℝ), pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_div,
        mul_neg, neg_pos]
      exact h₁
    convert cell k (by positivity) hp (bound i hi) (.inr rfl) hs using 1
    ring
  · rw [← tel, trap, ← sum_sub_distrib, mul_sum]
    apply sum_pos _ ⟨0, mem_range.mpr hm⟩
    intro i hi
    have hs (t : ℝ) (ht : t ∈ Ioo 0 (1 / 2)) :
        0 < -((-1 : ℝ) ^ k) * B (2 * k + 1) (t + 0) := by
      rw [add_zero, neg_mul, neg_pos]
      exact B_sign k t ht
    rw [add_mul, one_mul]
    convert cell k (by positivity) hp (bound i hi) (.inl rfl) hs using 1
    ring

-- Differentiate the reflection and duplication identities on the pole-free interval.
private lemma cot_reflected (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    iteratedDeriv k cot x = (-1 : ℝ) ^ k * D k (π / 2 - x) := by
  induction k generalizing x with
  | zero =>
    simpa [D, jet] using reflect_cot (π / 2 - x)
  | succ k ih =>
    have he : iteratedDeriv k cot =ᶠ[𝓝 x] fun y => (-1 : ℝ) ^ k * D k (π / 2 - y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact ih hy
    have hc := (cos_pos_of_mem_Ioo (x := π / 2 - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩).ne'
    have hd := ((D_deriv k hc).comp x ((hasDerivAt_id' x).const_sub (π / 2))).const_mul
      ((-1 : ℝ) ^ k)
    rw [iteratedDeriv_succ, he.deriv_eq, pow_succ]
    refine hd.deriv.trans ?_
    ring

private lemma cot_split (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    iteratedDeriv k cot x =
      ((-1 : ℝ) ^ k * D k (π / 2 - x / 2) - D k (x / 2)) / (2 * 2 ^ k) := by
  induction k generalizing x with
  | zero =>
    have he := double_cot (x / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at he
    have hr := reflect_cot (π / 2 - x / 2)
    rw [sub_sub_cancel] at hr
    simp [D, jet, ← hr]
    linarith
  | succ k ih =>
    have he : iteratedDeriv k cot =ᶠ[𝓝 x] fun y =>
        ((-1 : ℝ) ^ k * D k (π / 2 - y / 2) - D k (y / 2)) / (2 * 2 ^ k) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact ih hy
    have hl := cos_ne (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
    have hr := cos_ne (x := π / 2 - x / 2) (by linarith [hx.2]) (by linarith [hx.1])
    have ht := (hasDerivAt_id' x).div_const 2
    have hd := ((((D_deriv k hr).comp x (ht.const_sub (π / 2))).const_mul ((-1 : ℝ) ^ k)).sub
      ((D_deriv k hl).comp x ht)).div_const (2 * 2 ^ k)
    rw [iteratedDeriv_succ, he.deriv_eq, pow_succ, pow_succ]
    refine hd.deriv.trans ?_
    ring

private lemma quarter (i : ℕ) : D (2 * i + 1) (π / 4) = 2 ^ (2 * i + 1) * D (2 * i + 1) 0 := by
  have hx : π / 2 ∈ Ioo 0 π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have he := cot_split (2 * i + 1) hx
  rw [cot_reflected _ hx, sub_self, show π / 2 / 2 = π / 4 by ring,
    show π / 2 - π / 4 = π / 4 by ring, pow_succ (-1 : ℝ), pow_mul, neg_one_sq, one_pow,
    eq_div_iff (by positivity)] at he
  linarith

private def approx (k : ℕ) (x h : ℝ) :=
  (E h (1 / 2) k (x / 2) - E h (1 / 2) k 0) +
    (E h (1 / 2) k (π / 2 - x / 2) - E h (1 / 2) k 0) -
    2 * (E (h / 2) 0 k (π / 4) - E (h / 2) 0 k 0)

private lemma approx_zero {x : ℝ} (hx : x ∈ Ioo 0 π) (h : ℝ) :
    approx 0 x h = -log (2 * sin x) / h := by
  have hc := cos_ne (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
  have hs := (sin_pos_of_pos_of_lt_pi (x := x / 2) (by linarith [hx.1])
    (by linarith [hx.1, hx.2])).ne'
  have hl : log (2 * sin x) = 2 * log 2 + log (sin (x / 2)) + log (cos (x / 2)) := by
    have he : sin x = 2 * sin (x / 2) * cos (x / 2) := by
      simpa only [show 2 * (x / 2) = x by ring] using sin_two_mul (x / 2)
    rw [he, log_mul (by norm_num) (by positivity), log_mul (by positivity) hc,
      log_mul (by norm_num) hs]
    ring
  have hq : 2 * log (cos (π / 4)) = -log 2 := by
    have he := cos_two_mul (π / 4)
    rw [show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two] at he
    rw [show 2 * log (cos (π / 4)) = log (cos (π / 4) ^ 2) by rw [log_pow]; norm_num,
      show cos (π / 4) ^ 2 = 2⁻¹ by linarith, log_inv]
  simp only [approx, E, Finset.range_zero, sum_empty, add_zero, L, cos_zero, log_one,
    cos_pi_div_two_sub, hl]
  linear_combination 2 / h * hq

-- The terms involving derivatives at zero cancel by the quarter-angle identity.
private lemma approx_step (i : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 π) (h : ℝ) :
    approx (i + 1) x h = approx i x h -
      2 * B (2 * i + 2) (1 / 2) * (2 * h) ^ (2 * i + 1) * iteratedDeriv (2 * i + 1) cot x := by
  have hb : B (2 * i + 2) (1 / 2) =
      (1 / 2 ^ (2 * i + 1) - 1) * B (2 * i + 2) 0 := by
    rw [B, B, one_div (2 : ℝ), bernoulliFun_eval_half, bernoulliFun_eval_zero,
      pow_succ (2 : ℝ) (2 * i + 1)]
    field_simp
  simp only [approx, E, sum_range_succ]
  rw [quarter, cot_split _ hx, hb, pow_succ (-1 : ℝ), pow_mul (-1 : ℝ), neg_one_sq,
    one_pow, mul_pow, div_pow]
  have hq : 0 < (2 : ℝ) ^ (2 * i + 1) := by positivity
  generalize (2 : ℝ) ^ (2 * i + 1) = q at hq ⊢
  field_simp
  ring

private def mainSum (n ν k : ℕ) :=
  -(2 * (n : ℝ) / π) * log (2 * sin (π * ν / n)) +
    2 * ∑ r ∈ Finset.Icc 1 k, watsonExpansionTerm r n ν

private lemma mainSum_succ (n ν k : ℕ) :
    mainSum n ν (k + 1) = mainSum n ν k + 2 * watsonExpansionTerm (k + 1) n ν := by
  rw [mainSum, mainSum, sum_Icc_succ_top (by omega)]
  ring

private lemma approx_eq (n ν k : ℕ) (hx : π * ν / n ∈ Ioo 0 π) :
    approx k (π * ν / n) (π / (2 * n)) = mainSum n ν k := by
  induction k with
  | zero =>
    rw [approx_zero hx, div_div_eq_mul_div]
    simp [mainSum]
    ring
  | succ k ih =>
    rw [approx_step k hx, ih, mainSum_succ, watsonExpansionTerm, watsonOddCotangentDeriv,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.mul_succ, B,
      one_div (2 : ℝ), bernoulliFun_eval_half, pow_succ (2 : ℝ) (2 * k + 1),
      show 2 * (π / (2 * n)) = π / n by ring, div_pow π]
    ring

-- The two midpoint errors and the subtracted trapezoidal error have the same sign.
private lemma signed_bound (n ν k : ℕ) (hn : 2 ≤ n) (hl : 1 ≤ ν) (hr : ν ≤ n - 1) :
    0 < (-1 : ℝ) ^ k * (mainSum n ν k - watsonCosSum n ν) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl' : (0 : ℝ) < ν := by exact_mod_cast hl
  have hr' : (ν : ℝ) < n := by exact_mod_cast (show ν < n by omega)
  let h := π / (2 * n)
  have hp : 0 < h := by unfold h; positivity
  have hh : (n : ℝ) * h = π / 2 := by unfold h; field_simp
  have hx : π * ν / n ∈ Ioo 0 π :=
    ⟨by positivity, (div_lt_iff₀ hn').mpr (mul_lt_mul_of_pos_left hr' pi_pos)⟩
  have ha := (rules k ν hl h hp (by nlinarith)).1
  have hb := (rules k (n - ν) (by omega) h hp (by
    rw [Nat.cast_sub (by omega)]
    nlinarith)).1
  have hc := (rules k n (by omega) (h / 2) (by positivity) (by linarith [pi_pos])).2
  rw [show (ν : ℝ) * h = π * ν / n / 2 by unfold h; ring] at ha
  rw [Nat.cast_sub (by omega), sub_mul, hh,
    show (ν : ℝ) * h = π * ν / n / 2 by unfold h; ring] at hb
  rw [show (n : ℝ) * (h / 2) = π / 4 by linarith] at hc
  rw [← approx_eq n ν k hx, quadrature n ν (by omega) (by omega) h hp hh]
  change 0 < (-1 : ℝ) ^ k * (approx k (π * ν / n) h - _)
  unfold approx
  linarith only [ha, hb, hc]

private lemma interpolate {a b c s : ℝ} (ha : 0 < s * (a - c))
    (hb : 0 < -s * (a + 2 * b - c)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ c = a + 2 * r * b := by
  have hd : 0 < -(2 * s * b) := by linarith
  refine ⟨s * (a - c) / -(2 * s * b), div_pos ha hd, (div_lt_one hd).mpr (by linarith), ?_⟩
  have hs : s ≠ 0 := left_ne_zero_of_mul ha.ne'
  have hbn : b ≠ 0 := by rintro rfl; simp at hd
  field_simp
  ring

end

end Helpers

/--
**Almost-asymptotic expansion of Watson's cosine sum.** Let $n \ge 2$, $N \ge 2$ and $\nu$ be
natural numbers with $1 \le \nu \le n - 1$, and let
$$
C_n(\nu) = \sum_{l=1}^{n-1} \frac{\cos(2 \pi \nu l / n)}{\sin(\pi l / n)}.
$$
For $r \ge 1$ write
$$
T_r(n, \nu) = \frac{(1 - 2^{1-2r}) \, \pi^{2r-1} B_{2r} \, \cot^{(2r-1)}(\pi \nu / n)}
{(2r)! \, n^{2r-1}},
$$
where $B_{2r}$ is the $2r$-th Bernoulli number and $\cot^{(2r-1)}$ is the $(2r-1)$-st derivative
of the cotangent. Then there is a real number $\lambda$ with $0 < \lambda < 1$ such that
$$
C_n(\nu) = -\frac{2n}{\pi} \log\left(2 \sin\frac{\pi \nu}{n}\right) +
2 \sum_{r=1}^{N-1} T_r(n, \nu) + 2 \lambda \, T_N(n, \nu).
$$

Source: Iaroslav V. Blagouchine, *On a Generalization of Watson’s Trigonometric Sum (On Dowker’s Sum
of Order One Half)*, INTEGERS 25 (2025), Article A30, Theorem 3 (printed as Theorem 4).
-/
public theorem watson_cos_sum_almost_asymptotic
    (n ν N : ℕ) (hn : 2 ≤ n) (hN : 2 ≤ N) (hνpos : 1 ≤ ν)
    (hνmax : ν ≤ n - 1) :
    ∃ remainder : ℝ, 0 < remainder ∧ remainder < 1 ∧
      watsonCosSum n ν =
        -(2 * (n : ℝ) / Real.pi) *
            Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
          2 * (∑ r ∈ Finset.Icc 1 (N - 1), watsonExpansionTerm r n ν) +
          2 * remainder * watsonExpansionTerm N n ν
    := by
  have ha := signed_bound n ν (N - 1) hn hνpos hνmax
  have hb := signed_bound n ν (N - 1 + 1) hn hνpos hνmax
  rw [pow_succ, mul_neg_one, mainSum_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)] at hb
  exact interpolate ha hb

end

end MetaMathlibExt
