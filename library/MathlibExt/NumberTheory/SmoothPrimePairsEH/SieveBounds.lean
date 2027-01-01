/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Coloring
public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Moments
import Mathlib.Tactic

/-!
# Main-term bounds for the affine sieve profile

The shifted sum has two exclusive coordinates. Summing either one first integrates
the affine profile to a quadratic, uniformly over the five remaining coordinates.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real Filter Topology

noncomputable section

variable {W v g : ℕ} {X : ℝ}

private def model (W : ℕ) (X : ℝ) (g : ℕ) :=
  let u := log X - log g
  if g ∈ reduced W X then density W * (u + 6 * u ^ 2 / log X) else 0

private def main (W : ℕ) (X : ℝ) := box W X 5 (fun g => model W X g ^ 2)

/-- Sum over the five shared coordinates of `model² / g`, where `g` is their product.
The model is `density W * (u + 6u² / log X)` for `u = log X - log g` when `g` lies in
`reduced W X`, zero otherwise. Subtract `14 * 13 * (2W + 1) * log X * mass W X ^ 5` for
inner summation error and `169 * 112 / 10^10 * mass W X ^ 7` for the seven-coordinate loss. -/
public def lower (W : ℕ) (X : ℝ) : ℝ :=
  main W X - 14 * (13 * (2 * W + 1)) * log X * mass W X ^ 5 -
    169 * (112 / 10 ^ 10 * mass W X ^ 7)

private theorem inner_sum (hg : g ∈ reduced W X) :
    inner W X g = scalar W 0 (X / g) + 12 / log X * scalar W 1 (X / g) := by
  rw [inner, ← scalar_div 0 hg, ← scalar_div 1 hg, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold profile
  split <;> ring

private theorem inner_error (hW : 0 < W) (hx : 1 < X) (hg : g ∈ reduced W X) :
    |inner W X g - model W X g| ≤ 13 * (2 * W + 1) := by
  have hl := log_pos hx
  obtain ⟨hg0, hle, _⟩ := mem_reduced.mp hg
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg0
  have hy := (one_le_div hg').mpr hle
  have h0 := scalar_bound hW 0 hy
  have h1 := scalar_bound hW 1 hy
  have hu : log (X / g) ≤ log X := log_le_log (by linarith)
    (div_le_self (by linarith) (by exact_mod_cast hg0))
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.reduceAdd, zero_add, pow_one, pow_zero,
    mul_one, div_one] at h0 h1
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hu
    (by positivity : (0 : ℝ) ≤ 2 * W + 1))) (by positivity : 0 ≤ 12 / log X)
  rw [← abs_of_pos (by positivity : 0 < 12 / log X), ← abs_mul,
    abs_of_pos (by positivity : 0 < 12 / log X)] at h2
  rw [show 12 / log X * ((2 * W + 1) * log X) = 12 * (2 * W + 1) by field_simp] at h2
  rw [inner_sum hg, model, ite_eq_left hg, ← log_div (by linarith) hg'.ne']
  have hb := (abs_add_le _ _).trans (add_le_add h0 h2)
  convert hb using 2 <;> ring

private theorem model_le (hW : 0 < W) (hx : 1 < X) (hg : g ∈ reduced W X) :
    0 ≤ model W X g ∧ model W X g ≤ 7 * log X := by
  have hl := log_pos hx
  obtain ⟨hg0, hle, _⟩ := mem_reduced.mp hg
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg0
  have hu := sub_nonneg.mpr (log_le_log hg' hle)
  have hv : log X - log g ≤ log X := sub_le_self _ (log_nonneg (by exact_mod_cast hg0))
  have hd : 0 ≤ density W := by unfold density; positivity
  have hd' : density W ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < W)).mpr
    (Nat.cast_le.mpr (Nat.totient_le W))
  simp only [model, ite_eq_left hg]
  refine ⟨by positivity, ?_⟩
  apply (mul_le_of_le_one_left (by positivity) hd').trans
  have h : 6 * (log X - log g) ^ 2 / log X ≤ 6 * log X := by
    rw [div_le_iff₀ hl]
    nlinarith [pow_le_pow_left₀ hu hv 2]
  linarith

private theorem square_bound (hW : 0 < W) (hx : 1 < X) :
    main W X - 14 * (13 * (2 * W + 1)) * log X * mass W X ^ 5 ≤
      box W X 5 (fun g => inner W X g ^ 2) := by
  rw [main, ← box_const]
  have he (f : ℕ → ℝ) (c : ℝ) : box W X 5 f - box W X 5 (fun _ => c) =
      box W X 5 (fun g => f g - c) := by simp only [box, sub_div, sum_sub_distrib]
  rw [he]
  apply box_le
  intro g _ _
  have hl := log_pos hx
  by_cases hg : g ∈ reduced W X
  · obtain ⟨h0, h1⟩ := model_le hW hx hg
    have h := (abs_le.mp (inner_error hW hx hg)).1
    have hu := mul_le_mul_of_nonneg_left h h0
    have hv := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 13 * (2 * W + 1))
    nlinarith [sq_nonneg (inner W X g - model W X g)]
  · simp only [model, ite_eq_right hg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub]
    exact le_trans (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- For a presieve and `X > 1`, the seven-coordinate approximation bounds the weighted
sum of the shared-factor kernel on ordered squarefree divisors below. -/
public theorem lower_le (H : Presieve W v) (hx : 1 < X) :
    lower W X ≤ ∑ d ∈ sift W X, ∑ e ∈ sift W X,
      profile W X d * profile W X e * shared d e := by
  exact (sub_le_sub (square_bound H.pos hx) le_rfl).trans (prime_colors H hx)

private theorem six_formula (W : ℕ) (X : ℝ) :
    box W X 6 (fun d => profile W X d ^ 2) / log X ^ 6 =
      moment W 6 0 X / log X ^ 6 + 24 * (moment W 6 1 X / log X ^ 7) +
      144 * (moment W 6 2 X / log X ^ 8) := by
  unfold moment box
  simp only [sum_div, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [profile]
  split <;> ring

/-- For positive `W`, the squared profile on the six-coordinate box divided by `log X ^ 6`
tends to `density W ^ 6 * (67/5040)`. -/
public theorem upper_limit (hW : 0 < W) :
    Tendsto (fun X => box W X 6 (fun d => profile W X d ^ 2) / log X ^ 6) atTop
      (𝓝 (density W ^ 6 * (67 / 5040))) := by
  have ht := ((moment_limit hW 6 0).add ((moment_limit hW 6 1).const_mul 24)).add
    ((moment_limit hW 6 2).const_mul 144)
  simp_rw [six_formula]
  convert ht using 2
  norm_num [Nat.factorial]
  ring

private theorem seven_formula (W : ℕ) (X : ℝ) :
    main W X / log X ^ 7 = density W ^ 2 * (moment W 5 2 X / log X ^ 7 +
      12 * (moment W 5 3 X / log X ^ 8) + 36 * (moment W 5 4 X / log X ^ 9)) := by
  unfold main moment box
  simp only [sum_div, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [model]
  split <;> ring

private theorem main_limit (hW : 0 < W) :
    Tendsto (fun X => main W X / log X ^ 7) atTop (𝓝 (density W ^ 7 * (23 / 5040))) := by
  have ht := (((moment_limit hW 5 2).add ((moment_limit hW 5 3).const_mul 12)).add
    ((moment_limit hW 5 4).const_mul 36)).const_mul (density W ^ 2)
  simp_rw [seven_formula]
  convert ht using 2
  norm_num [Nat.factorial]
  ring

/-- For positive `W`, the lower approximation divided by `log X ^ 7` tends to the
seventh power of the density times `23/5040 - 169 * 112 / 10^10`. -/
public theorem lower_limit (hW : 0 < W) :
    Tendsto (fun X => lower W X / log X ^ 7) atTop
      (𝓝 (density W ^ 7 * (23 / 5040 - 169 * 112 / 10 ^ 10))) := by
  have hm := mass_limit hW
  have he := (tendsto_log_atTop.const_div_atTop (14 * (13 * (2 * (W : ℝ) + 1)))).mul (hm.pow 5)
  have ht := ((main_limit hW).sub he).sub ((hm.pow 7).const_mul (169 * 112 / 10 ^ 10))
  rw [zero_mul, sub_zero, show density W ^ 7 * (23 / 5040) - 169 * 112 / 10 ^ 10 * density W ^ 7 =
    density W ^ 7 * (23 / 5040 - 169 * 112 / 10 ^ 10) by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
  have hl := log_pos hx
  unfold lower
  field_simp

end

end MetaMathlibExt.SmoothPrimePairsEH
