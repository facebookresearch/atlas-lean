/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceProduct
import MathlibExt.NumberTheory.TotientSigmaDistribution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic

/-!
# Nonreal character moments

For large `X` take a character of positive modulus at most `X^512` with nonprincipal
square. The three-factor inequality at `1 + X^(-12)` gives a lower bound for the norm
of its L-series. A first difference estimate gives the bound `X^(-11)` throughout
`1 < s ≤ 1 + X^(-12)`. We then solve the triangular system for the moments twisted by
the von Mangoldt function.
-/

open Finset Filter
open scoped Topology ArithmeticFunction.vonMangoldt LSeries.notation

namespace MathlibExt.Combinatorics.PrimeWalk

/-- For large real `Y` the sum of `1 / n^(1 + 1/Y)` over the naturals is at most `2 Y`,
by `MetaMathlibExt.card_totient_sigma_ge_div_isBigO.zeta_sum_bounds`. -/
public lemma eventual_zeta_bound :
    ∀ᶠ Y : ℝ in atTop, ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + Y⁻¹) ≤ 2 * Y := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hs : 1 < 1 + Y⁻¹ := lt_add_of_pos_right _ (by positivity)
  have h := (MetaMathlibExt.card_totient_sigma_ge_div_isBigO.zeta_sum_bounds hs).2
  simp only [add_sub_cancel_left, inv_inv, Real.rpow_neg (Nat.cast_nonneg _)] at h
  simpa only [one_div] using h.trans (show 1 + Y ≤ 2 * Y by linarith)

/-- Specialize `MetaMathlibExt.card_totient_sigma_ge_div_isBigO.norm_series_le_zeta_sum`
to the principal character at `1 + X^(-12)` for large real `X`, uniformly in the modulus. -/
private lemma principal_bound :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ),
      ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ q) n) ↑(1 + (X ^ 12)⁻¹)‖ ≤ X ^ 13 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_pow_atTop (by decide : 12 ≠ 0)).eventually eventual_zeta_bound] with X hX hz
  intro q
  have hx : 0 < X := by linarith
  have hs : 1 < 1 + (X ^ 12)⁻¹ := lt_add_of_pos_right _ (by positivity)
  refine le_trans ?_ (hz.trans (by rw [pow_succ X 12, mul_comm (2 : ℝ)]; gcongr))
  simpa only [one_div, Real.rpow_neg (Nat.cast_nonneg _)] using
    MetaMathlibExt.card_totient_sigma_ge_div_isBigO.norm_series_le_zeta_sum
      (1 : DirichletCharacter ℂ q) hs

private lemma lower_at_offset :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
      (q : ℝ) ≤ X ^ 512 →
      1 ≤ X ^ 10 * ‖LSeries (fun n : ℕ => χ n) ↑(1 + (X ^ 12)⁻¹)‖ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), principal_bound, periodic_moment_bound 0 0 0]
    with X hx hp hb
  intro q inst χ hχ hq
  let s := 1 + (X ^ 12)⁻¹
  have hs : 1 < s := lt_add_of_pos_right _ (by positivity)
  have h2 : ‖LSeries (fun n : ℕ => (χ ^ 2) n) ↑s‖ ≤ X := by
    simpa [moment_zero (by linarith : 0 < s)] using
      hb (χ ^ 2) hχ hq hs (le_refl (0 : ℝ)) (by simp)
  have h := DirichletCharacter.norm_LSeries_product_ge_one χ
    (by positivity : 0 < (X ^ 12)⁻¹) 0
  simp only [Complex.ofReal_zero, mul_zero, add_zero, norm_mul, norm_pow, ge_iff_le,
    ← Complex.ofReal_one, ← Complex.ofReal_add] at h
  apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [one_pow]
  apply h.trans
  calc
    _ ≤ (X ^ 13) ^ 3 * ‖LSeries (fun n : ℕ => χ n) ↑s‖ ^ 4 * X := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp q) _)
        (by positivity)) h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma lower_near_one :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
      (q : ℝ) ≤ X ^ 512 → ∀ {s : ℝ}, 1 < s → s ≤ 1 + (X ^ 12)⁻¹ →
        1 ≤ X ^ 11 * ‖LSeries (fun n : ℕ => χ n) ↑s‖ := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), lower_at_offset, periodic_moment_bound 12 1 0]
    with X hx ha hb
  intro q inst χ hχ hq s hs hs'
  have hc : χ ≠ 1 := by rintro rfl; simp at hχ
  have hp : 0 < X := by linarith
  let t := 1 + (X ^ 12)⁻¹
  let B (u : ℝ) := LSeries (fun n : ℕ => χ n) ↑u
  have hh : 0 ≤ t - s := sub_nonneg.mpr hs'
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < t := by unfold t; positivity
  have hd : ‖B s - B t‖ ≤ X * (X ^ 12)⁻¹ := by
    have h := hb χ hc hq hs hh (by unfold t; linarith)
    have hf : LSeriesSummable (fun n : ℕ => χ n) s :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
    simp only [pow_zero, one_mul, pow_one, moment_succ hs0 hh 0 hf,
      moment_zero hs0, moment_zero hs1, add_sub_cancel] at h
    exact h
  have he : X ^ 11 * ‖B t‖ ≤ 1 + X ^ 11 * ‖B s‖ := by
    have hle := norm_le_norm_sub_add (B t) (B s)
    rw [norm_sub_rev] at hle
    have heq : X ^ 11 * (X * (X ^ 12)⁻¹) = 1 := by field_simp
    rw [← heq, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hle.trans (by gcongr)) (by positivity)
  have ho : X ≤ X ^ 11 * ‖B t‖ := by
    simpa only [mul_one, ← mul_assoc, ← pow_succ'] using
      mul_le_mul_of_nonneg_left (ha χ hχ hq) hp.le
  change 1 ≤ X ^ 11 * ‖B s‖
  linarith


private lemma triangular {X h : ℝ} (hX : 1 ≤ X) (hh : 0 ≤ h) (j : ℕ)
    (hbig : 1 + (∑ i ∈ range j, (j.choose i : ℝ)) ≤ X) (A B : ℕ → ℂ)
    (hl : 1 ≤ X ^ 11 * ‖B j‖) (hb : ∀ i ∈ range j, ‖B i‖ ≤ X * h ^ (j - i))
    (ha : ∀ i ∈ range j, ‖A i‖ ≤ (X ^ 13) ^ (i + 1) * h ^ i)
    (hc : ‖∑ i ∈ range (j + 1), (j.choose i : ℂ) * (A i * B i)‖ ≤ X * h ^ j) :
    ‖A j‖ ≤ (X ^ 13) ^ (j + 1) * h ^ j := by
  let S (i : ℕ) := (j.choose i : ℂ) * (A i * B i)
  let D := (X ^ 13) ^ j * X * h ^ j
  have hD : 0 ≤ D := by unfold D; positivity
  have ht : ‖∑ i ∈ range j, S i‖ ≤ (∑ i ∈ range j, (j.choose i : ℝ)) * D := by
    rw [sum_mul]
    apply norm_sum_le_of_le
    intro i hi
    unfold S
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hip := mem_range.mp hi
    calc
      _ ≤ ((X ^ 13) ^ (i + 1) * h ^ i) * (X * h ^ (j - i)) :=
        mul_le_mul (ha i hi) (hb i hi) (norm_nonneg _) (by positivity)
      _ ≤ ((X ^ 13) ^ j * h ^ i) * (X * h ^ (j - i)) := by
        have : 1 ≤ X ^ 13 := one_le_pow₀ hX
        gcongr
        exact hip
      _ = D := by
        unfold D
        rw [show (X ^ 13) ^ j * h ^ i * (X * h ^ (j - i)) =
          (X ^ 13) ^ j * X * (h ^ i * h ^ (j - i)) by ring, ← pow_add, Nat.add_sub_of_le hip.le]
  have hs : ‖A j‖ * ‖B j‖ ≤ X * D := by
    have he : A j * B j = (∑ i ∈ range (j + 1), S i) - ∑ i ∈ range j, S i := by
      simp [sum_range_succ, S]
    rw [← norm_mul, he]
    refine (norm_sub_le ..).trans ((add_le_add hc ht).trans ?_)
    have hd : X * h ^ j ≤ D := by
      unfold D
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ hX))
    exact (add_le_add_left hd _).trans (by
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hbig hD)
  calc
    _ ≤ ‖A j‖ * (X ^ 11 * ‖B j‖) := le_mul_of_one_le_right (norm_nonneg _) hl
    _ = X ^ 11 * (‖A j‖ * ‖B j‖) := by ring
    _ ≤ X ^ 11 * (X * D) := by gcongr
    _ = _ := by unfold D; rw [pow_succ (X ^ 13)]; ring


private lemma twist_bound (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
      (q : ℝ) ≤ X ^ 512 → ∀ {s : ℝ}, 1 < s → s + j * (X ^ 16)⁻¹ ≤ 1 + (X ^ 12)⁻¹ →
      ‖moment (fun n => χ n * (Λ n : ℂ)) s ((X ^ 16)⁻¹) j‖ ≤
        (X ^ 13) ^ (j + 1) * ((X ^ 16)⁻¹) ^ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hA := (eventually_all_finset (range j)).mpr (fun i hi => ih i (mem_range.mp hi))
    have hB := (eventually_all_finset (range j)).mpr
      (fun i _ => periodic_moment_bound 16 (j - i) 0)
    filter_upwards [eventually_ge_atTop (1 : ℝ), lower_near_one, hA, hB,
      periodic_moment_bound 16 j 1,
      eventually_ge_atTop (1 + ∑ i ∈ range j, (j.choose i : ℝ))] with X hX hl ha hb hc hbig
    intro q inst χ hχ hq s hs hs'
    have hne : χ ≠ 1 := by rintro rfl; simp at hχ
    let h := (X ^ 16)⁻¹
    have hh : 0 ≤ h := by unfold h; positivity
    have hx (i : ℕ) : 1 < s + i * h := lt_add_of_lt_of_nonneg hs (by positivity)
    let f (n : ℕ) := χ n * (Λ n : ℂ)
    let g (n : ℕ) := χ n
    have hf : LSeriesSummable f s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
    have hg : LSeriesSummable g s := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
    refine triangular hX hh j hbig (moment f s h) (fun i => moment g (s + i * h) h (j - i))
      ?_ ?_ ?_ ?_
    · rw [Nat.sub_self, moment_zero (zero_lt_one.trans (hx j))]
      exact hl χ hχ hq (hx j) hs'
    · intro i hi
      simpa only [pow_zero, one_mul] using hb i hi χ hne hq (hx i) hh le_rfl
    · intro i hi
      refine ha i hi χ hχ hq hs (le_trans ?_ hs')
      have hlt := (mem_range.mp hi).le
      gcongr
    · rw [← moment_convolution (zero_lt_one.trans hs) hh j hf hg]
      have he : f ⍟ g = fun n : ℕ => (Real.log n : ℝ) ^ 1 * χ n := by
        simpa only [f, g, pow_one, Complex.natCast_log, Pi.mul_def, mul_comm] using
          DirichletCharacter.convolution_twist_vonMangoldt χ
      rw [he]
      exact hc χ hne hq hs hh le_rfl

/-- With `h = X⁻¹⁶` and any fixed natural `j`, for all sufficiently large positive `X`,
the order-`j` moment of `χ Λ` at `1 + h` multiplied by `h` has norm at most `X^(-3(j+1))`
uniformly over positive moduli `q ≤ X^512` and characters with nonprincipal square. -/
public theorem norm_twist_moment_le (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
      (q : ℝ) ≤ X ^ 512 →
        (X ^ 16)⁻¹ * ‖moment (fun n => χ n * (Λ n : ℂ)) (1 + (X ^ 16)⁻¹) ((X ^ 16)⁻¹) j‖ ≤
          (X ^ (3 * (j + 1)))⁻¹ := by
  filter_upwards [twist_bound j, eventually_gt_atTop (0 : ℝ),
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually (eventually_ge_atTop (1 + (j : ℝ)))]
    with X hb hx hX
  intro q inst χ hχ hq
  have hs : 1 + (X ^ 16)⁻¹ + j * (X ^ 16)⁻¹ ≤ 1 + (X ^ 12)⁻¹ := by
    rw [add_assoc, add_le_add_iff_left, ← one_add_mul, ← div_eq_mul_inv, div_le_iff₀
      (by positivity), show X ^ 16 = X ^ 12 * X ^ 4 by ring,
      inv_mul_cancel_left₀ (by positivity)]
    exact hX
  refine (mul_le_mul_of_nonneg_left (hb χ hχ hq (lt_add_of_pos_right _ (by positivity)) hs)
    (by positivity : 0 ≤ (X ^ 16)⁻¹)).trans (le_of_eq ?_)
  rw [mul_left_comm, ← pow_succ', ← mul_pow, pow_mul X 3, ← inv_pow (X ^ 3) (j + 1)]
  apply congrArg (fun t : ℝ => t ^ (j + 1))
  field_simp

end MathlibExt.Combinatorics.PrimeWalk
