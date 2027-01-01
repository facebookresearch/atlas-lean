/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceMinorSeries
public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceRoots
public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceTwistLimit
import Mathlib.Tactic

/-!
# Replacing a frequency by a nearby root of unity

For sufficiently large `X` and unit complex numbers within `exp(-X^32)` of one another,
interpolate the bounds two and `n exp(-X^32)` for the distance between their powers.
The exponent is the difference between the steps at scales `X` and `2X`. This compares
the error directly to a zeroth moment at the second scale.
-/

open Finset Real Filter
open scoped ArithmeticFunction.vonMangoldt Topology

namespace MathlibExt.Combinatorics.PrimeWalk

variable {X : ℝ} {z w : ℂ}

private lemma interpolated {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : ‖z - w‖ ≤ exp (-(X ^ 32))) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ 2 * (n : ℝ) ^ r * exp (-(X ^ 32) * r) := by
  rw [Real.exp_mul, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  rcases le_total ((n : ℝ) * exp (-(X ^ 32))) 1 with hl | hl
  · refine (unit_pow_bound hz hw n).trans ((mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg n)).trans ?_)
    exact (Real.self_le_rpow_of_le_one (by positivity) hl hr').trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine (norm_sub_le ..).trans ?_
  rw [norm_pow, norm_pow, hz, hw, one_pow, one_add_one_eq_two]
  exact le_mul_of_one_le_right (by norm_num) (one_le_rpow hl hr)

private lemma scale_comparison (hx : 262144 ≤ X) :
    0 ≤ step X - step (2 * X) ∧ step X - step (2 * X) ≤ 1 ∧
      2 * step X * exp (-(X ^ 32) * (step X - step (2 * X))) ≤ X⁻¹ * step (2 * X) := by
  have hp : 0 < X := by linarith
  have h₁ := step_pos hp
  have h₂ := step_pos (by positivity : 0 < 2 * X)
  have he : step X = 65536 * step (2 * X) := by
    rw [step, step, mul_pow, mul_inv]
    ring
  refine ⟨by linarith, ?_, ?_⟩
  · have hs : step X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ X))
    linarith
  have hl : 131072 * X ≤ exp (X ^ 32 * (step X - step (2 * X))) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hb : 262144 * X ≤ X ^ 16 := by
      apply le_trans (mul_le_mul_of_nonneg_right hx hp.le)
      rw [← sq]
      exact pow_le_pow_right₀ (by linarith) (by decide)
    have hc : X ^ 16 = X ^ 32 * step X := by
      rw [step, show X ^ 32 = X ^ 16 * X ^ 16 by ring, mul_inv_cancel_right₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show step X / 2 ≤ step X - step (2 * X)
      by linarith) (by positivity : 0 ≤ X ^ 32)]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ X⁻¹ * step (2 * X)))
  rw [he]
  field_simp
  norm_num

private lemma pointwise_error (hx : 262144 ≤ X) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : ‖z - w‖ ≤ exp (-(X ^ 32))) (n : ℕ) :
    mass X 200 n * ‖z ^ n - w ^ n‖ ≤ X⁻¹ * mass (2 * X) 0 n := by
  have hp : 0 < X := by linarith
  obtain ⟨hr, hr', hb⟩ := scale_comparison hx
  have hh := step_pos hp
  let r := step X - step (2 * X)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mass]
  have hn' : 0 < (n : ℝ) := by positivity
  have he : 1 / (n : ℝ) ^ (1 + step X) * (n : ℝ) ^ r =
      weight (1 + step (2 * X)) (step (2 * X)) 0 n := by
    rw [weight, pow_zero, show 1 + step (2 * X) = 1 + step X - r by unfold r; ring,
      Real.rpow_sub hn' (1 + step X) r]
    field_simp
  let t := exp (-(X ^ 32) * r)
  calc
    _ ≤ step X * (1 / (n : ℝ) ^ (1 + step X)) * Λ n * (2 * (n : ℝ) ^ r * t) := by
      refine mul_le_mul ?_ (interpolated hr hr' hz hw h n) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (weight_bounds _ hh.le _ _).2 hh.le) ArithmeticFunction.vonMangoldt_nonneg
    _ = 2 * step X * t * (1 / (n : ℝ) ^ (1 + step X) * (n : ℝ) ^ r) * Λ n := by ring
    _ ≤ X⁻¹ * step (2 * X) * (1 / (n : ℝ) ^ (1 + step X) * (n : ℝ) ^ r) * Λ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
        ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by rw [he, mass]; ring


/-- At positive scale and unit frequency the series defining the twist is summable. -/
public lemma summable_twist (hx : 0 < X) (hz : ‖z‖ = 1) :
    Summable fun n => (mass X 200 n : ℂ) * z ^ n :=
  summable_mass_mul hx _ fun _ => by rw [norm_pow, hz, one_pow]

/-- For sufficiently large scales, every unit frequency gives a twist of norm at most two. -/
public lemma twist_le_two :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℂ}, ‖z‖ = 1 → ‖twist X z‖ ≤ 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_mass 200).eventually (gt_mem_nhds (by norm_num : 1 / ((200 : ℕ) + 1 : ℝ) < 2))]
    with X hx ht
  intro z hz
  apply le_trans _ ht.le
  have h := (summable_twist hx hz).norm
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_ (summable_mass hx 200))
  intro n
  rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mass_nonneg hx ..)]

/-- For sufficiently large scales, two unit complex frequencies within
`exp(-X^32)` of each other give twists differing by at most `2/X`. -/
public theorem twist_approximation :
    ∀ᶠ X : ℝ in atTop, ∀ {z w : ℂ}, ‖z‖ = 1 → ‖w‖ = 1 → ‖z - w‖ ≤ exp (-(X ^ 32)) →
      ‖twist X z - twist X w‖ ≤ 2 * X⁻¹ := by
  have ht : Tendsto (fun X : ℝ => 2 * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (262144 : ℝ),
    (tendsto_mass 0 |>.comp ht).eventually (gt_mem_nhds (by norm_num : 1 / ((0 : ℕ) + 1 : ℝ) < 2))]
    with X hx hm
  intro z w hz hw h
  have hp : 0 < X := by linarith
  rw [twist, twist, ← (summable_twist hp hz).tsum_sub (summable_twist hp hw)]
  calc
    _ ≤ ∑' n, X⁻¹ * mass (2 * X) 0 n := by
      have h₁ := ((summable_twist hp hz).sub (summable_twist hp hw)).norm
      refine (norm_tsum_le_tsum_norm h₁).trans (h₁.tsum_le_tsum ?_
        ((summable_mass (by positivity) 0).mul_left _))
      intro n
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mass_nonneg hp ..)]
      exact pointwise_error hx hz hw h n
    _ ≤ _ := by
      rw [tsum_mul_left, mul_comm]
      exact mul_le_mul_of_nonneg_right hm.le (by positivity)


/-- On the major arcs the frequency is within `exp(-X^32)` of a unit complex root
whose positive order is at most `X^512`. -/
@[expose] public def Major (X : ℝ) (z : ℂ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ 0 < orderOf w ∧ (orderOf w : ℝ) ≤ X ^ 512 ∧
    ‖z - w‖ ≤ exp (-(X ^ 32))

private lemma eventually_large_order (hz : ‖z‖ = 1) (hn : ¬ IsOfFinOrder z) (N : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℂ, ‖w‖ = 1 → 0 < orderOf w →
      ‖z - w‖ ≤ exp (-(X ^ 32)) → N ≤ orderOf w := by
  have ht : Tendsto (fun X : ℝ => exp (-(X ^ 32))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop (by decide : 32 ≠ 0)))
  have hu : ∀ᶠ X : ℝ in atTop, ∀ d ∈ range N, 0 < d →
      (d : ℝ) * exp (-(X ^ 32)) < ‖z ^ d - 1‖ := by
    apply (eventually_all_finset _).mpr
    intro d _
    by_cases hd : 0 < d
    · have hne : z ^ d ≠ 1 := fun he => hn (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, he⟩)
      have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      filter_upwards [(ht.const_mul (d : ℝ)).eventually
        (gt_mem_nhds (by simpa using hpos : (d : ℝ) * 0 < ‖z ^ d - 1‖))] with X h
      exact fun _ => h
    exact Eventually.of_forall fun _ h => (hd h).elim
  filter_upwards [hu] with X h
  intro w hw hd h'
  by_contra! hlt
  have he := unit_pow_bound hz hw (orderOf w)
  rw [pow_orderOf_eq_one] at he
  exact (h _ (mem_range.mpr hlt) hd).not_ge (he.trans
    (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)))

/-- For a unit complex number of infinite order and any positive tolerance, the norm
of its twist is eventually at most that tolerance whenever it is on a major or minor arc. -/
public theorem small_on_arcs (hz : ‖z‖ = 1) (hn : ¬ IsOfFinOrder z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Major X z ∨ Minor X z → ‖twist X z‖ ≤ ε := by
  have ht : Tendsto (fun q : ℕ =>
      2 * (256 ^ 6 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 4) : ℝ))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul (256 ^ 6 * Real.sqrt 2)).const_mul 2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_large_order hz hn N, rational_bound, twist_approximation,
    minor_bound, tendsto_inv_atTop_zero.eventually (gt_mem_nhds
      (show 0 < ε / 10 by positivity))] with X hl hr he hm hx
  rintro (⟨w, hw, hd, hq, h⟩ | h)
  · let : NeZero (orderOf w) := ⟨hd.ne'⟩
    obtain ⟨a, ha, hwa⟩ := unit_frequency (z := w) rfl
    have hb := hr hq ha
    simp_rw [std_power, hwa] at hb
    have hk := hN (orderOf w) (hl w hw hd h)
    refine (norm_le_norm_sub_add _ (twist X w)).trans
      ((add_le_add (he hz hw h) hb).trans ?_)
    linarith
  exact (hm hz h).trans (by linarith)

end MathlibExt.Combinatorics.PrimeWalk
