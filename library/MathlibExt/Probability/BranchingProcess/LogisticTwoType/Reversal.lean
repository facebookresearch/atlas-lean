/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Hierarchy
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Moment coordinates for the diffusion generator

In a scaling regime the full generator on powers has an additional killing term from mutation
out of the measured type. Interchange the two types if necessary so the upward coefficient is
eventually nonnegative. Its quadratic term is strictly smaller than the one in the downward
coefficient. The linear weight then gives a common row bound even when the first few upward
coefficients are negative.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

private lemma eventually_up {b σ : ℝ} (h : 0 < b ∨ b = 0 ∧ 0 ≤ σ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ b * n.choose 2 + σ * n := by
  rcases h with h | ⟨rfl, h⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 - 2 * σ / b))] with n hn
    have hh := (div_le_iff₀ h).mp (show -(2 * σ) / b ≤ (n : ℝ) - 1 by
      rw [neg_div]; linarith)
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (show 0 ≤ ((n : ℝ) - 1) * b + 2 * σ by linarith)]
  · exact .of_forall fun n => by positivity

private lemma system_of_rates {a b σ θp θm : ℝ} (ha : 0 < a) (hba : b ≤ a)
    (hp : 0 ≤ θp) (hm : 0 ≤ θm) (h : 0 < b ∨ b = 0 ∧ 0 ≤ σ) :
    ∃ H : MomentSystem, ∀ n f,
      H.apply n f = (a * n.choose 2 + θp * n) * (f (n - 1) - f n) +
        (b * n.choose 2 + σ * n) * (f (n + 1) - f n) - θm * n * f n := by
  let d (n : ℕ) := a * n.choose 2 + θp * n
  let u (n : ℕ) := b * n.choose 2 + σ * n
  let k (n : ℕ) := θm * n
  let w (n : ℕ) := (n : ℝ) + 1
  let row (n : ℕ) := |d n| * w (n - 1) + |u n| * w (n + 1) -
    (d n + u n + k n) * w n
  have hr : ∀ᶠ n : ℕ in atTop, row n ≤ |σ| * w n := by
    filter_upwards [eventually_up h, eventually_ge_atTop 1] with n hn hn'
    have h₁ : 0 ≤ d n := by unfold d; positivity
    have h₂ : 0 ≤ u n := hn
    have h₃ : 0 ≤ k n * w n := by unfold k w; positivity
    have hh : u n - d n ≤ |σ| * w n := by
      unfold u d w
      linarith [mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg (α := ℝ) (n.choose 2)),
        mul_nonneg hp (Nat.cast_nonneg (α := ℝ) n), abs_nonneg σ,
        mul_le_mul_of_nonneg_right (le_abs_self σ) (Nat.cast_nonneg (α := ℝ) n)]
    have he : row n = u n - d n - k n * w n := by
      unfold row
      rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
      simp only [w, Nat.cast_sub hn', Nat.cast_add, Nat.cast_one]
      ring
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  obtain ⟨B, hB⟩ := ((Set.finite_Iio N).image row).bddAbove
  let c := |B| + |σ| + 1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨⟨d, u, k, c, hc, fun n => ?_⟩, fun _ _ => rfl⟩
  have hw : 1 ≤ w n := by simp [w]
  have he : row n < c * w n := by
    rcases le_or_gt N n with hn | hn
    · exact (hN _ hn).trans_lt (mul_lt_mul_of_pos_right
        (show |σ| < c by unfold c; linarith [abs_nonneg B]) (by linarith))
    have hb : row n ≤ B := hB (Set.mem_image_of_mem row (show n ∈ Set.Iio N from hn))
    exact (hb.trans_lt (show B < c by unfold c; linarith [le_abs_self B, abs_nonneg σ])).trans_le
      (le_mul_of_one_le_right hc.le hw)
  unfold row w at he
  linarith only [he]

private lemma generator_power (m sp sm vp vm θp θm : ℝ) (n : ℕ) (w : ℝ) :
    gillespieWrightFisherGenerator m sp sm vp vm θp θm (fun y => y ^ n) w =
      ((m + vm) * n.choose 2 + θp * n) * (w ^ (n - 1) - w ^ n) +
      ((vm - vp) * n.choose 2 + ((sp - vp) - (sm - vm)) * n) *
        (w ^ (n + 1) - w ^ n) - θm * n * w ^ n := by
  have he : gillespieWrightFisherGenerator m sp sm vp vm θp θm (fun y => y ^ n) w =
      gillespieWrightFisherGenerator m sp sm vp vm θp 0 (fun y => y ^ n) w -
        θm * n * w ^ n := by
    unfold gillespieWrightFisherGenerator
    rw [show deriv (fun y : ℝ => y ^ n) w = (n : ℝ) * w ^ (n - 1) by simp]
    cases n <;> simp only [Nat.cast_zero, Nat.add_sub_cancel, pow_succ] <;> ring
  rw [he, gillespieWrightFisherGenerator_pow, dualGenerator]
  ring

/-- Composing a real test with reflection `w ↦ 1 - w` interchanges the two selection,
variance, and mutation parameters of the frequency generator. -/
lemma generator_reflection (m sp sm vp vm θp θm : ℝ) (f : ℝ → ℝ) (w : ℝ) :
    gillespieWrightFisherGenerator m sp sm vp vm θp θm (fun y => f (1 - y)) w =
      gillespieWrightFisherGenerator m sm sp vm vp θm θp f (1 - w) := by
  have he : deriv (fun y => f (1 - y)) = fun y => -deriv f (1 - y) :=
    funext (deriv_comp_const_sub f 1)
  rw [gillespieWrightFisherGenerator, gillespieWrightFisherGenerator, he,
    deriv.fun_neg, deriv_comp_const_sub]
  ring

/-- In every regime, one can choose a C² involution preserving the unit interval
and a moment system satisfying the strict row inequality such that the generator on
powers of this coordinate agrees with the moment system, pointwise at every real
argument. The choice is the original coordinate or its reflection. -/
theorem Regime.exists_momentSystem (R : Regime) :
    ∃ (H : MomentSystem) (a : ℝ → ℝ), (a = id ∨ a = fun w => 1 - w) ∧
      ContDiff ℝ 2 a ∧ Function.Involutive a ∧ Set.MapsTo a (Set.Icc 0 1) (Set.Icc 0 1) ∧
      ∀ (n : ℕ) (w : ℝ), R.generator (fun y => a y ^ n) w =
        H.apply n (fun j => a w ^ j) := by
  have hm : 0 < (R.m : ℝ) := R.hm
  have hp : 0 ≤ (R.θp : ℝ) := R.θp.coe_nonneg
  have hn : 0 ≤ (R.θm : ℝ) := R.θm.coe_nonneg
  by_cases h : 0 < R.vm - R.vp ∨ R.vm - R.vp = 0 ∧ 0 ≤ (R.sp - R.vp) - (R.sm - R.vm)
  · obtain ⟨H, hH⟩ := system_of_rates (a := R.m + R.vm)
      (add_pos hm R.hvm) (by linarith [R.hvp]) hp hn h
    refine ⟨H, id, Or.inl rfl, contDiff_id, fun _ => rfl, fun _ hu => hu, fun n w => ?_⟩
    rw [hH]
    exact generator_power ..
  · have h' : 0 < R.vp - R.vm ∨ R.vp - R.vm = 0 ∧ 0 ≤ (R.sm - R.vm) - (R.sp - R.vp) := by
      rcases lt_trichotomy R.vp R.vm with hl | he | hl
      · exact (h (.inl (by linarith))).elim
      · exact .inr ⟨by linarith, le_of_not_gt fun hg => h (.inr ⟨by linarith, by linarith⟩)⟩
      · exact .inl (by linarith)
    obtain ⟨H, hH⟩ := system_of_rates (a := R.m + R.vp) (add_pos hm R.hvp)
      (by linarith [R.hvm]) hn hp h'
    refine ⟨H, fun w => 1 - w, Or.inr rfl, by fun_prop, fun w => sub_sub_cancel _ _,
      fun w hw => ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩, fun n w => ?_⟩
    rw [generator, generator_reflection (f := fun y => y ^ n), hH]
    exact generator_power ..

end

end MathlibExt.Probability.LogisticBranching
