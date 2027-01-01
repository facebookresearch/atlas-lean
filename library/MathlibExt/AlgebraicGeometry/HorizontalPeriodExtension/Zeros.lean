/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Strip
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Zeros of a periodic weight near the puncture

At a sufficiently high zero of a strip weight where division by distance in the
exponential coordinate preserves continuity, divide out that factor and use a boundary
estimate to control the quotient. If zeros persisted arbitrarily high and each allowed
such division, repetition would contradict positivity at a point with exponential norm
below one eighth its value at height one.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "lap" => Laplacian.laplacian
local notation "π₁" => Function.Periodic.qParam 1
local notation "R₁" => ‖π₁ Complex.I‖

variable {f : ℂ → ℝ} {a c z : ℂ}

/-- The period-one exponential coordinate is uniformly small at sufficiently
large heights by `Function.Periodic.qParam_tendsto`. -/
theorem small_q {r : ℝ} (hr : 0 < r) : ∃ y : ℝ, ∀ z : ℂ, y ≤ z.im → ‖π₁ z‖ < r := by
  have h : ∀ᶠ z in Filter.comap Complex.im Filter.atTop, ‖π₁ z‖ < r :=
    ((Function.Periodic.qParam_tendsto zero_lt_one).mono_right nhdsWithin_le_nhds).norm.eventually
      (gt_mem_nhds (by simpa using hr))
  obtain ⟨y, hy⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp h)
  exact ⟨y, fun z hz => hy _ hz z rfl⟩

/-- A period-one function has the same value on any two lifts of a single
point by `Function.Periodic.qParam_left_inv_mod_period`. -/
theorem periodic_fibre {F : Type*} {g : ℂ → F} (hg : Function.Periodic g 1)
    (h : π₁ z = π₁ c) : g z = g c := by
  have eq (t : ℂ) : g (Function.Periodic.invQParam 1 (π₁ t)) = g t := by
    obtain ⟨n, hn⟩ := Function.Periodic.qParam_left_inv_mod_period one_ne_zero t
    rw [hn, Complex.ofReal_one]
    exact hg.int_mul n t
  rw [← eq z, h, eq]

private def divided (f : ℂ → ℝ) (a z : ℂ) : ℝ := R₁ / 2 * (f z / ‖π₁ z - a‖)

private def removable (f : ℂ → ℝ) (a : ℂ) : Prop :=
  ∀ z : ℂ, 1 ≤ z.im → π₁ z = a →
    f z = 0 ∧ ContinuousAt (fun t => f t / ‖π₁ t - a‖) z

private theorem divided_weight (hf : StripWeight f) (ha : 0 < ‖a‖)
    (ha' : ‖a‖ < R₁ / 8) (hr : removable f a) : StripWeight (divided f a) := by
  have hR : 0 < R₁ := norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _)
  have hQ : Continuous (fun t => ‖π₁ t - a‖) :=
    ((Function.Periodic.continuous_qParam (h := 1)).sub continuous_const).norm
  have per : Function.Periodic (divided f a) 1 := by
    intro t
    rw [divided, divided, hf.periodic t, q_periodic t]
  have cont (t : ℂ) (ht : 1 ≤ t.im) : ContinuousAt (divided f a) t := by
    apply ContinuousAt.const_mul
    by_cases he : π₁ t = a
    · exact (hr t ht he).2
    exact (hf.continuous t ht).div hQ.continuousAt (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))
  have strict (t : ℂ) (ht : 1 ≤ t.im) (hp : 0 < divided f a t) :
      ContDiffAt ℝ 2 (Real.log ∘ divided f a) t ∧ 0 < lap (Real.log ∘ divided f a) t := by
    have hn : π₁ t - a ≠ 0 := by
      intro he
      simp [divided, he] at hp
    have hp' : 0 < f t := (hf.range t ht).1.lt_of_ne fun he => by
      simp [divided, ← he] at hp
    have hA : AnalyticAt ℂ (fun u => π₁ u - a) t :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Filter.Eventually.of_forall fun u => ((Function.Periodic.differentiable_qParam (h := 1))
          u).sub_const _)
    let k := fun u => Real.log (R₁ / 2) - Real.log ‖π₁ u - a‖
    have hk : InnerProductSpace.HarmonicAt k t :=
      (InnerProductSpace.harmonicAt_const _).sub (hA.harmonicAt_log_norm hn)
    have he : Filter.EventuallyEq (nhds t) (Real.log ∘ divided f a) (Real.log ∘ f + k) := by
      filter_upwards [(hf.continuous t ht).eventually_ne hp'.ne', hQ.continuousAt.eventually_ne
        (norm_ne_zero_iff.mpr hn)] with u hu hu'
      simp only [Function.comp_apply, divided, Pi.add_apply, k]
      rw [Real.log_mul (by positivity) (div_ne_zero hu hu'), Real.log_div hu hu']
      ring
    obtain ⟨df, hf'⟩ := hf.strict t ht hp'
    have hdiff : ContDiffAt ℝ 2 (Real.log ∘ f + k) t := df.add hk.1
    refine ⟨hdiff.congr_of_eventuallyEq he, ?_⟩
    rw [(InnerProductSpace.laplacian_congr_nhds he).self_of_nhds, df.laplacian_add hk.1,
      hk.2.self_of_nhds, Pi.zero_apply, add_zero]
    exact hf'
  have bot (t : ℂ) (ht : t.im = 1) : divided f a t ≤ 1 := by
    have he : ‖π₁ t‖ = R₁ := by rw [Function.Periodic.norm_qParam,
      Function.Periodic.norm_qParam, ht, Complex.I_im]
    have hb : R₁ / 2 ≤ ‖π₁ t - a‖ := by linarith [norm_sub_norm_le (π₁ t) a]
    rw [divided, ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < ‖π₁ t - a‖), one_mul]
    exact (mul_le_of_le_one_right (by positivity) (hf.range t ht.ge).2).trans hb
  have top : ∃ y K : ℝ, ∀ t : ℂ, y ≤ t.im → divided f a t ≤ K := by
    obtain ⟨y, hy⟩ := small_q (half_pos ha)
    refine ⟨max 1 y, R₁ / 2 * (1 / (‖a‖ / 2)), fun t ht => ?_⟩
    obtain ⟨ht₁, ht₂⟩ := max_le_iff.mp ht
    have hb : ‖a‖ / 2 ≤ ‖π₁ t - a‖ := by
      rw [norm_sub_rev]
      linarith [hy t ht₂, norm_sub_norm_le a (π₁ t)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ zero_le_one (hf.range t ht₁).2 (half_pos ha) hb) (by positivity)
  refine ⟨per, cont, fun t ht => ⟨?_, strip_bounded per cont strict bot top ht⟩, strict⟩
  exact mul_nonneg (by positivity) (div_nonneg (hf.range t ht).1 (norm_nonneg _))

private theorem divided_removable {d : ℂ} (h : removable f d) (hne : d ≠ a) :
    removable (divided f a) d := by
  intro t ht he
  obtain ⟨hz, hd⟩ := h t ht he
  have hq : ContinuousAt (fun u => ‖π₁ u - a‖) t :=
    (Function.Periodic.continuous_qParam.continuousAt.sub continuousAt_const).norm
  refine ⟨by simp [divided, hz], ?_⟩
  have hn : ‖π₁ t - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (he ▸ hne))
  apply ((hd.div hq hn).const_mul (R₁ / 2)).congr_of_eventuallyEq
  filter_upwards with u
  simp only [divided, Pi.div_apply, div_eq_mul_inv]
  ring

private theorem small_of_zeros (hc : 1 ≤ c.im) (hq : ‖π₁ c‖ < R₁ / 8) (n : ℕ)
    (hf : StripWeight f) (hp : 0 < f c)
    (h : ∀ r : ℝ, 0 < r → ∃ a : ℂ, 0 < ‖a‖ ∧ ‖a‖ < r ∧ removable f a) :
    f c ≤ ((1 : ℝ) / 2) ^ n := by
  induction n generalizing f with
  | zero => simpa using (hf.range c hc).2
  | succ n ih =>
    obtain ⟨a, ha, ha', hr⟩ := h (R₁ / 8)
      (by have := norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero (h := 1) Complex.I)
          positivity)
    have hne : π₁ c ≠ a := fun he => hp.ne' (hr c hc he).1
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle : 2 * f c ≤ divided f a c := by
      rw [divided, ← mul_div_assoc, le_div_iff₀ hd, mul_comm 2, mul_assoc, mul_comm (R₁ / 2)]
      apply mul_le_mul_of_nonneg_left _ hp.le
      linarith [norm_sub_le (π₁ c) a]
    have h' : divided f a c ≤ (1 / 2 : ℝ) ^ n := by
      apply ih (divided_weight hf ha ha' hr) (lt_of_lt_of_le (by positivity) hle)
      intro r hr'
      obtain ⟨d, hd', hlt, hdiv⟩ := h _ (lt_min hr' ha)
      exact ⟨d, hd', (lt_min_iff.mp hlt).1,
        divided_removable hdiv (fun he => (lt_min_iff.mp hlt).2.ne (congrArg norm he))⟩
    rw [pow_succ]
    linarith

/-- Let a strip weight be positive at a point of height at least one where
the exponential parameter has norm less than one eighth its norm at height
one. If at each zero of height at least one the weight divided by the
distance in the exponential coordinate is continuous, then the weight is
positive above some height. -/
theorem StripWeight.positive_above (hf : StripWeight f)
    (hc : 1 ≤ c.im) (hq : ‖π₁ c‖ < R₁ / 8) (hp : 0 < f c)
    (h : ∀ z : ℂ, 1 ≤ z.im → f z = 0 → ContinuousAt (fun t => f t / ‖π₁ t - π₁ z‖) z) :
    ∃ y : ℝ, ∀ z : ℂ, y ≤ z.im → 0 < f z := by
  by_contra! hn
  obtain ⟨n, hlt⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1 / 2 : ℝ) < 1)
  apply hlt.not_ge
  apply small_of_zeros hc hq n hf hp
  intro r hr
  obtain ⟨y, hy⟩ := small_q hr
  obtain ⟨z, hz, hz'⟩ := hn (max 1 y)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hz
  refine ⟨π₁ z, norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _), hy z h₂, ?_⟩
  intro t ht he
  have ht' := (periodic_fibre hf.periodic he).trans (hz'.antisymm (hf.range z h₁).1)
  exact ⟨ht', by rw [← he]; exact h t ht ht'⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
