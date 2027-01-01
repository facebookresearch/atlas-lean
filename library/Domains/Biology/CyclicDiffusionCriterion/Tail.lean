/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A power test with weighted dissipation

Choose the exponent below both the dissipativity threshold and the noise growth exponent.
The latter controls the extra factor of the weight in the variance of the power test.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open Filter Topology Set Real
open scoped NNReal

variable {d : KolmogorovData} {c : Ambient} {a : ℝ}

private theorem weighted_noise (hc : ∀ i, 0 < c i)
    (ha : 0 < a) {δ : ℝ} (haδ : a ≤ δ)
    (h : Tendsto (fun x => ‖coordinates x‖ ^ δ * (∑ i, d.g i x ^ 2) / growthControl d x)
      atInfinity (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, weight c a x * (∑ i, d.g i x ^ 2) ≤ C * growthControl d x := by
  let D := 1 + ∑ i, c i
  have hD : 0 < D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hc i).le)
  have hn : Tendsto (fun x => ‖coordinates x‖) atInfinity atTop := tendsto_comap
  have e : ∀ᶠ x in atInfinity,
      weight c a x * (∑ i, d.g i x ^ 2) ≤ D ^ a * growthControl d x := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1), h.eventually (gt_mem_nhds one_pos)]
      with x h₁ h₂
    have hg := (div_lt_iff₀ (one_pos.trans_le (growth_one d x))).mp h₂
    rw [one_mul] at hg
    have hm : mass 1 c (coordinates x) ≤ D * ‖coordinates x‖ := by
      unfold D mass
      rw [add_mul, one_mul, Finset.sum_mul]
      refine add_le_add h₁ (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hc i).le)
      exact (le_abs_self _).trans (norm_le_pi_norm (coordinates x) i)
    have hw : weight c a x ≤ D ^ a * ‖coordinates x‖ ^ δ := by
      apply (rpow_le_rpow (zero_le_one.trans (mass_one hc x)) hm ha.le).trans
      rw [mul_rpow hD.le (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h₁ haδ) (by positivity)
    exact (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg.le (by positivity))
  obtain ⟨K, hk, he⟩ := compact_exception e
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn (weight_continuous hc a).continuousOn
  have h₀ : 0 ≤ D ^ a := by positivity
  refine ⟨max B (D ^ a), le_max_of_le_right h₀, ?_⟩
  intro x
  by_cases hx : x ∈ K
  · exact mul_le_mul (((le_abs_self _).trans (hb x hx)).trans (le_max_left _ _))
      (noise_sum_le d x) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_max_of_le_right h₀)
  · exact (he x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans (growth_one _ _)))

/-- The power test on ambient coordinates with offset one and exponent `a`. -/
@[expose] public def power (c : Ambient) (a : ℝ) (z : Ambient) : ℝ := mass 1 c z ^ a

/-- The power test is twice continuously differentiable where its base is positive. -/
public theorem power_smooth (c : Ambient) (a : ℝ) :
    ContDiffOn ℝ 2 (power c a) {z | 0 < mass 1 c z} := by
  exact (mass_smooth 1 c).contDiffOn.rpow_const_of_ne
    (fun z hz => (show 0 < mass 1 c z from hz).ne')

/-- The data of a power Lyapunov test: positive coefficients, a positive exponent, a positive
dissipation constant and a common nonnegative `C`. The drift is bounded above by `C` minus
the dissipation constant times the weight times the growth control. The variance rate is
bounded above by `C` times the weight times the growth control. -/
public structure Lyapunov (d : KolmogorovData) where
  c : Ambient
  a : ℝ
  b : ℝ
  C : ℝ
  hc : ∀ i, 0 < c i
  ha : 0 < a
  hb : 0 < b
  hC : 0 ≤ C
  drift : ∀ x, generator d (power c a) x ≤ C - b * (weight c a x * growthControl d x)
  variance : ∀ x, varianceRate d (power c a) x ≤ C * (weight c a x * growthControl d x)

private theorem power_drift (hd : StandingAssumptions d) (hc : ∀ i, 0 < c i) (ha : 0 < a)
    {γ : ℝ} (h : ∀ᶠ x in atInfinity,
      logDrift d 1 c x + a / 2 * logNoise d 1 c x ≤ -(γ / 2) * growthControl d x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, generator d (power c a) x ≤
      C - a * γ / 2 * (weight c a x * growthControl d x) := by
  let F := fun x => a * weight c a x * (logDrift d 1 c x + a / 2 * logNoise d 1 c x) +
    a * γ / 2 * (weight c a x * growthControl d x)
  have hf (i) := (hd.drift_lipschitz i).continuous
  have hg (i) := (hd.noise_lipschitz i).continuous
  have hm : Continuous (fun x => mass 1 c (coordinates x)) :=
    (mass_smooth 1 c).continuous.comp closed_coordinates.continuous
  have hn (x) : mass 1 c (coordinates x) ≠ 0 := (one_pos.trans_le (mass_one hc x)).ne'
  have hmd : Continuous (massDrift d c) := by unfold massDrift; fun_prop
  have hmn : Continuous (massNoise d c) := by unfold massNoise; fun_prop
  have hld : Continuous (logDrift d 1 c) := (hmd.div hm hn).sub
    ((continuous_const.mul hmn).div (hm.pow 2) fun x => pow_ne_zero _ (hn x))
  have hln : Continuous (logNoise d 1 c) :=
    hmn.div (hm.pow 2) fun x => pow_ne_zero _ (hn x)
  have hw := weight_continuous hc a
  have hG := growth_continuous hd
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨K, hk, he⟩ := compact_exception h
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro x
  unfold power
  rw [(power_test d a (one_pos.trans_le (mass_one hc x))).1, le_sub_iff_add_le]
  by_cases hx : x ∈ K
  · exact le_max_of_le_right ((le_abs_self (F x)).trans (hb x hx))
  · have hwp := one_pos.trans_le (weight_one hc ha x)
    refine le_max_of_le_left ?_
    linarith [mul_le_mul_of_nonneg_left (he x hx) (mul_pos ha hwp).le]

/-- Under the standing assumptions there exists a power Lyapunov test with weighted
negative drift up to an additive constant and variance bounded by a constant times the
weight times the growth control, uniformly on the entire orthant. -/
public theorem lyapunov (hd : StandingAssumptions d) : Nonempty (Lyapunov d) := by
  obtain ⟨c, hc, γ, ε, hg, he, h⟩ := hd.dissipative
  obtain ⟨δ, hδ, ht⟩ := hd.noise_growth
  obtain ⟨D, hD, hn, _, _⟩ := noise_bound d
  have hd' := one_pos.trans_le hD
  let a := min δ (γ / D)
  have ha : 0 < a := lt_min hδ (div_pos hg hd')
  have had := (le_div_iff₀ hd').mp (min_le_right δ (γ / D))
  obtain ⟨B, hB, hw⟩ := weighted_noise hc ha (min_le_left _ _) ht
  have h₁ : ∀ x, |logNoise d 1 c x| ≤ D * ∑ i, d.g i x ^ 2 := fun x =>
    hn x 1 one_pos.le c (fun i => (hc i).le) (one_pos.trans_le (mass_one hc x))
  have h₂ : ∀ᶠ x in atInfinity, logDrift d 1 c x + a / 2 * logNoise d 1 c x ≤
      -(γ / 2) * growthControl d x := by
    filter_upwards [h] with x hx
    change logDrift d 1 c x + γ * growthControl d x ≤ -ε at hx
    have l := (le_abs_self _).trans ((h₁ x).trans
      (mul_le_mul_of_nonneg_left (noise_sum_le d x) hd'.le))
    have hG := zero_le_one.trans (growth_one d x)
    have hm : a * D ≤ γ := had
    linarith [mul_le_mul_of_nonneg_left l ha.le, mul_le_mul_of_nonneg_right hm hG]
  obtain ⟨A, hA, hu⟩ := power_drift hd hc ha h₂
  refine ⟨⟨c, a, a * γ / 2, max A (a ^ 2 * D * B), hc, ha, by positivity,
    le_max_of_le_left hA, fun x => (hu x).trans (by gcongr; exact le_max_left _ _), ?_⟩⟩
  intro x
  have hwp := one_pos.trans_le (weight_one hc ha x)
  have hG := one_pos.trans_le (growth_one d x)
  unfold power
  rw [(power_test d a (one_pos.trans_le (mass_one hc x))).2]
  calc
    _ ≤ (a * weight c a x) ^ 2 * (D * ∑ i, d.g i x ^ 2) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h₁ x)) (sq_nonneg _)
    _ = a ^ 2 * D * weight c a x * (weight c a x * ∑ i, d.g i x ^ 2) := by ring
    _ ≤ a ^ 2 * D * weight c a x * (B * growthControl d x) :=
      mul_le_mul_of_nonneg_left (hw x) (by positivity)
    _ = a ^ 2 * D * B * (weight c a x * growthControl d x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end WantedExt.Biology.StochasticRockPaperScissorsWanted
