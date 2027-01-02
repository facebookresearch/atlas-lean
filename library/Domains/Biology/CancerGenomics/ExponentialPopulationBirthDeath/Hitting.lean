/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Counts
import Mathlib.Tactic

/-!
# Inverting a positive population limit

A bound by births rules out early crossings. An exponential lower curve
gives a witness to crossing the threshold and an exponential upper curve
bounds the entire crossing set from below. Taking the infimum requires
neither monotonicity nor knowledge of the size at the first crossing.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν r y z : ℝ} {ω : Noise}

private noncomputable def crossing (r z : ℝ) (n : ℕ) : ℝ := log (n / z) / r

private lemma crossing_tendsto (hr : 0 < r) (hz : 0 < z) :
    Tendsto (crossing r z) atTop atTop :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hz)).atTop_div_const hr

private lemma crossing_eq (hr : 0 < r) (hz : 0 < z) {n : ℕ} (hn : 0 < n) :
    exp (-(r * crossing r z n)) * n = z := by
  rw [crossing, mul_div_cancel₀ _ hr.ne', exp_neg, exp_log (by positivity)]
  field_simp

private lemma crossing_witness (hr : 0 < r) (hz : 0 < z) (hzy : z < y)
    (hl : Tendsto (fun t ↦ exp (-(r * t)) * popSize a ω t) atTop (𝓝 y)) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ crossing r z n ∧ n ≤ popSize a ω (crossing r z n) := by
  have hx := crossing_tendsto hr hz
  filter_upwards [eventually_gt_atTop (0 : ℕ), hx.eventually (eventually_ge_atTop 0),
    (hl.comp hx).eventually (lt_mem_nhds hzy)] with n hn ht he
  refine ⟨ht, Nat.cast_le (α := ℝ) |>.mp ?_⟩
  apply le_of_mul_le_mul_left _ (exp_pos (-(r * crossing r z n)))
  rw [crossing_eq hr hz hn]
  exact le_of_lt he

private lemma lower_crossing (hw : Regular a ν ω) (hr : 0 < r) (hy : 0 < y)
    (hyz : y < z) (hl : Tendsto (fun t ↦ exp (-(r * t)) * popSize a ω t) atTop (𝓝 y)) :
    ∀ᶠ n : ℕ in atTop, crossing r z n ≤ hittingTime a ω n := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hyz))
  let B := {c | IsBorn ω c ∧ birthTime a ω c ≤ T}
  filter_upwards [eventually_gt_atTop B.ncard,
    crossing_witness hr (half_pos hy) (half_lt_self hy) hl] with n hn he
  refine le_csInf ⟨_, he⟩ ?_
  rintro t ⟨_, hnt⟩
  have ht : T ≤ t := by
    by_contra! h
    have hle : popSize a ω t ≤ B.ncard :=
      Set.ncard_le_ncard (fun _ hc ↦ ⟨hc.1, hc.2.1.trans h.le⟩) (hw.births T)
    exact hn.not_ge (hnt.trans hle)
  have hn' : 0 < n := Nat.zero_le _ |>.trans_lt hn
  have hp : exp (-(r * t)) * n ≤ exp (-(r * crossing r z n)) * n := by
    rw [crossing_eq hr (hy.trans hyz) hn']
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnt) (exp_pos _).le).trans
      (le_of_lt (hT t ht))
  have hle := exp_le_exp.mp (le_of_mul_le_mul_right hp (by positivity))
  exact le_of_mul_le_mul_left (neg_le_neg_iff.mp hle) hr

private lemma upper_crossing (hr : 0 < r) (hz : 0 < z) (hzy : z < y)
    (hl : Tendsto (fun t ↦ exp (-(r * t)) * popSize a ω t) atTop (𝓝 y)) :
    ∀ᶠ n : ℕ in atTop, hittingTime a ω n ≤ crossing r z n := by
  filter_upwards [crossing_witness hr hz hzy hl] with n he
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ he

/-- On any regular tree where the population discounted at rate `r > 0`
converges to `y > 0`, the size hitting times diverge and the thresholds
discounted at the hitting times also tend to `y`. -/
public theorem hitting_scale (hw : Regular a ν ω) (hr : 0 < r) (hy : 0 < y)
    (hl : Tendsto (fun t ↦ exp (-(r * t)) * popSize a ω t) atTop (𝓝 y)) :
    Tendsto (hittingTime a ω) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ exp (-(r * hittingTime a ω n)) * n) atTop (𝓝 y) := by
  refine ⟨tendsto_atTop_mono' _ (lower_crossing hw hr hy (lt_add_one y) hl)
    (crossing_tendsto hr (by positivity)), tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨z, h, hzy⟩ := exists_between (max_lt hx hy)
    obtain ⟨hxz, hz⟩ := max_lt_iff.mp h
    filter_upwards [eventually_gt_atTop (0 : ℕ), upper_crossing hr hz hzy hl] with n hn he
    apply hxz.trans_le
    rw [← crossing_eq hr hz hn]
    gcongr
  · intro x hx
    obtain ⟨z, hyz, hzx⟩ := exists_between hx
    filter_upwards [eventually_gt_atTop (0 : ℕ), lower_crossing hw hr hy hyz hl] with n hn he
    apply lt_of_le_of_lt _ hzx
    rw [← crossing_eq hr (hy.trans hyz) hn]
    gcongr

/-- On a regular tree with positive limiting discounted population at a
positive rate, dividing another count at the hitting times by the threshold
cancels the common population factor in its real-time limit. -/
public theorem hitting_ratio (hw : Regular a ν ω) (hr : 0 < r) (hy : 0 < y)
    (hl : Tendsto (fun t ↦ exp (-(r * t)) * popSize a ω t) atTop (𝓝 y))
    {A : ℝ → ℝ} {c : ℝ} (hA : Tendsto (fun t ↦ exp (-(r * t)) * A t) atTop (𝓝 (c * y))) :
    Tendsto (fun n : ℕ ↦ A (hittingTime a ω n) / n) atTop (𝓝 c) := by
  obtain ⟨ht, hs⟩ := hitting_scale hw hr hy hl
  have he := (hA.comp ht).div hs hy.ne'
  rw [mul_div_cancel_right₀ _ hy.ne'] at he
  exact he.congr' (Eventually.of_forall fun n ↦ mul_div_mul_left _ _ (exp_pos _).ne')

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
