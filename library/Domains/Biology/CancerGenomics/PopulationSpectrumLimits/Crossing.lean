/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Tree

/-!
# First crossings with possible overshoot

On a path with locally finite births, a strictly positive limit of the
population discounted at positive rate gives two comparison times. The argument
uses the infimum of the crossing set and allows jumps of arbitrary size.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {a r L c : ℝ} {ω : Noise}

private def comparison (r c : ℝ) (N : ℕ) := log (N / c) / r

private theorem comparison_large (hr : 0 < r) (hc : 0 < c) :
    Tendsto (comparison r c) atTop atTop :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hc)).atTop_div_const hr

private theorem comparison_eq (hr : 0 < r) (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    exp (-(r * comparison r c N)) * N = c := by
  rw [comparison, mul_div_cancel₀ _ hr.ne', exp_neg, exp_log (by positivity)]
  field_simp

private theorem upper_crossing (hr : 0 < r)
    (hz : Tendsto (fun t ↦ exp (-(r * t)) * popSize a ω t) atTop (𝓝 L))
    (hc : 0 < c) (hc' : c < L) :
    ∀ᶠ N in atTop, comparison r c N ∈ {t | 0 ≤ t ∧ N ≤ popSize a ω t} := by
  have ht := comparison_large hr hc
  filter_upwards [ht.eventually (eventually_ge_atTop 0),
    (hz.comp ht).eventually (lt_mem_nhds hc'), eventually_gt_atTop 0] with N h₀ h hN
  refine ⟨h₀, Nat.cast_le (α := ℝ) |>.mp ?_⟩
  apply le_of_mul_le_mul_left _ (exp_pos (-(r * comparison r c N)))
  rw [comparison_eq hr hc hN]
  exact le_of_lt h

private theorem lower_crossing (hr : 0 < r) (hl : 0 < L) (hf : LocalBirths a ω)
    (hz : Tendsto (fun t ↦ exp (-(r * t)) * popSize a ω t) atTop (𝓝 L))
    (hc : L < c) : ∀ᶠ N in atTop, comparison r c N ≤ hittingTime a ω N := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds hc))
  let S := {v | IsBorn ω v ∧ birthTime a ω v ≤ T}
  filter_upwards [upper_crossing hr hz (half_pos hl) (half_lt_self hl),
    eventually_gt_atTop S.ncard] with N hn hN
  have hp : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hN
  refine le_csInf ⟨_, hn⟩ ?_
  rintro t ⟨_, ht⟩
  have hlate : T ≤ t := by
    by_contra! he
    exact hN.not_ge (ht.trans (Set.ncard_le_ncard
      (fun _ h ↦ ⟨h.1, h.2.1.trans he.le⟩) (hf T)))
  have h₁ : exp (-(r * t)) * N < c :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (exp_pos _).le).trans_lt (hT t hlate)
  rw [← comparison_eq hr (hl.trans hc) ((Nat.zero_le _).trans_lt hN)] at h₁
  have h₂ := exp_lt_exp.mp (lt_of_mul_lt_mul_right h₁ hp.le)
  exact le_of_lt (lt_of_mul_lt_mul_left (neg_lt_neg_iff.mp h₂) hr.le)

/-- On a path with locally finite births, positive rate `r` and strictly
positive limit `L` of the discounted population, crossing times tend to infinity
and the discounted thresholds tend to `L`. -/
public theorem crossing_limit (hr : 0 < r) (hl : 0 < L) (hf : LocalBirths a ω)
    (hz : Tendsto (fun t ↦ exp (-(r * t)) * popSize a ω t) atTop (𝓝 L)) :
    Tendsto (hittingTime a ω) atTop atTop ∧
    Tendsto (fun N : ℕ ↦ exp (-(r * hittingTime a ω N)) * N) atTop (𝓝 L) := by
  refine ⟨tendsto_atTop_mono' _ (lower_crossing hr hl hf hz (lt_add_one L))
    (comparison_large hr (by positivity)), tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    obtain ⟨c, hc, hc'⟩ := exists_between (max_lt hb hl)
    have hp := (le_max_right _ _).trans_lt hc
    filter_upwards [upper_crossing hr hz hp hc', eventually_gt_atTop 0] with N ht hN
    have he : hittingTime a ω N ≤ comparison r c N :=
      csInf_le ⟨0, fun _ h ↦ h.1⟩ ht
    refine ((le_max_left _ _).trans_lt hc).trans_le ?_
    calc
      c = exp (-(r * comparison r c N)) * N := (comparison_eq hr hp hN).symm
      _ ≤ _ := by gcongr
  · intro b hb
    obtain ⟨c, hc, hc'⟩ := exists_between hb
    filter_upwards [lower_crossing hr hl hf hz hc, eventually_gt_atTop 0] with N ht hN
    refine lt_of_le_of_lt ?_ hc'
    calc
      _ ≤ exp (-(r * comparison r c N)) * N := by gcongr
      _ = c := comparison_eq hr (hl.trans hc) hN

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
