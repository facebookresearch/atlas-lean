/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Oscillation

/-!
# From grid convergence to convergence in real time

Round the observation time up, so the oscillation at the grid point includes
events since the observation, even contributions of newly born individuals.
Intersect the almost sure assertions only over countable families.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

private theorem round_error {r t z δ x y o : ℝ} (hr : 0 < r) (ht : t ≤ z)
    (hz : z - t ≤ δ) (ho : |x - y| ≤ o) (L : ℝ) :
    |exp (-(r * t)) * x - L| ≤
      exp (r * δ) * (exp (-(r * z)) * o + |exp (-(r * z)) * y - L|) +
        (exp (r * δ) - 1) * |L| := by
  let E := exp (r * (z - t))
  have h₁ : 1 ≤ E := one_le_exp_iff.mpr (mul_nonneg hr.le (sub_nonneg.mpr ht))
  have h₂ : E ≤ exp (r * δ) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hr.le)
  have he : exp (-(r * t)) = E * exp (-(r * z)) := by
    unfold E
    rw [← exp_add]
    congr 1
    ring
  rw [he, show E * exp (-(r * z)) * x - L =
    E * (exp (-(r * z)) * (x - y) + (exp (-(r * z)) * y - L)) + (E - 1) * L by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (one_pos.trans_le h₁)]
    refine mul_le_mul h₂ ((abs_add_le _ _).trans (add_le_add ?_ le_rfl))
      (abs_nonneg _) (exp_pos _).le
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left ho (exp_pos _).le
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private theorem interpolate {r L : ℝ} (hr : 0 < r) {X : ℝ → ℝ}
    {O : ℕ → ℝ → ℝ} {C : ℕ → ℝ}
    (hx : ∀ n, Tendsto (fun k : ℕ ↦ exp (-(r * (k * width n))) * X (k * width n))
      atTop (𝓝 L))
    (ho : ∀ n, Tendsto (fun k : ℕ ↦ exp (-(r * (k * width n))) * O n (k * width n))
      atTop (𝓝 (C n)))
    (hc : Tendsto C atTop (𝓝 0))
    (hle : ∀ n t z, t ≤ z → z - t ≤ width n → |X t - X z| ≤ O n z) :
    Tendsto (fun t ↦ exp (-(r * t)) * X t) atTop (𝓝 L) := by
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun n ↦ exp (r * width n)) atTop (𝓝 1) := by
    simpa using (hw.const_mul r).rexp
  have hlim : Tendsto (fun n ↦ exp (r * width n) * (C n + |L - L|) +
      (exp (r * width n) - 1) * |L|) atTop (𝓝 0) := by
    simpa using (he.mul (hc.add_const |L - L|)).add ((he.sub_const 1).mul_const |L|)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hf := (((ho n).add ((hx n).sub_const L).abs).const_mul (exp (r * width n))).add_const
    ((exp (r * width n) - 1) * |L|)
  have hd : 0 < width n := by unfold width; positivity
  have hi : Tendsto (fun t : ℝ ↦ ⌈t / width n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_div_const hd)
  filter_upwards [(hf.comp hi).eventually (gt_mem_nhds hn), eventually_ge_atTop 0] with t ht h₀
  let z := (⌈t / width n⌉₊ : ℝ) * width n
  have h₁ : t ≤ z := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have h₂ : z - t ≤ width n := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg h₀ hd.le)) hd
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at h
    unfold z
    linarith
  rw [Real.dist_eq]
  exact (round_error hr h₁ h₂ (hle n t z h₁ h₂) L).trans_lt ht

variable {u : PMF ℕ} {a q : ℝ}

/-- Any almost sure property of the full tree holds simultaneously in the
subtrees at all potential addresses, by `below_preserves` and countability. -/
public theorem all_subtrees {P : Noise → Prop} (h : ∀ᵐ ω ∂noiseLaw u, P ω) :
    ∀ᵐ ω ∂noiseLaw u, ∀ v, P (below v ω) :=
  ae_all_iff.2 fun v ↦ (below_preserves u v).quasiMeasurePreserving.ae h

namespace Characteristic

variable (χ : Characteristic u)

private theorem total_change {ω : Noise} (hq : 0 ≤ q)
    (hs : Summable fun n ↦ weight a q n ω)
    (h : ∀ v s, ∀ᶠ t in 𝓝[≥] s, χ.value t (below v ω) = χ.value s (below v ω))
    (n : ℕ) (t z : ℝ) (ht : t ≤ z) (hz : z - t ≤ width n) :
    |χ.total a t ω - χ.total a z ω| ≤ (χ.oscillation n).total a z ω := by
  have aux (k : ℕ) (w : Noise)
      (hw : ∀ v s, ∀ᶠ t in 𝓝[≥] s, χ.value t (below v w) = χ.value s (below v w))
      (x y : ℝ) (h₁ : x ≤ y) (h₂ : y - x ≤ width n) :
      |generation a χ.value k x w - generation a χ.value k y w| ≤
        generation a (χ.oscillation n).value k y w := by
    induction k generalizing w x y with
    | zero =>
      have he := χ.le_oscillation (hw []) n y (y - x) (sub_nonneg.mpr h₁) h₂
      simpa [generation, show below [] w = w by funext d; simp [below]] using he
    | succ k ih =>
      simp only [generation, childSum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      apply ih _ _ _ _ (by linarith) (by linarith)
      intro v
      rw [show below v (below [i] w) = below (v ++ [i]) w by funext d; simp [below]]
      exact hw _
  have ht' := χ.summable_value hq hs t
  have hz' := χ.summable_value hq hs z
  unfold total
  rw [← ht'.tsum_sub hz', ← Real.norm_eq_abs]
  have hi := summable_norm_iff.mpr (ht'.sub hz')
  exact (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum
    (fun k ↦ by rw [Real.norm_eq_abs]; exact aux k ω h t z ht hz)
    ((χ.oscillation n).summable_value hq hs z))

/-- With positive lifetime rate, mean above one and square integrable offspring,
a characteristic locally constant on the right at every age almost surely has
discounted total converging almost surely through real times to its coefficient
times the generation limit. -/
public theorem real_limit (ha : 0 < a) (hm : 1 < offspringMean u)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) (hχ : χ.RightStep) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun t ↦ exp (-(growthRate a u * t)) * χ.total a t ω) atTop
      (𝓝 (coefficient a (growthRate a u) χ.profile * generationLimit a (growthRate a u) ω)) := by
  have hr : 0 < growthRate a u := mul_pos ha (sub_pos.mpr hm)
  have hw (n : ℕ) : 0 < width n := by unfold width; positivity
  filter_upwards [ae_all_iff.2 (fun n ↦ χ.grid_limit ha hm hk (hw n)),
    ae_all_iff.2 (fun n ↦ (χ.oscillation n).grid_limit ha hm hk (hw n)),
    summable_weight ha hm hk (show growthRate a u < 2 * growthRate a u by linarith),
    all_subtrees hχ] with ω hx ho hs h
  have hc := (χ.coefficient_oscillation hχ a hr).mul_const (generationLimit a (growthRate a u) ω)
  rw [zero_mul] at hc
  exact interpolate (X := fun t ↦ χ.total a t ω) (O := fun n t ↦ (χ.oscillation n).total a t ω)
    hr hx ho hc (χ.total_change (by positivity) hs h)

end Characteristic

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
