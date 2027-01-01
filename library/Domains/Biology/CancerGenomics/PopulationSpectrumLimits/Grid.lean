/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Series

/-!
# Convergence at evenly spaced times

For positive lifetime rate and square integrable offspring of mean above one,
discounts above the growth rate almost surely exclude births by any fixed time
at sufficiently large depths. The weights at the growth rate supply the terminal
term in the centering identity. We control the errors on each fixed positive mesh.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {u : PMF ℕ} {a q r δ : ℝ}

/-- On paths with summable weights the sum of exponential age factors is
eventually below one, for each fixed time. -/
public theorem weight_eventually_small {ω : Noise} (h : Summable fun n ↦ weight a q n ω)
    (t : ℝ) : ∀ᶠ n in atTop, exp (q * t) * weight a q n ω < 1 :=
  (h.tendsto_atTop_zero.const_mul (exp (q * t))).eventually
    (gt_mem_nhds (by simp))

namespace Characteristic

variable (χ : Characteristic u)

/-- Total contribution defined by summing over depths, with the real series
convention on paths where the series fails to converge. -/
@[expose] public def total (a t : ℝ) (ω : Noise) : ℝ :=
  ∑' n, generation a χ.value n t ω

private theorem generation_zero (hq : 0 ≤ q) (n : ℕ) (t : ℝ) (ω : Noise)
    (h : exp (q * t) * weight a q n ω < 1) :
    generation a χ.value n t ω = 0 := by
  induction n generalizing t ω with
  | zero =>
    simp only [weight, generation, mul_zero, exp_zero, mul_one, exp_lt_one_iff] at h
    exact χ.before t (lt_of_not_ge fun ht ↦ h.not_ge (mul_nonneg hq ht)) ω
  | succ n ih =>
    rw [← generation_exp] at h
    simp only [generation, childSum] at h ⊢
    apply Finset.sum_eq_zero
    intro i hi
    apply ih
    rw [← generation_exp]
    refine lt_of_le_of_lt (Finset.single_le_sum (f := fun j ↦
      generation a (fun s _ ↦ exp (q * s)) n (t - lifetime a ω []) (below [j] ω))
      (fun j _ ↦ ?_) hi) h
    rw [generation_exp]
    exact mul_nonneg (exp_pos _).le (weight_nonneg ..)

/-- Summability of the birth weights at a nonnegative rate ensures summability
of the contributions at every fixed time, since only finitely many depths contribute. -/
public theorem summable_value (hq : 0 ≤ q) {ω : Noise}
    (h : Summable fun n ↦ weight a q n ω) (t : ℝ) :
    Summable fun n ↦ generation a χ.value n t ω := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (weight_eventually_small h t)
  exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦
    χ.generation_zero hq n t ω (hN _ (by simpa using hn))

private theorem error_identity (hq : 0 ≤ q) {ω : Noise} (t : ℝ)
    (h : Summable fun n ↦ weight a q n ω)
    (hw : Tendsto (fun n ↦ weight a r n ω) atTop (𝓝 (generationLimit a r ω)))
    (hs : Summable fun n ↦ generation a (χ.centered a r) n t ω) :
    χ.total a t ω - coefficient a r χ.profile * (exp (r * t) * generationLimit a r ω) =
      residual a r χ.profile t + ∑' n, generation a (χ.centered a r) n t ω := by
  have hl := ((χ.summable_value hq h t).hasSum.tendsto_sum_nat).sub
    ((hw.const_mul (exp (r * t))).const_mul (coefficient a r χ.profile))
  exact tendsto_nhds_unique (hl.congr' ((weight_eventually_small h t).mono fun n hn ↦
    χ.telescope a r hq n t ω hn)) (hs.hasSum.tendsto_sum_nat.const_add _)

private def majorant (a r t : ℝ) (ω : Noise) :=
  exp (-(r * t)) * (|residual a r χ.profile t| +
    ∑' n, ‖generation a (χ.centered a r) n t ω‖)

private theorem majorant_measurable (a r t : ℝ) : Measurable (χ.majorant a r t) :=
  measurable_const.mul (measurable_const.add (Measurable.tsum fun n ↦
    ((measurable_generation (χ.measurable_centered a r) a n).of_uncurry_left
      (x := t)).norm))

private theorem majorant_nonneg (a r t : ℝ) (ω : Noise) : 0 ≤ χ.majorant a r t ω :=
  mul_nonneg (exp_pos _).le (add_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _))

private theorem majorant_bound (ha : 0 < a) (hr : 0 < r)
    (hm : offspringMean u * a = a + r) (hq : r < q) (hqr : q < 2 * r)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → Integrable (χ.majorant a r t) (noiseLaw u) ∧
      (∫ ω, χ.majorant a r t ω ∂noiseLaw u) ≤ C * exp ((q / 2 - r) * t) ∧
      ∀ᵐ ω ∂noiseLaw u, Summable fun n ↦ generation a (χ.centered a r) n t ω := by
  have hmean : 1 < offspringMean u := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h ha.le]
  obtain ⟨hd, hd'⟩ := ratio_bounds ha hmean (q := q) (by unfold growthRate; linarith)
  obtain ⟨A, hA, h⟩ := χ.centered_generations ha hr hm (hr.trans hq).le hqr.le hk
  let b := ∫ ω, χ.bound ω ∂noiseLaw u
  let B := b + (a + r) * b / r
  refine ⟨B + √A / (1 - √(ratio a q u)), fun t ht ↦ ?_⟩
  let V (n : ℕ) := generation a (χ.centered a r) n t
  have hmV (n : ℕ) : Measurable (V n) :=
    (measurable_generation (χ.measurable_centered a r) a n).of_uncurry_left
  obtain ⟨hs, hle⟩ := sum_moment hA hd hd' (fun n ↦ (h n t).1) (fun n ↦ (h n t).2.2)
  obtain ⟨hs', hi, he⟩ := tree_series (F := fun n ω ↦ ‖V n ω‖) (fun n ↦ (hmV n).norm)
    (fun n ↦ ((h n t).1.integrable (by norm_num)).norm) (by simpa only [norm_norm] using hs)
  refine ⟨((integrable_const _).add hi).const_mul _, ?_, hs'.mono fun _ hx ↦
    summable_norm_iff.mp hx⟩
  unfold majorant
  rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const, probReal_univ,
    one_smul, he]
  have hb : |residual a r χ.profile t| ≤ B := abs_residual_le ha hr χ.abs_profile t
  have hb' : |residual a r χ.profile t| ≤ B * exp (q * t / 2) :=
    hb.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hb)
      (one_le_exp_iff.mpr (div_nonneg (mul_nonneg (hr.trans hq).le ht) (by norm_num))))
  refine (mul_le_mul_of_nonneg_left (add_le_add hb' hle) (exp_pos _).le).trans_eq ?_
  rw [show (q / 2 - r) * t = -(r * t) + q * t / 2 by ring, exp_add]
  ring

/-- For positive lifetime rate, offspring mean above one and square integrable
offspring count, on any fixed positive mesh the total discounted at the growth
rate converges almost surely to the coefficient times the generation limit. -/
public theorem grid_limit (ha : 0 < a) (hm : 1 < offspringMean u)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) (hδ : 0 < δ) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun n : ℕ ↦
      exp (-(growthRate a u * (n * δ))) * χ.total a (n * δ) ω) atTop
      (𝓝 (coefficient a (growthRate a u) χ.profile * generationLimit a (growthRate a u) ω)) := by
  let r := growthRate a u
  have hr : 0 < r := mul_pos ha (sub_pos.mpr hm)
  have he : offspringMean u * a = a + r := by unfold r growthRate; ring
  let q := 3 * r / 2
  have hq : r < q := by unfold q; linarith
  have hqr : q < 2 * r := by unfold q; linarith
  obtain ⟨C, hc⟩ := χ.majorant_bound ha hr he hq hqr hk
  have h (n : ℕ) := hc (n * δ) (by positivity)
  have hg := (summable_geometric_of_lt_one (exp_pos ((q / 2 - r) * δ)).le
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hδ))).mul_left C
  have hs : Summable fun n : ℕ ↦ ∫ ω, ‖χ.majorant a r (n * δ) ω‖ ∂noiseLaw u := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ hg
    intro n
    simp only [Real.norm_eq_abs, abs_of_nonneg (χ.majorant_nonneg ..)]
    rw [← exp_nat_mul, mul_left_comm]
    exact (h n).2.1
  have hs' := (tree_series (fun n : ℕ ↦ χ.majorant_measurable a r (n * δ))
    (fun n ↦ (h n).1) hs).1
  filter_upwards [hs', (generation_limit ha hr he hk).1, summable_weight ha hm hk hq,
    ae_all_iff.2 (fun n ↦ (h n).2.2)] with ω hω hw hsum hall
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω.tendsto_atTop_zero
    (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
  let t := n * δ
  have h₁ := χ.error_identity (hr.trans hq).le t hsum hw (hall n)
  have h₂ : exp (-(r * t)) * χ.total a t ω -
      coefficient a r χ.profile * generationLimit a r ω =
      exp (-(r * t)) * (residual a r χ.profile t +
        ∑' k, generation a (χ.centered a r) k t ω) := by
    rw [← h₁, exp_neg]
    field_simp
  change ‖exp (-(r * t)) * χ.total a t ω - coefficient a r χ.profile *
    generationLimit a r ω‖ ≤ χ.majorant a r t ω
  rw [h₂, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (le_of_eq (Real.norm_eq_abs _))
      (norm_tsum_le_tsum_norm (summable_norm_iff.mpr (hall n))))) (exp_pos _).le

end Characteristic

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
