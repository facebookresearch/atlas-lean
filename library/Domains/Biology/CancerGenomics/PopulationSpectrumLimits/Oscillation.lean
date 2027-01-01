/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Grid
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Backward oscillations of subtree contributions

For paths locally constant on the right, a supremum over rational shifts controls
all real shifts of the same size. It tends to zero away from a countable set of
ages, which suffices to make its discounted coefficient tend to zero.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

/-- The positive width `1 / (n + 1)` used for the observation mesh. -/
@[expose] public def width (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

namespace Characteristic

variable {u : PMF ℕ} (χ : Characteristic u)

/-- For almost every tree the characteristic stays equal to its current
value on some right neighborhood of every real age. -/
@[expose] public def RightStep : Prop :=
  ∀ᵐ ω ∂noiseLaw u, ∀ s, ∀ᶠ t in 𝓝[≥] s, χ.value t ω = χ.value s ω

private abbrev Shift (n : ℕ) := {v : ℚ // 0 ≤ (v : ℝ) ∧ (v : ℝ) ≤ width n}

private instance instShift (n : ℕ) : Nonempty (Shift n) :=
  ⟨⟨0, by simp only [Rat.cast_zero, le_refl, true_and, width]; positivity⟩⟩

private def variation (n : ℕ) (s : ℝ) (ω : Noise) :=
  ⨆ v : Shift n, |χ.value (s - (v.val : ℝ)) ω - χ.value s ω|

private theorem variation_le (s v : ℝ) (ω : Noise) :
    |χ.value (s - v) ω - χ.value s ω| ≤ 2 * χ.bound ω := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (χ.dominated _ _) (χ.dominated _ _))

private theorem shift_le (n : ℕ) (s : ℝ) (ω : Noise) (v : Shift n) :
    |χ.value (s - (v.val : ℝ)) ω - χ.value s ω| ≤ χ.variation n s ω :=
  le_ciSup (f := fun z : Shift n ↦ |χ.value (s - (z.val : ℝ)) ω - χ.value s ω|)
    ⟨2 * χ.bound ω, by rintro _ ⟨i, rfl⟩; exact χ.variation_le s i.val ω⟩ v

private theorem variation_nonneg (n : ℕ) (s : ℝ) (ω : Noise) : 0 ≤ χ.variation n s ω :=
  (abs_nonneg _).trans (χ.shift_le n s ω (Classical.arbitrary _))

/-- The supremum of absolute changes over rational backward shifts between zero
and the mesh width, with twice the original envelope. -/
public def oscillation (n : ℕ) : Characteristic u where
  value := χ.variation n
  bound ω := 2 * χ.bound ω
  measurable := by
    refine Measurable.iSup (f := fun v : Shift n ↦ fun p : ℝ × Noise ↦
      |χ.value (p.1 - (v.val : ℝ)) p.2 - χ.value p.1 p.2|) fun v ↦ ?_
    simp only [← Real.norm_eq_abs]
    exact ((χ.measurable.comp (show Measurable (fun p : ℝ × Noise ↦
      (p.1 - (v.val : ℝ), p.2)) by fun_prop)).sub χ.measurable).norm
  before := by
    intro s hs ω
    refine le_antisymm (ciSup_le fun v ↦ ?_) (χ.variation_nonneg n s ω)
    rw [χ.before _ (sub_neg_of_lt (hs.trans_le v.property.1)), χ.before s hs, sub_zero, abs_zero]
  dominated := by
    intro s ω
    rw [abs_of_nonneg (χ.variation_nonneg n s ω)]
    exact ciSup_le fun v ↦ χ.variation_le s v.val ω
  square := χ.square.const_mul _

/-- On a tree with a right-constant interval at every age, oscillation bounds
the absolute change from any real backward shift within the closed mesh interval. -/
public theorem le_oscillation {ω : Noise}
    (hω : ∀ s, ∀ᶠ t in 𝓝[≥] s, χ.value t ω = χ.value s ω)
    (n : ℕ) (s v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ width n) :
    |χ.value (s - v) ω - χ.value s ω| ≤ (χ.oscillation n).value s ω := by
  rcases hv.eq_or_lt with h | h
  · rw [← h, sub_zero, sub_self, abs_zero]
    exact χ.variation_nonneg n s ω
  obtain ⟨y, hy, he⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hω (s - v))
  change s - v < y at hy
  obtain ⟨z, hz, hz'⟩ := exists_rat_btwn (max_lt h (show s - y < v by linarith))
  have he' : χ.value (s - z) ω = χ.value (s - v) ω :=
    he ⟨by linarith, by linarith [le_max_right (0 : ℝ) (s - y)]⟩
  rw [← he']
  exact χ.shift_le n s ω ⟨z, (le_max_left _ _).trans hz.le, hz'.le.trans hv'⟩

private theorem locally_constant_ae {ω : Noise}
    (hω : ∀ s, ∀ᶠ t in 𝓝[≥] s, χ.value t ω = χ.value s ω) :
    ∀ᵐ s : ℝ, ∀ᶠ t in 𝓝 s, χ.value t ω = χ.value s ω := by
  have h (s : ℝ) : ∃ z : ℚ, s < z ∧ ∀ t ∈ Set.Ioo s (z : ℝ), χ.value t ω = χ.value s ω := by
    obtain ⟨y, hy, he⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hω s)
    obtain ⟨z, hz, hz'⟩ := exists_rat_btwn (Set.mem_Ioi.mp hy)
    exact ⟨z, hz, fun t ht ↦ he ⟨ht.1.le, ht.2.trans hz'⟩⟩
  choose z hz he using h
  let S := {s : ℝ | ¬ ∀ᶠ t in 𝓝 s, χ.value t ω = χ.value s ω}
  have aux {s t : ℝ} (ht : t ∈ S) (hlt : s < t) (heq : z s = z t) : False := by
    have hmem : t ∈ Set.Ioo s (z s : ℝ) := ⟨hlt, heq.symm ▸ hz t⟩
    apply ht
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
    exact (he s x hx).trans (he s t hmem).symm
  have hinj : Set.InjOn z S := by
    intro s hs t ht heq
    exact le_antisymm (le_of_not_gt fun hlt ↦ aux hs hlt heq.symm)
      (le_of_not_gt fun hlt ↦ aux ht hlt heq)
  exact ae_iff.mpr ((Set.countable_of_injective_of_countable_image hinj
    (Set.to_countable _)).measure_zero _)

private theorem variation_limit (hχ : χ.RightStep) :
    ∀ᵐ s : ℝ, ∀ᵐ ω ∂noiseLaw u, Tendsto (fun n ↦ (χ.oscillation n).value s ω) atTop (𝓝 0) := by
  rw [Measure.ae_ae_comm (measurableSet_tendsto (𝓝 (0 : ℝ))
    (fun n ↦ (χ.oscillation n).measurable))]
  filter_upwards [hχ] with ω hω
  filter_upwards [χ.locally_constant_ae hω] with s hs
  obtain ⟨x, y, ⟨hx, hy⟩, he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hw.eventually (gt_mem_nhds (sub_pos.mpr hx))] with n hn
  refine le_antisymm (χ.variation_nonneg n s ω) (ciSup_le fun v ↦ ?_)
  have hv : χ.value (s - v.val) ω = χ.value s ω :=
    he ⟨by linarith [v.property.2], by linarith [v.property.1]⟩
  rw [hv, sub_self, abs_zero]

/-- For a characteristic locally constant to the right at every age almost surely,
and any positive discount rate, the oscillation coefficients tend to zero for
any real lifetime parameter. -/
public theorem coefficient_oscillation (hχ : χ.RightStep) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ coefficient a r (χ.oscillation n).profile) atTop (𝓝 0) := by
  have hs : ∀ᵐ s : ℝ, Tendsto (fun n ↦ (χ.oscillation n).profile s) atTop (𝓝 0) := by
    filter_upwards [χ.variation_limit hχ] with s h
    have he := tendsto_integral_of_dominated_convergence
      (F := fun n ω ↦ (χ.oscillation n).value s ω) (f := fun _ ↦ (0 : ℝ))
      (fun ω ↦ 2 * χ.bound ω)
      (fun n ↦ (χ.oscillation n).measurable.of_uncurry_left.aestronglyMeasurable)
      ((χ.square.integrable (by norm_num)).const_mul 2)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (χ.oscillation n).dominated s ω) h
    simpa only [integral_zero, profile] using he
  let b := ∫ ω, 2 * χ.bound ω ∂noiseLaw u
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n s ↦ exp (-r * s) * (χ.oscillation n).profile s) (f := fun _ ↦ (0 : ℝ))
    (fun s ↦ exp (-r * s) * b)
    (fun n ↦ (Measurable.mul (by fun_prop)
      (χ.oscillation n).measurable_profile).aestronglyMeasurable)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_const b)
    (fun n ↦ ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left ((χ.oscillation n).abs_profile s) (exp_pos _).le)
    (by
      filter_upwards [ae_restrict_of_ae hs] with s h
      simpa only [mul_zero] using h.const_mul (exp (-r * s)))
  simpa only [integral_zero, mul_zero, coefficient] using ht.const_mul (a + r)

end Characteristic

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
