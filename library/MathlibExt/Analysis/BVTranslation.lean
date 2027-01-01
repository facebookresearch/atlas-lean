/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Translation in the integral norm for functions of bounded variation

Averaging the variation along equally spaced partitions controls the effect of translation.
The partitions need only use points of approximate continuity.
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace MathlibExt

private lemma exceptional_density_le {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    volume.real ({z | a ≤ |f z - f x|} ∩ Ioo (x - r) (x + r)) / (2 * r) ≤
      (⨍ z in closedBall x r, ‖f z - f x‖) / a := by
  have hfin : volume (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hint : IntegrableOn (fun z ↦ ‖f z - f x‖) (closedBall x r) :=
    (hf.integrableOn.sub (integrableOn_const hfin)).norm
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun z ↦ norm_nonneg (f z - f x)) hint a
  rw [measureReal_restrict_apply' measurableSet_closedBall] at hmark
  have hle : volume.real ({z | a ≤ |f z - f x|} ∩ Ioo (x - r) (x + r)) ≤
      volume.real ({z | a ≤ ‖f z - f x‖} ∩ closedBall x r) := by
    simp only [Real.closedBall_eq_Icc, Real.norm_eq_abs]
    exact measureReal_mono (inter_subset_inter_right _ Ioo_subset_Icc_self)
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  rw [setAverage_eq, Real.volume_real_closedBall hr.le, smul_eq_mul, ← div_eq_inv_mul]
  rw [div_le_div_iff₀ (by positivity) ha, div_mul_cancel₀ _ (by positivity)]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hle ha.le).trans hmark

private lemma ae_exceptional_density_zero {f : ℝ → ℝ} (hf : Integrable f) :
    ∀ᵐ x : ℝ, ∀ a > 0, Tendsto
      (fun r ↦ volume.real ({z | a ≤ |f z - f x|} ∩ Ioo (x - r) (x + r)) / (2 * r))
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hf.locallyIntegrable 0] with x hx
  intro a ha
  have havg := hx (fun _ : ℝ ↦ x) id tendsto_id (by simp)
  apply squeeze_zero' _ _ (by simpa using havg.div_const a)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    positivity
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact exceptional_density_le hf x ha hr

private lemma variation_along_grid {f : ℝ → ℝ} {s : Set ℝ} {h x : ℝ} (hh : 0 < h)
    (hx : ∀ k : ℤ, x + k • h ∈ s) :
    ∑' k : ℤ, edist (f (x + (k + 1) • h)) (f (x + k • h)) ≤ eVariationOn f s := by
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro t
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  let a := t.min' ht
  let b := t.max' ht + 1
  have hsub : t ⊆ Finset.Ico a b := fun k hk ↦
    Finset.mem_Ico.mpr ⟨t.min'_le k hk, Int.lt_add_one_of_le (t.le_max' k hk)⟩
  refine (Finset.sum_mono_set _ hsub).trans ?_
  simp only [Int.Ico_eq_finset_map, Finset.sum_map]
  let u (n : ℕ) := x + (a + (n : ℤ)) • h
  have hu : Monotone u := by
    intro i j hij
    exact add_le_add (le_refl x) ((zsmul_left_strictMono hh).monotone
      (add_le_add (le_refl a) (by exact_mod_cast hij)))
  simpa [u, add_assoc] using eVariationOn.sum_le (f := f) (n := (b - a).toNat) hu
    (fun i ↦ hx (a + i))

private lemma lintegral_grid {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g) :
    ∫⁻ x, g x = ∫⁻ x in Ico 0 h, ∑' k : ℤ, g (x + k • h) := by
  let cell (k : ℤ) := Ico (k • h) ((k + 1) • h)
  have hdisj : Pairwise (Function.onFun Disjoint cell) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact disjoint_left.mpr fun _ hi hj ↦
      hi.2.not_ge (((zsmul_left_strictMono hh).monotone (Int.add_one_le_of_lt hlt)).trans hj.1)
  calc
    ∫⁻ x, g x = ∫⁻ x in ⋃ k, cell k, g x := by rw [iUnion_Ico_zsmul hh, setLIntegral_univ]
    _ = ∑' k, ∫⁻ x in cell k, g x := lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj g
    _ = ∑' k : ℤ, ∫⁻ x in Ico 0 h, g (x + k • h) := by
      apply tsum_congr
      intro k
      simpa [cell, image_add_const_Ico, add_smul, add_comm h] using
        ((measurePreserving_add_right volume (k • h)).setLIntegral_comp_emb
          (measurableEmbedding_addRight _) g (Ico 0 h)).symm
    _ = _ := (lintegral_tsum fun k ↦ (hg.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (k • h)).quasiMeasurePreserving).restrict).symm

private lemma integral_translate_pos {f : ℝ → ℝ} (hf : Integrable f) {s : Set ℝ}
    (hs : ∀ᵐ x : ℝ, x ∈ s) (hv : BoundedVariationOn f s) {h : ℝ} (hh : 0 < h) :
    ∫ x, |f (x + h) - f x| ≤ h * (eVariationOn f s).toReal := by
  have hshift : Integrable (fun x ↦ f (x + h)) :=
    ((measurePreserving_add_right volume h).integrable_comp_emb
      (measurableEmbedding_addRight h)).2 hf
  have hint : Integrable (fun x ↦ |f (x + h) - f x|) := (hshift.sub hf).abs
  have hgrid : ∀ᵐ x : ℝ, ∀ k : ℤ, x + k • h ∈ s := ae_all_iff.mpr fun k ↦
    (measurePreserving_add_right volume (k • h)).quasiMeasurePreserving.ae hs
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh.le ENNReal.toReal_nonneg)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
    lintegral_grid hh hint.aemeasurable.ennreal_ofReal, ENNReal.ofReal_mul hh.le,
    ENNReal.ofReal_toReal hv]
  calc
    _ ≤ ∫⁻ _ in Ico 0 h, eVariationOn f s := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hgrid] with x hx
      simpa only [edist_dist, Real.dist_eq, add_smul, one_smul, add_assoc] using
        variation_along_grid hh hx
    _ = _ := by simp [Real.volume_Ico, mul_comm]

/-- **An $L^1$ translation bound for functions of bounded variation on the line.**
Let $A$ consist of the points $x$ where, for each $a>0$, the fraction of $(x-r,x+r)$ on
which $|f(z)-f(x)|\ge a$ tends to zero as $r\downarrow0$. If $f$ is Lebesgue integrable on
$\mathbb R$ and has finite variation $V$ on $A$, then every real shift $h$ satisfies
$\int_{\mathbb R}|f(x+h)-f(x)|\,dx\le |h|V$.

Source: [H. Hanche-Olsen and H. Holden, *The Kolmogorov–Riesz compactness theorem*
(§6, Lemma 11, pp. 8–9 of the preprint)][hancheolsen2010kolmogorovriesz]. -/
public theorem integral_abs_sub_translate_le {f : ℝ → ℝ} (hf : Integrable f) :
    let A := {x : ℝ | ∀ a > 0, Tendsto
      (fun r ↦ volume.real ({z | a ≤ |f z - f x|} ∩ Ioo (x - r) (x + r)) / (2 * r))
      (𝓝[>] 0) (𝓝 0)}
    BoundedVariationOn f A → ∀ h : ℝ, ∫ x, |f (x + h) - f x| ≤ |h| * (eVariationOn f A).toReal := by
  intro A hv h
  have hA : ∀ᵐ x : ℝ, x ∈ A := ae_exceptional_density_zero hf
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have heq := integral_add_right_eq_self (μ := volume) (fun y ↦ |f (y + -h) - f y|) h
    rw [abs_of_neg hneg]
    refine Eq.trans_le ?_ (integral_translate_pos hf hA hv (neg_pos.mpr hneg))
    simpa only [add_neg_cancel_right, abs_sub_comm (f _) (f (_ + h))] using heq
  · simp
  · simpa only [abs_of_pos hpos] using integral_translate_pos hf hA hv hpos

end MathlibExt
