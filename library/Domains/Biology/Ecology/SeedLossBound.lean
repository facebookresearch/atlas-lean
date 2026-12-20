/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.SeedLoss
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Perimeter bounds on seed loss from a habitat patch

A displacement `v` changes patch membership only along segments that meet the boundary. Sweeping
a set of diameter `d` along such a segment costs at most `d * (d + ‖v‖)` in area. Passing to fine
Hausdorff covers bounds the symmetric difference by `‖v‖ * L`; exactly half of it is loss.

For radial dispersal, apply the sweep estimate locally to smooth approximations of the patch
indicator. Their integrated gradient norms are bounded by the boundary length in the limit.
Averaging the absolute directional derivative contributes `2 / π`, the angular mean of `|sin|`.
The proof does not require a parametrization of the boundary or a boundary normal.

## References

* [B. Hafner and K. Meyer, *Bounding Seed Loss from Isolated Habitat Patches*
  (Theorem 7)][hafner2024seedloss].
* [B. Hafner and K. Meyer, *Bounding seed loss from isolated habitat patches*
  (arXiv v1, Theorem 7)][hafner2024seedlossv1].
-/

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology symmDiff
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

open Domains.Biology.Ecology.SeedLoss

namespace WantedExt.Biology.SeedLossWanted

-- Starting points of segments in direction `v` that meet `S`.
private def sweep (S : Set (Rn 2)) (v : Rn 2) : Set (Rn 2) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ S}

private lemma crossing {H : Set (Rn 2)} (x v : Rn 2) (hin : x ∈ H) (hout : x + v ∉ H) :
    x ∈ sweep (frontier H) v := by
  let g (t : unitInterval) := x + (t : ℝ) • v
  have hg : Continuous g := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have h0 : (0 : unitInterval) ∈ g ⁻¹' H := by simpa [g] using hin
  have h1 : (1 : unitInterval) ∉ g ⁻¹' H := by simpa [g] using hout
  have hne : g ⁻¹' H ≠ univ := fun h => h1 (h ▸ mem_univ _)
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨⟨0, h0⟩, hne⟩
  exact ⟨t, t.2, hg.frontier_preimage_subset H ht⟩

private lemma exists_coord_bound {S : Set (Rn 2)} (hS : S.Nonempty) {d : ℝ} {q : Rn 2 → ℝ}
    (hq : ∀ x ∈ S, ∀ y ∈ S, q x - q y ≤ d) : ∃ a, ∀ x ∈ S, q x ∈ Icc a (a + d) := by
  obtain ⟨x₀, hx₀⟩ := hS
  refine ⟨sInf (q '' S), fun x hx => ⟨csInf_le ?_ ⟨x, hx, rfl⟩, ?_⟩⟩
  · exact ⟨q x₀ - d, fun _ ⟨y, hy, eq⟩ => eq ▸ sub_le_comm.mp (hq x₀ hx₀ y hy)⟩
  · rw [← sub_le_iff_le_add]
    exact le_csInf ⟨q x₀, ⟨x₀, hx₀, rfl⟩⟩ fun _ ⟨y, hy, eq⟩ => eq ▸ sub_le_comm.mp (hq x hx y hy)

-- Align the first coordinate with the displacement. Only that side of the box grows.
private lemma sweep_box {S : Set (Rn 2)} (hS : S.Nonempty) (hb : ediam S ≠ ∞) (v : Rn 2) :
    volume (sweep S v) ≤ (‖v‖ₑ + ediam S) * ediam S := by
  let w : Rn 2 := EuclideanSpace.single 0 ‖v‖
  let R := (ℝ ∙ (v - w))ᗮ.reflection
  have hR : R v = w := Submodule.reflection_sub (by simp [w])
  let q (x : Rn 2) : Fin 2 → ℝ := WithLp.ofLp (R x)
  have hpres : MeasurePreserving q := (PiLp.volume_preserving_ofLp _).comp R.measurePreserving
  have bounds (i : Fin 2) : ∃ a, ∀ x ∈ S, q x i ∈ Icc a (a + diam S) := by
    apply exists_coord_bound hS
    intro x hx y hy
    calc q x i - q y i ≤ dist (R x i) (R y i) := le_abs_self _
      _ ≤ dist (R x) (R y) := PiLp.dist_apply_le ..
      _ = dist x y := R.dist_map ..
      _ ≤ diam S := dist_le_diam_of_mem' hb hx hy
  choose a ha using bounds
  let l : Fin 2 → ℝ := ![a 0 - ‖v‖, a 1]
  let u : Fin 2 → ℝ := fun i => a i + diam S
  have sub : sweep S v ⊆ q ⁻¹' Icc l u := by
    rintro x ⟨t, ht, hxt⟩
    have hh (i : Fin 2) := ha i _ hxt
    have hx (i : Fin 2) : q (x + t • v) i = q x i + t * w i := by
      simp [q, map_add, map_smul, hR]
    have h0 : q x 0 + t * ‖v‖ ∈ Icc (a 0) (a 0 + diam S) := by
      simpa [hx, w] using hh 0
    have h1 : q x 1 ∈ Icc (a 1) (a 1 + diam S) := by
      simpa [hx, w] using hh 1
    simp only [mem_Icc] at h0 h1
    have htv : 0 ≤ t * ‖v‖ := mul_nonneg ht.1 (norm_nonneg _)
    have ht' : t * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
    constructor <;> intro i <;> fin_cases i <;> simp [l, u] <;> grind
  calc volume (sweep S v) ≤ volume (q ⁻¹' Icc l u) := measure_mono sub
    _ = volume (Icc l u) := hpres.measure_preimage measurableSet_Icc.nullMeasurableSet
    _ = _ := by
      rw [Real.volume_Icc_pi, Fin.prod_univ_two]
      simp [u, l, add_sub_sub_cancel, ENNReal.ofReal_add, norm_nonneg,
        Metric.diam, ENNReal.ofReal_toReal hb, ← ofReal_norm, add_comm]

-- Apply the box estimate to a Hausdorff cover and send its mesh to zero.
private lemma sweep_le {S : Set (Rn 2)} (hfin : μH[1] S ≠ ∞) (v : Rn 2) :
    volume (sweep S v) ≤ ‖v‖ₑ * μH[1] S := by
  have bound (r : ℝ≥0∞) (h0 : 0 < r) (hr : r ≠ ∞) :
      volume (sweep S v) ≤ (‖v‖ₑ + r) * μH[1] S := by
    let C := ‖v‖ₑ + r
    have hC : C ≠ 0 := (h0.trans_le (le_add_self : r ≤ ‖v‖ₑ + r)).ne'
    have hC' : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, hr⟩
    change _ ≤ C * _
    rw [hausdorffMeasure_apply, ENNReal.mul_iSup]
    apply le_iSup_of_le r
    rw [ENNReal.mul_iSup]
    apply le_iSup_of_le h0
    simp only [ENNReal.mul_iInf_of_ne hC hC', le_iInf_iff, ENNReal.rpow_one]
    intro T hcover hdiam
    calc volume (sweep S v) ≤ volume (⋃ i, sweep (T i) v) := by
           apply measure_mono
           rintro x ⟨t, ht, hx⟩
           obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
           exact mem_iUnion.mpr ⟨i, t, ht, hi⟩
      _ ≤ ∑' i, volume (sweep (T i) v) := measure_iUnion_le _
      _ ≤ ∑' i, C * ⨆ _ : (T i).Nonempty, ediam (T i) := by
           apply tsum_le_tsum
           intro i
           rcases eq_empty_or_nonempty (T i) with he | hs
           · simp [he, sweep]
           · simpa [hs] using (sweep_box hs (ne_top_of_le_ne_top hr (hdiam i)) v).trans
               (by dsimp [C]; gcongr; exact hdiam i)
      _ = _ := ENNReal.tsum_mul_left
  let r (n : ℕ) : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hr : Tendsto r atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero.comp
    (tendsto_add_atTop_nat 1)
  have ht := ENNReal.Tendsto.mul_const (tendsto_const_nhds.add hr) (b := μH[1] S)
    (a := ‖v‖ₑ + 0) (Or.inr hfin)
  rw [add_zero] at ht
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n =>
    bound (r n) (by simp [r]) (by simp [r])

private abbrev shifted (H : Set (Rn 2)) (v : Rn 2) := (· + v) ⁻¹' H

-- For a fixed displacement, loss counts the area of a one-sided difference.
private lemma seedLoss_eq (H : Set (Rn 2)) (hH : MeasurableSet H) (hfin : volume H < ∞)
    (A : ℝ) (f : Rn 2 → ℝ) (hf : Integrable f volume) :
    seedLossProb H A f = (1 / A) * ∫ v, volume.real (H \ shifted H v) * f v := by
  classical
  have : IsFiniteMeasure (volume.restrict H) := isFiniteMeasure_restrict.mpr hfin.ne
  let g (x v : Rn 2) := {p : Rn 2 × Rn 2 | p.1 + p.2 ∉ H}.indicator (fun p => f p.2) (x, v)
  have hset : MeasurableSet {p : Rn 2 × Rn 2 | p.1 + p.2 ∉ H} :=
    (measurable_fst.add measurable_snd) hH.compl
  have hg : Integrable (Function.uncurry g) ((volume.restrict H).prod volume) :=
    (hf.comp_snd _).indicator hset
  unfold seedLossProb
  congr 1
  calc
    _ = ∫ x in H, ∫ v, g x v := by
      apply setIntegral_congr_fun hH
      intro x _
      dsimp only
      rw [← integral_indicator hH.compl, ← integral_add_right_eq_self _ x]
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : x + v ∈ H <;> simp [g, Set.indicator, hv, add_comm v x]
    _ = ∫ v, ∫ x in H, g x v := integral_integral_swap hg
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      have heq : (g · v) = (shifted H v)ᶜ.indicator (fun _ => f v) := by
        funext x
        rfl
      have hm : MeasurableSet (shifted H v)ᶜ := ((measurable_id.add_const v) hH).compl
      rw [heq]
      calc
        _ = (volume.restrict H).real (shifted H v)ᶜ • f v := integral_indicator_const _ hm
        _ = _ := by rw [measureReal_restrict_apply hm]; simp [sdiff_eq, inter_comm]

private lemma crossing_subset (H : Set (Rn 2)) (v : Rn 2) :
    H ∆ shifted H v ⊆ sweep (frontier H) v := by
  rintro x (⟨hx, hxv⟩ | ⟨hxv, hx⟩)
  · exact crossing x v hx hxv
  · simpa using (crossing (H := Hᶜ) x v hx (by simpa using hxv))

-- Translation preserves area, so the incoming and outgoing parts have equal area.
private lemma symmDiff_area {H : Set (Rn 2)} (hH : MeasurableSet H) (hA : volume H < ∞)
    (v : Rn 2) : volume (H ∆ shifted H v) = 2 * volume (H \ shifted H v) := by
  have hm : MeasurableSet (shifted H v) := (measurable_id.add_const v) hH
  have heq := (measurePreserving_add_right volume v).measure_preimage hH.nullMeasurableSet
  rw [measure_symmDiff_eq hH.nullMeasurableSet hm.nullMeasurableSet,
    ← measure_sdiff_symm hH.nullMeasurableSet hm.nullMeasurableSet heq.symm
      (ne_top_of_le_ne_top hA.ne (measure_mono inter_subset_left)), two_mul]

private lemma translated_loss_le {H : Set (Rn 2)} (hH : MeasurableSet H) (hA : volume H < ∞)
    (hL : μH[1] (frontier H) < ∞) (v : Rn 2) :
    volume.real (H \ shifted H v) ≤ ‖v‖ * (μH[1] (frontier H)).toReal / 2 := by
  have h := (measure_mono (crossing_subset H v)).trans (sweep_le hL.ne v)
  rw [symmDiff_area hH hA v, two_mul] at h
  have hd := ne_top_of_le_ne_top hA.ne (measure_mono (sdiff_subset (t := shifted H v)))
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hL.ne) h
  rw [ENNReal.toReal_add hd hd, ENNReal.toReal_mul, toReal_eNorm] at hr
  dsimp only [measureReal_def]
  linarith

private lemma general_seed_loss {H : Set (Rn 2)} (hH : MeasurableSet H) (hA : volume H < ∞)
    {A : ℝ} (hApos : 0 < A) (hL : μH[1] (frontier H) < ∞) {f : Rn 2 → ℝ}
    (hf : IsDispersalDensity f) (hμ : Integrable (fun x => ‖x‖ * f x) volume) :
    seedLossProb H A f ≤ meanDispersalDist f * (μH[1] (frontier H)).toReal / (2 * A) := by
  let L := (μH[1] (frontier H)).toReal
  have hb : ∀ v, volume.real (H \ shifted H v) * f v ≤ (‖v‖ * f v) * (L / 2) := by
    intro v
    convert mul_le_mul_of_nonneg_right (translated_loss_le hH hA hL v) (hf.1 v) using 1
    ring
  rw [seedLoss_eq H hH hA A f hf.2.2.1]
  calc _ ≤ (1 / A) * ∫ v, (‖v‖ * f v) * (L / 2) := by
             apply mul_le_mul_of_nonneg_left _ (by positivity)
             exact integral_mono_of_nonneg (.of_forall fun v => mul_nonneg
               measureReal_nonneg (hf.1 v)) (hμ.mul_const _) (.of_forall hb)
    _ = _ := by rw [integral_mul_const]; unfold meanDispersalDist; dsimp [L]; ring

open Real
open scoped RealInnerProductSpace Convolution
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (IsRadial)

private lemma angular_integral : (∫ t in Ioo (-π) π, |sin t|) = 4 := by
  have hi := (Real.continuous_sin.abs.intervalIntegrable (μ := volume))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hi ..) (hi ..)]
  have hpos : (∫ x in (0 : ℝ)..π, |sin x|) = ∫ x in (0 : ℝ)..π, sin x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pi_pos.le]
    exact fun _ hx => abs_of_nonneg (sin_nonneg_of_mem_Icc hx)
  have hneg : (∫ x in (-π)..(0 : ℝ), |sin x|) = ∫ x in (0 : ℝ)..π, |sin x| := by
    simpa using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
      (fun t : ℝ => |sin t|)).symm
  rw [hneg, hpos, integral_sin]
  norm_num

private lemma complex_radial (f : ℂ → ℝ) (hrad : ∀ z w, ‖z‖ = ‖w‖ → f z = f w) :
    (∫ z : ℂ, |z.im| * f z) = 2 / π * ∫ z : ℂ, ‖z‖ * f z := by
  let g (r : ℝ) := r * (r * f (r : ℂ))
  let Ω := Complex.polarCoord.target
  have hn (p : ℝ × ℝ) (hp : p ∈ Ω) : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos (show 0 < p.1 from hp.1)]
  have hf (p : ℝ × ℝ) (hp : p ∈ Ω) : f (Complex.polarCoord.symm p) = f (p.1 : ℂ) :=
    hrad _ _ (by
      rw [hn p hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < p.1 from hp.1)])
  have him : (∫ z : ℂ, |z.im| * f z) = (∫ r in Ioi 0, g r) * 4 := by
    rw [← Complex.integral_comp_polarCoord_symm, ← angular_integral, ← setIntegral_prod_mul]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    change p.1 • _ = _
    rw [hf p hp]
    simp [Complex.sin_ofReal_re, abs_mul, abs_of_pos (show 0 < p.1 from hp.1), g]
    ring
  have hnorm : (∫ z : ℂ, ‖z‖ * f z) = (∫ r in Ioi 0, g r) * (2 * π) := by
    rw [← Complex.integral_comp_polarCoord_symm]
    have hc : 2 * π = ∫ _ in Ioo (-π) π, (1 : ℝ) := by
      simp [Real.volume_real_Ioo_of_le (by linarith [pi_pos] : -π ≤ π)]; ring
    rw [hc, ← setIntegral_prod_mul]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    change p.1 • (‖Complex.polarCoord.symm p‖ * f _) = _
    rw [hf p hp, hn p hp]
    simp [g]
  rw [him, hnorm]
  field_simp
  ring

-- Rotate the representing vector of the functional onto the imaginary axis.
private lemma radial_projection {f : Rn 2 → ℝ} (hf : IsRadial f) (D : Rn 2 →L[ℝ] ℝ) :
    (∫ v, |D v| * f v) = (2 / π * meanDispersalDist f) * ‖D‖ := by
  let n := (InnerProductSpace.toDual ℝ (Rn 2)).symm D
  let w : Rn 2 := EuclideanSpace.single 1 ‖D‖
  let R := (ℝ ∙ (n - w))ᗮ.reflection
  have hR : R n = w := Submodule.reflection_sub (by simp [n, w])
  let e := Complex.orthonormalBasisOneI.repr.trans R.symm
  have hd (z : ℂ) : D (e z) = ‖D‖ * z.im := by
    change D (R.symm (Complex.orthonormalBasisOneI.repr z)) = _
    rw [← InnerProductSpace.toDual_symm_apply, ← R.inner_map_map,
      show R ((InnerProductSpace.toDual ℝ (Rn 2)).symm D) = w from hR, R.apply_symm_apply,
      EuclideanSpace.inner_single_left]
    simp [Complex.orthonormalBasisOneI_repr_apply, mul_comm]
  have hrad (z t : ℂ) (h : ‖z‖ = ‖t‖) : f (e z) = f (e t) := hf _ _ (by simpa using h)
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (fun v => |D v| * f v)]
  simp_rw [hd, abs_mul, abs_of_nonneg (norm_nonneg D), mul_assoc, integral_const_mul,
    complex_radial _ hrad]
  unfold meanDispersalDist
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (fun v => ‖v‖ * f v)]
  simp only [e.norm_map]
  ring

private noncomputable abbrev chi (H : Set (Rn 2)) := H.indicator (fun _ => (1 : ℝ))

private noncomputable abbrev smoothed (H : Set (Rn 2)) (b : ContDiffBump (0 : Rn 2)) :=
  b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] chi H

private lemma smoothed_contDiff {H : Set (Rn 2)} (hH : MeasurableSet H) (hA : volume H < ∞)
    (b : ContDiffBump (0 : Rn 2)) : ContDiff ℝ 1 (smoothed H b) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
    (((integrableOn_const hA.ne).integrable_indicator hH).locallyIntegrable)

private lemma smoothed_anchor (H : Set (Rn 2)) (b : ContDiffBump (0 : Rn 2)) (x v : Rn 2) :
    smoothed H b (x + v) = ∫ y, (shifted H v).indicator (fun z => b.normed volume (x - z)) y := by
  classical
  rw [smoothed, convolution_def, ← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  filter_upwards with y
  have h : x + v - (x - y) = y + v := by abel
  by_cases hy : y + v ∈ H <;>
    simp [ContinuousLinearMap.lsmul_apply, h, chi, shifted, Set.indicator, hy]

-- Localize the sweep to the boundary visible from the support of the bump.
private lemma smoothed_gradient {H : Set (Rn 2)} (hm : MeasurableSet H)
    (hL : μH[1] (frontier H) < ∞) (b : ContDiffBump (0 : Rn 2)) {R : ℝ} (hR : b.rOut < R)
    (x : Rn 2) : ‖fderiv ℝ (smoothed H b) x‖ ≤
      (1 / volume.real (closedBall 0 b.rIn : Set (Rn 2))) *
        (μH[1] (frontier H ∩ closedBall x R)).toReal := by
  let K := 1 / volume.real (closedBall 0 b.rIn : Set (Rn 2))
  let S := frontier H ∩ closedBall x R
  have hS : μH[1] S ≠ ∞ := ne_top_of_le_ne_top hL.ne (measure_mono inter_subset_left)
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hR)] with z hz
  let v := z - x
  have hv : ‖v‖ < R - b.rOut := hz
  have hz' : x + v = z := by simp [v]
  let E := ball x b.rOut ∩ (H ∆ shifted H v)
  have hshift : MeasurableSet (shifted H v) := (measurable_id.add_const v) hm
  have hE : MeasurableSet E := measurableSet_ball.inter (hm.symmDiff hshift)
  have hsub : E ⊆ sweep S v := by
    rintro y ⟨hy, hdiff⟩
    obtain ⟨t, ht, hy'⟩ := crossing_subset H v hdiff
    refine ⟨t, ht, hy', ?_⟩
    calc dist (y + t • v) x ≤ dist (y + t • v) y + dist y x := dist_triangle ..
      _ ≤ ‖v‖ + b.rOut := by
        rw [dist_eq_norm_sub (y + t • v) y, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ht.2) hy.le
      _ ≤ R := by linarith
  let k := fun y => b.normed volume (x - y)
  have hk : Integrable k := (b.integrable_normed.comp_sub_left x)
  have hk0 : ∀ y, 0 ≤ k y := fun y => b.nonneg_normed _
  have hkK : ∀ y, k y ≤ K := fun y => b.normed_le_div_measure_closedBall_rIn _ _
  have hI (y : Rn 2) : ‖(shifted H v).indicator k y - H.indicator k y‖ ≤
      E.indicator (fun _ => K) y := by
    classical
    by_cases hball : y ∈ ball x b.rOut
    · by_cases hy : y ∈ H <;> by_cases hy' : y ∈ shifted H v <;>
        simp [Set.indicator, E, hball, symmDiff_def, hy, hy', Real.norm_of_nonneg (hk0 y), hkK y]
    · have hzero : k y = 0 := by
        change b.normed volume (x - y) = 0
        apply Function.notMem_support.mp
        rw [b.support_normed_eq]
        rw [mem_ball, dist_zero_right, ← dist_eq_norm_sub, dist_comm]
        exact hball
      simp [Set.indicator, hzero, E, hball]
  have hvol := (measure_mono hsub).trans (sweep_le hS v)
  have hvol' := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hS) hvol
  rw [ENNReal.toReal_mul, toReal_eNorm] at hvol'
  have h0 : smoothed H b x = ∫ y, H.indicator k y := by
    simpa [shifted, k] using smoothed_anchor H b x 0
  rw [← hz', smoothed_anchor, h0, ← integral_sub (hk.indicator hshift) (hk.indicator hm)]
  calc _ ≤ ∫ y, ‖(shifted H v).indicator k y - H.indicator k y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, E.indicator (fun _ => K) y := by
      apply integral_mono ((hk.indicator hshift).sub (hk.indicator hm)).norm _ hI
      have hfin : volume E ≠ ∞ := measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
      exact (integrableOn_const hfin).integrable_indicator hE
    _ = K * (volume E).toReal := by
      rw [integral_indicator_const _ hE]
      simp [measureReal_def, mul_comm]
    _ ≤ _ := by
      change K * _ ≤ K * _ * ‖x + v - x‖
      rw [add_sub_cancel_left, mul_assoc, mul_comm _ ‖v‖]
      exact mul_le_mul_of_nonneg_left hvol' (by positivity)

private lemma integrate_ball_mass (ν : Measure (Rn 2)) [IsFiniteMeasure ν] (R : ℝ) :
    (∫⁻ x, ν (closedBall x R) ∂volume) = volume (closedBall (0 : Rn 2) R) * ν univ := by
  let T := {p : Rn 2 × Rn 2 | dist p.2 p.1 ≤ R}
  have hT : MeasurableSet T :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  calc _ = (volume.prod ν) T := (prod_apply hT).symm
    _ = ∫⁻ _ : Rn 2, volume (closedBall (0 : Rn 2) R) ∂ν := by
      rw [prod_apply_symm hT]
      apply lintegral_congr
      intro y
      have hs : (fun x => (x, y)) ⁻¹' T = closedBall y R := by
        ext
        simp [T, dist_comm, mem_closedBall]
      rw [hs, addHaar_closedBall_center]
    _ = _ := lintegral_const _

-- Integrating the local bound cancels the normalizing area, up to the squared radius ratio.
private lemma total_gradient {H : Set (Rn 2)} (hm : MeasurableSet H) (hL : μH[1] (frontier H) < ∞)
    (b : ContDiffBump (0 : Rn 2)) {K : ℝ} (hK : 0 < K) (hr : b.rOut < K * b.rIn) :
    (∫⁻ x, ‖fderiv ℝ (smoothed H b) x‖ₑ) ≤ ENNReal.ofReal (K ^ 2) * μH[1] (frontier H) := by
  let ν := (μH[1] : Measure (Rn 2)).restrict (frontier H)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hL.ne
  let V := volume (closedBall (0 : Rn 2) b.rIn)
  have hV : V ≠ 0 := (measure_closedBall_pos volume _ b.rIn_pos).ne'
  have hV' : V ≠ ∞ := measure_closedBall_lt_top.ne
  calc _ ≤ ∫⁻ x, V⁻¹ * ν (closedBall x (K * b.rIn)) := by
         apply lintegral_mono
         intro x
         have h := ENNReal.ofReal_le_ofReal (smoothed_gradient hm hL b hr x)
         have hS : μH[1] (frontier H ∩ closedBall x (K * b.rIn)) ≠ ∞ :=
           ne_top_of_le_ne_top hL.ne (measure_mono inter_subset_left)
         simpa [ν, Measure.restrict_apply measurableSet_closedBall, inter_comm, measureReal_def,
           ENNReal.ofReal_mul, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV hV'),
           ENNReal.ofReal_toReal, hS, V, measure_closedBall_lt_top.ne] using h
    _ = V⁻¹ * (volume (closedBall (0 : Rn 2) (K * b.rIn)) * ν univ) := by
         rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV), integrate_ball_mass]
    _ = _ := by
         rw [addHaar_closedBall_mul volume 0 hK.le b.rIn_pos.le,
           show Module.finrank ℝ (Rn 2) = 2 by simp [Rn]]
         change V⁻¹ * (ENNReal.ofReal (K ^ 2) * V * ν univ) = _
         rw [show V⁻¹ * (ENNReal.ofReal (K ^ 2) * V * ν univ) =
             (V⁻¹ * V) * (ENNReal.ofReal (K ^ 2) * ν univ) by ac_rfl,
           ENNReal.inv_mul_cancel hV hV', one_mul]
         simp [ν]

-- Integrate the fundamental theorem of calculus on parallel segments and translate back.
private lemma translated_energy (u : Rn 2 → ℝ) (hu : ContDiff ℝ 1 u) (v : Rn 2) :
    (∫⁻ x, ‖u (x + v) - u x‖ₑ) ≤ ∫⁻ x, ‖fderiv ℝ u x v‖ₑ := by
  have hd := hu.continuous_fderiv one_ne_zero
  let g (x : Rn 2) (t : ℝ) := (fderiv ℝ u (x + t • v)) v
  have hc : Continuous (Function.uncurry g) := by dsimp [g, Function.uncurry]; fun_prop
  have hline (x : Rn 2) : u (x + v) - u x = ∫ t in Ioc (0 : ℝ) 1, g x t := by
    have hder (t : ℝ) : HasDerivAt (fun t : ℝ => u (x + t • v)) (g x t) t := by
      apply (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have hcont : Continuous (g x) := hc.comp (continuous_const.prodMk continuous_id)
    simpa [intervalIntegral.integral_of_le zero_le_one] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hder t)
        (hcont.intervalIntegrable ..)).symm
  calc _ ≤ ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, ‖g x t‖ₑ := by
             apply lintegral_mono
             intro x
             dsimp only
             rw [hline]
             exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ‖g x t‖ₑ :=
      lintegral_lintegral_swap hc.eNorm.measurable.aemeasurable
    _ = _ := by
      simp only [g, lintegral_add_right_eq_self (fun x => ‖fderiv ℝ u x v‖ₑ)]
      simp

-- Weighted translation difference; for the patch indicator it counts entries as well as exits.
private noncomputable def energy (f u : Rn 2 → ℝ) :=
  ∫⁻ p : Rn 2 × Rn 2, ENNReal.ofReal (f p.1) * ‖u (p.2 + p.1) - u p.2‖ₑ ∂(volume.prod volume)

private lemma smooth_energy {f : Rn 2 → ℝ} (hf : IsDispersalDensity f) (hrad : IsRadial f)
    (hμ : Integrable (fun x => ‖x‖ * f x) volume) {u : Rn 2 → ℝ} (hu : ContDiff ℝ 1 u) :
    energy f u ≤ ENNReal.ofReal (2 / π * meanDispersalDist f) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ := by
  have hfmeas := hf.2.1
  have hd := hu.continuous_fderiv one_ne_zero
  have hu' := hu.continuous
  have hμ0 : 0 ≤ meanDispersalDist f := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (hf.1 x)
  have hproj (D : Rn 2 →L[ℝ] ℝ) : (∫⁻ v, ENNReal.ofReal (f v) * ‖D v‖ₑ) =
      ENNReal.ofReal (2 / π * meanDispersalDist f) * ‖D‖ₑ := by
    have hi : Integrable (fun v => |D v| * f v) := by
      apply (hμ.const_mul ‖D‖).mono' ((D.continuous.abs.measurable.mul hfmeas).aestronglyMeasurable)
      filter_upwards with v
      change ‖|D v| * f v‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hf.1 _)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (D.le_opNorm _) (hf.1 _)
    calc _ = ∫⁻ v, ENNReal.ofReal (|D v| * f v) := by
               apply lintegral_congr; intro v
               rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm, ← ofReal_norm]; rfl
      _ = _ := by
               rw [← ofReal_integral_eq_lintegral_ofReal hi
                   (.of_forall fun x => mul_nonneg (abs_nonneg _) (hf.1 x)),
                 radial_projection hrad D, ENNReal.ofReal_mul (by positivity), ofReal_norm]
  unfold energy
  rw [lintegral_prod _ (by fun_prop)]
  calc _ ≤ ∫⁻ v, ∫⁻ x, ENNReal.ofReal (f v) * ‖fderiv ℝ u x v‖ₑ := by
             apply lintegral_mono
             intro v
             simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
             exact mul_le_mul_right (translated_energy u hu v) _
    _ = ∫⁻ x, ∫⁻ v, ENNReal.ofReal (f v) * ‖fderiv ℝ u x v‖ₑ := by
             apply lintegral_lintegral_swap
             fun_prop
    _ = _ := by simp_rw [hproj, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

-- Shrink the bump while its outer-to-inner radius ratio tends to one, then apply Fatou.
private lemma indicator_energy_le {H : Set (Rn 2)} (hm : MeasurableSet H) (hA : volume H < ∞)
    (hL : μH[1] (frontier H) < ∞) {f : Rn 2 → ℝ} (hf : IsDispersalDensity f) (hrad : IsRadial f)
    (hμ : Integrable (fun x => ‖x‖ * f x) volume) :
    energy f (chi H) ≤ ENNReal.ofReal (2 / π * meanDispersalDist f) * μH[1] (frontier H) := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b (n : ℕ) : ContDiffBump (0 : Rn 2) := ⟨r n, (1 + r n) * r n, hr n, by nlinarith [hr n]⟩
  let K (n : ℕ) := 1 + 2 * r n
  let u (n : ℕ) := smoothed H (b n)
  let C := ENNReal.ofReal (2 / π * meanDispersalDist f)
  have hc (n : ℕ) : ContDiff ℝ 1 (u n) := smoothed_contDiff hm hA _
  have hbound (n : ℕ) : energy f (u n) ≤ C * (ENNReal.ofReal ((K n) ^ 2) * μH[1] (frontier H)) := by
    refine (smooth_energy hf hrad hμ (hc n)).trans (mul_le_mul_right ?_ _)
    apply total_gradient hm hL _ (by dsimp [K]; positivity)
    change (1 + r n) * r n < (1 + 2 * r n) * r n
    nlinarith [hr n, sq_pos_of_pos (hr n)]
  have hconv : ∀ᵐ x : Rn 2, Tendsto (fun n => u n x) atTop (𝓝 (chi H x)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    · simpa [b] using (tendsto_const_nhds.add hlim |>.mul hlim :
        Tendsto (fun n => (1 + r n) * r n) atTop _)
    · filter_upwards [hlim.eventually_lt_const one_pos] with n hn
      change (1 + r n) * r n ≤ 2 * r n
      exact mul_le_mul_of_nonneg_right (by linarith) (hr n).le
    · exact ((integrableOn_const hA.ne).integrable_indicator hm).locallyIntegrable
  let F (n : ℕ) (p : Rn 2 × Rn 2) := ENNReal.ofReal (f p.1) * ‖u n (p.2 + p.1) - u n p.2‖ₑ
  have hconv' : ∀ᵐ p ∂(volume.prod volume : Measure (Rn 2 × Rn 2)),
      Tendsto (fun n => F n p) atTop
        (𝓝 (ENNReal.ofReal (f p.1) * ‖chi H (p.2 + p.1) - chi H p.2‖ₑ)) := by
    filter_upwards [(quasiMeasurePreserving_add_swap volume volume).ae hconv,
      quasiMeasurePreserving_snd.ae hconv] with p h1 h2
    exact ENNReal.Tendsto.const_mul ((h1.sub h2).eNorm) (Or.inr ENNReal.ofReal_ne_top)
  have hF n : Measurable (F n) := by
    have := (hc n).continuous
    have := hf.2.1
    dsimp [F]; fun_prop
  have hK : Tendsto K atTop (𝓝 1) := by
    simpa [K] using (tendsto_const_nhds.add (hlim.const_mul 2) :
      Tendsto (fun n => 1 + 2 * r n) atTop _)
  have hend : Tendsto (fun n => C * (ENNReal.ofReal (K n ^ 2) * μH[1] (frontier H))) atTop
      (𝓝 (C * μH[1] (frontier H))) := by
    simpa using ENNReal.Tendsto.const_mul (a := C) (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (hK.pow 2)) (Or.inr hL.ne)) (Or.inr ENNReal.ofReal_ne_top)
  calc energy f (chi H) = ∫⁻ p, liminf (fun n => F n p) atTop ∂(volume.prod volume) :=
         lintegral_congr_ae (hconv'.mono fun _ h => h.liminf_eq.symm)
    _ ≤ liminf (fun n => energy f (u n)) atTop := lintegral_liminf_le hF
    _ ≤ _ := (liminf_le_liminf (.of_forall hbound)).trans_eq hend.liminf_eq

private lemma radial_seed_loss {H : Set (Rn 2)} (hm : MeasurableSet H) (hA : volume H < ∞)
    {A : ℝ} (hApos : 0 < A) (hL : μH[1] (frontier H) < ∞) {f : Rn 2 → ℝ}
    (hf : IsDispersalDensity f) (hrad : IsRadial f) (hμ : Integrable (fun x => ‖x‖ * f x) volume) :
    seedLossProb H A f ≤ meanDispersalDist f * (μH[1] (frontier H)).toReal / (π * A) := by
  classical
  let loss (v : Rn 2) := volume.real (H \ shifted H v) * f v
  have hchi : Measurable (chi H) := measurable_const.indicator hm
  have hfmeas := hf.2.1
  have hslice (v : Rn 2) : (∫⁻ x, ‖chi H (x + v) - chi H x‖ₑ) = 2 * volume (H \ shifted H v) := by
    have hs : MeasurableSet (shifted H v) := (measurable_id.add_const v) hm
    calc _ = ∫⁻ x, (H ∆ shifted H v).indicator (fun _ => 1) x := by
               apply lintegral_congr; intro x
               by_cases hx : x ∈ H <;> by_cases hy : x + v ∈ H <;>
                 simp [hx, hy, chi, symmDiff_def, Set.indicator, shifted]
      _ = _ := by
               rw [lintegral_indicator_const (hm.symmDiff hs) 1, one_mul, symmDiff_area hm hA v]
  have henergy : energy f (chi H) = 2 * ∫⁻ v, ENNReal.ofReal (loss v) := by
    rw [energy, lintegral_prod _ (by fun_prop), ← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_congr; intro v
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hslice]
    dsimp only [loss]
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top hA.ne (measure_mono sdiff_subset))]
    ac_rfl
  have hld : Measurable (fun v => volume.real (H \ shifted H v)) := by
    let T := {p : Rn 2 × Rn 2 | p.2 ∈ H ∧ p.2 + p.1 ∉ H}
    have hT : MeasurableSet T :=
      (measurable_snd hm).inter ((measurable_snd.add measurable_fst) hm.compl)
    exact (measurable_measure_prodMk_left (ν := volume) hT).ennreal_toReal
  have hI := integral_eq_lintegral_of_nonneg_ae (μ := volume) (f := loss)
    (.of_forall fun v => mul_nonneg measureReal_nonneg (hf.1 v))
    (hld.mul hfmeas).aestronglyMeasurable
  have hb := indicator_energy_le hm hA hL hf hrad hμ
  have hμ0 : 0 ≤ meanDispersalDist f := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (hf.1 x)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.ne) hb
  rw [henergy, ENNReal.toReal_mul, ENNReal.toReal_mul, ← hI, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat] at hreal
  rw [seedLoss_eq H hm hA A f hf.2.2.1]
  change 1 / A * (∫ v, loss v) ≤ _
  field_simp [hApos.ne', pi_ne_zero] at hreal ⊢
  linarith

/-- **Perimeter-to-area bounds on seed loss.** Let `H ⊆ ℝ²` be open, of finite area
`A = volume(H) > 0` and finite perimeter `L`, the 1-dimensional Hausdorff measure of its
boundary. Let `f_d` be a dispersal density with mean dispersal distance `μ = E|X_d| < ∞`. Then
the seed loss probability satisfies `p ≤ μL/(2A)`, and if `f_d` is radial (`f_d(x) = f_d(y)`
whenever `‖x‖ = ‖y‖`), `p ≤ μL/(πA)`.

Source: Hafner and Meyer (2024), Theorem 7; preprint arXiv:2404.09947v1, Theorem 7. -/
public theorem seedLossProb_le
    (H : Set (Rn 2)) (hHopen : IsOpen H)
    (A : ℝ) (hA : (volume H).toReal = A) (hAfin : volume H < ∞) (hApos : 0 < A)
    (L : ℝ) (hL : (μH[(1 : ℝ)] (frontier H)).toReal = L)
    (hLfin : μH[(1 : ℝ)] (frontier H) < ∞)
    (f : Rn 2 → ℝ) (hf : IsDispersalDensity f)
    (μ : ℝ) (hμ : meanDispersalDist f = μ)
    (hμfin : Integrable (fun x => ‖x‖ * f x) volume) :
    seedLossProb H A f ≤ μ * L / (2 * A) ∧
      (IsRadial (n := 2) f →
        seedLossProb H A f ≤ μ * L / (Real.pi * A)) := by
  subst A
  subst L
  subst μ
  exact ⟨general_seed_loss hHopen.measurableSet hAfin hApos hLfin hf hμfin,
    fun hrad => radial_seed_loss hHopen.measurableSet hAfin hApos hLfin hf hrad hμfin⟩

end WantedExt.Biology.SeedLossWanted
