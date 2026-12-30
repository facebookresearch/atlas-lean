/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.Subsolutions
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Constants, bounds and smooth maxima of subsolutions

On a compact complex manifold with `χ` positive of type (1,1), `μ` of positive density and
`lam > 0`, some nonpositive constant is a subsolution (`exists_isSubsolution_const`). For `lam ≥ 0`
each nonempty finite family of subsolutions is dominated by one subsolution up to any positive
tolerance (`IsSubsolution.exists_finset`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter Matrix
open scoped Manifold ContDiff Topology

variable {n : ℕ}

theorem linMat_mulVec (L : En n →L[ℂ] En n) (v : En n) : linMat L *ᵥ ⇑v = ⇑(L v) := by
  ext i
  conv_rhs => rw [sum_stdVec v, map_sum]
  simp [linMat, Matrix.mulVec, dotProduct, mul_comm]

private theorem inj_of_det {L : En n →L[ℂ] En n} (hL : (linMat L).det ≠ 0) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : linMat L *ᵥ ⇑v = 0 := by rw [linMat_mulVec, hv]; rfl
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero hL h1
  ext i; exact congrFun h2 i

theorem smoothMax_contDiffAt {a b : En n → ℝ} {z : En n} {m : ℕ∞} (ha : ContDiffAt ℝ m a z)
    (hb : ContDiffAt ℝ m b z) (ε : ℝ) : ContDiffAt ℝ m (fun y ↦ smoothMax ε (a y) (b y)) z := by
  have h1 : ContDiffAt ℝ m (fun y ↦ (a y - b y) / ε) z := (ha.sub hb).div_const ε
  have h2 : ContDiffAt ℝ m (smoothPosPart ∘ fun y ↦ (a y - b y) / ε) z :=
    ContDiffAt.comp z (smoothPosPart_contDiff.of_le (by exact_mod_cast le_top)).contDiffAt h1
  exact hb.add (contDiffAt_const.mul h2)

theorem mongeAmpereSet_smoothMax {X : TwoForm n} {a b : En n → ℝ} {z : En n}
    (ha2 : ContDiffAt ℝ 2 a z) (hb2 : ContDiffAt ℝ 2 b z) {ta tb ε : ℝ} (hε : 0 < ε)
    (hA : (X + ddcEuclid a z, ta) ∈ mongeAmpereSet n)
    (hB : (X + ddcEuclid b z, tb) ∈ mongeAmpereSet n) :
    (X + ddcEuclid (fun y ↦ smoothMax ε (a y) (b y)) z,
      (1 - smoothMaxWeight ε (a z) (b z)) * tb + smoothMaxWeight ε (a z) (b z) * ta) ∈
      mongeAmpereSet n := by
  set p := smoothMaxWeight ε (a z) (b z) with hp
  have hp0 : 0 ≤ p := smoothStep_nonneg _
  have hp1 : p ≤ 1 := smoothStep_le_one _
  have hg : ContDiffAt ℝ 2 (fun y ↦ smoothMax ε (a y) (b y)) z :=
    smoothMax_contDiffAt (m := 2) ha2 hb2 ε
  have hconv := convex_mongeAmpereSet hB hA (by linarith : 0 ≤ 1 - p) hp0 (by ring)
  have hpsd : Psd (ddcEuclid (fun y ↦ smoothMax ε (a y) (b y)) z -
      ((1 - p) • ddcEuclid b z + p • ddcEuclid a z)) := by
    refine ⟨(ddcEuclid_oneOne hg).sub
      (((ddcEuclid_oneOne hb2).smul _).add ((ddcEuclid_oneOne ha2).smul _)),
      fun u ↦ ?_⟩
    have h1 := secondDeriv_smoothMax ha2 hb2 hε u
    have h2 := secondDeriv_smoothMax ha2 hb2 hε (I • u)
    rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, ddcEuclid_quad hg,
      ddcEuclid_quad ha2, ddcEuclid_quad hb2, smul_eq_mul, smul_eq_mul]
    rw [← hp] at h1 h2
    linarith
  have h3 := mongeAmpereSet_add_psd hconv hpsd
  have h4 : (1 - p) • (X + ddcEuclid b z) + p • (X + ddcEuclid a z) +
      (ddcEuclid (fun y ↦ smoothMax ε (a y) (b y))
        z - ((1 - p) • ddcEuclid b z + p • ddcEuclid a z)) =
      X + ddcEuclid (fun y ↦ smoothMax ε (a y) (b y)) z := by
    module
  have h5 : ((1 - p) • (X + ddcEuclid b z) + p • (X + ddcEuclid a z) +
      (ddcEuclid (fun y ↦ smoothMax ε (a y) (b y))
        z - ((1 - p) • ddcEuclid b z + p • ddcEuclid a z)),
      (1 - p) * tb + p * ta) ∈ mongeAmpereSet n := h3
  rwa [h4] at h5

theorem ddcEuclid_sub_const {h : En n → ℝ} {z : En n} (hh : ContDiffAt ℝ 2 h z) (c : ℝ) :
    ddcEuclid (fun y ↦ h y - c) z = ddcEuclid h z := by
  simpa [sub_eq_add_neg] using ddcEuclid_add_const hh (-c)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem ddcAt_const (c : ℝ) (x : M) : ddcAt (n := n) (fun _ : M ↦ c) x = 0 := ddcEuclid_const c _

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem inChart_self (v : M → ℝ) (x : M) : inChart n v x (realChart n x x) = v x := by
  simp only [inChart, extChartAt_to_inv]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
private theorem Smooth.smoothMax {v w : M → ℝ} (hv : Smooth n v) (hw : Smooth n w) (ε : ℝ) :
    Smooth n fun x ↦ smoothMax ε (v x) (w x) := by
  have h1 : Smooth n fun x ↦ (v x - w x) / ε := by
    simp only [div_eq_mul_inv]
    exact (hv.sub hw).mul (contMDiff_const (c := ε⁻¹))
  have h2 : Smooth n fun x ↦ smoothPosPart ((v x - w x) / ε) :=
    (smoothPosPart_contDiff.contMDiff).comp h1
  exact hw.add ((contMDiff_const (c := ε)).mul h2)

variable [ExteriorTheory ℝ (En n) M]

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem isSubsolutionAt_sub_const {χ : Forms n M 2} {p : ℕ} {h : p = n * 2} {μ : Forms n M p}
    {lam : ℝ} {v : M → ℝ} (hv : Smooth n v) {x : M} {c s : ℝ}
    (hK : (formAt χ.val x + ddcAt (n := n) v x, s) ∈ mongeAmpereSet n)
    (hs : lam * (v x - c) + Real.log (topDensity h μ x) ≤ s) :
    IsSubsolutionAt χ h μ lam (fun y ↦ v y - c) x := by
  have h1 : ddcAt (n := n) (fun y ↦ v y - c) x = ddcAt (n := n) v x :=
    ddcEuclid_sub_const ((hv.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp)) c
  rw [IsSubsolutionAt, h1]
  exact mongeAmpereSet_mono hK hs

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem IsSubsolution.smoothMax {χ : Forms n M 2} {p : ℕ} {h : p = n * 2} {μ : Forms n M p}
    {lam : ℝ} (hlam : 0 ≤ lam) {v w : M → ℝ} (hv : IsSubsolution χ h μ lam v)
    (hw : IsSubsolution χ h μ lam w) {ε : ℝ} (hε : 0 < ε) :
    IsSubsolution χ h μ lam fun x ↦ smoothMax ε (v x) (w x) - ε := by
  refine ⟨(hv.1.smoothMax hw.1 ε).sub_const ε, fun x ↦ ?_⟩
  have h1 := mongeAmpereSet_smoothMax (X := formAt χ.val x)
    ((hv.1.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp))
    ((hw.1.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp)) hε (hv.2 x) (hw.2 x)
  rw [inChart_self, inChart_self] at h1
  refine isSubsolutionAt_sub_const (hv.1.smoothMax hw.1 ε) h1 ?_
  have h2 := smoothMax_le_weight (a := v x) (b := w x) hε
  have h3 := mul_le_mul_of_nonneg_left h2 hlam
  linarith

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem IsSubsolution.exists_finset {χ : Forms n M 2} {p : ℕ} {h : p = n * 2} {μ : Forms n M p}
    {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f : ι → M → ℝ}
    (hf : ∀ i ∈ s, IsSubsolution χ h μ lam (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, IsSubsolution χ h μ lam v ∧ ∀ i ∈ s, ∀ x, f i x ≤ v x + ε := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing ε with
  | singleton a => exact ⟨f a, hf a (by simp), fun i hi x ↦ by
      rw [Finset.mem_singleton] at hi; subst hi; linarith⟩
  | cons a s ha hs ih =>
    obtain ⟨v, hv, hvs⟩ := ih (fun i hi ↦ hf i (by simp [hi])) (half_pos hε)
    refine ⟨_, (hf a (by simp)).smoothMax hlam hv (show 0 < ε / 4 by positivity), fun i hi x ↦ ?_⟩
    rw [Finset.mem_cons] at hi
    rcases hi with rfl | hi
    · have := le_smoothMax_left (a := f i x) (b := v x) (show 0 < ε / 4 by positivity)
      linarith
    · have := le_smoothMax_right (a := f a x) (b := v x) (show 0 < ε / 4 by positivity)
      have := hvs i hi x
      linarith

section Data

variable (R : RealCoordinateMap n) (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x)) {p : ℕ}
  (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x)

include hχ

omit [ExteriorTheory ℝ (En n) M] in
theorem chart_pos {a : M} {z : En n} (hz : z ∈ (realChart n a).target) :
    Pos (chartForm ℝ (En n) M χ.val a z) := by
  have h1 : chartForm ℝ (En n) M χ.val a z =
    pull (chartTransition a z) (formAt χ.val ((realChart n a).symm z)) := by
    rw [chartForm_eq _ hz]; rfl
  rw [h1]
  exact (hχ _).pull _ (inj_of_det (chartTransition_det hz))

include R hμ

omit [ExteriorTheory ℝ (En n) M] in
private theorem logratio_chart {a : M} {z : En n} (hz : z ∈ (realChart n a).target) :
    Real.log (formDet (formAt χ.val ((realChart n a).symm z))) - Real.log
      (topDensity h μ ((realChart n a).symm z)) =
      Real.log (formDet (chartForm ℝ (En n) M χ.val a z)) - Real.log (chartTopDensity h μ a z) := by
  have hdet : 0 < Complex.normSq (linMat (chartTransition a z)).det :=
    Complex.normSq_pos.mpr (chartTransition_det hz)
  have h1 : chartForm ℝ (En n) M χ.val a z =
    pull (chartTransition a z) (formAt χ.val ((realChart n a).symm z)) := by
    rw [chartForm_eq _ hz]; rfl
  rw [h1, formDet_pull _ (hχ _).1,
    show chartTopDensity h μ a z = _ * topDensity h μ _ from chart_top R h μ hz,
    Real.log_mul hdet.ne' (hχ _).formDet_pos.ne', Real.log_mul hdet.ne' (hμ _).ne']
  ring

omit [ExteriorTheory ℝ (En n) M] in
theorem exists_abs_log_ratio_le [CompactSpace M] :
    ∃ C, 0 ≤ C ∧ ∀ x, |Real.log (formDet (formAt χ.val x)) - Real.log (topDensity h μ x)| ≤ C := by
  have key : ∃ C, ∀ x, |Real.log (formDet (formAt χ.val x)) - Real.log (topDensity h μ x)| ≤ C := by
    refine exists_const_of_locally (P := fun x C ↦
      |Real.log (formDet (formAt χ.val x)) - Real.log (topDensity h μ x)| ≤ C) (fun x a b hab hx ↦
        hx.trans hab)
      fun a ↦ ?_
    set f : En n → ℝ := fun z ↦ |Real.log (formDet (chartForm ℝ (En n) M χ.val a z)) -
      Real.log (chartTopDensity h μ a z)| with hf
    have hc1 : ContinuousAt (fun z ↦ formDet (chartForm ℝ (En n) M χ.val a z)) (realChart n a a) :=
      continuous_formDet.continuousAt.comp
        (chartForm_contDiffAt χ (mem_extChartAt_target a)).continuousAt
    have hc2 : ContinuousAt (fun z ↦ chartTopDensity h μ a z) (realChart n a a) :=
      (ContinuousAlternatingMap.apply ℝ (En n) ℝ (topFrame h)).continuous.continuousAt.comp
        (chartForm_contDiffAt μ (mem_extChartAt_target a)).continuousAt
    have hfc : ContinuousAt f (realChart n a a) :=
      ((hc1.log (chart_pos χ hχ (mem_extChartAt_target a)).formDet_pos.ne').sub
        (hc2.log (chartTopDensity_pos R h μ hμ (mem_extChartAt_target a)).ne')).abs
    refine ⟨f (realChart n a a) + 1, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 (realChart n a a), f z ≤ f (realChart n a a) + 1 :=
      hfc.eventually (eventually_le_nhds (by linarith))
    have h2 := (continuousAt_extChartAt (I := 𝓘(ℝ, En n)) a).eventually h1
    filter_upwards [h2, extChartAt_source_mem_nhds (I := 𝓘(ℝ, En n)) a] with x hx hxs
    have h3 := logratio_chart R χ hχ h μ hμ ((realChart n a).map_source hxs)
    rw [(realChart n a).left_inv hxs] at h3
    rw [h3]; exact hx
  obtain ⟨C, hC⟩ := key
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

omit [ExteriorTheory ℝ (En n) M] in
theorem exists_isSubsolution_const [CompactSpace M] {lam : ℝ} (hlam : 0 < lam) :
    ∃ C, 0 ≤ C ∧ IsSubsolution χ h μ lam fun _ ↦ -C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_log_ratio_le R χ hχ h μ hμ
  refine ⟨C / lam, by positivity, contMDiff_const, fun x ↦ ?_⟩
  rw [IsSubsolutionAt, ddcAt_const, add_zero]
  refine ⟨(hχ x).psd, ?_⟩
  rw [← Real.exp_log (hχ x).formDet_pos, Real.exp_le_exp]
  have h1 := (abs_le.mp (hC x)).1
  have h2 : lam * -(C / lam) = -C := by field_simp
  linarith

end Data

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
