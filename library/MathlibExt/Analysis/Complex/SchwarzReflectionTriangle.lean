/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import MathlibExt.Analysis.Complex.ContinuousHolomorphicOffAxesEntire

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Triangle integrals across the real axis in Schwarz reflection

Given an open conjugation-symmetric set `U ⊆ ℂ`, a function `f` continuous on
`U ∩ {im ≥ 0}`, holomorphic on `U ∩ {im > 0}`, and real-valued on `U ∩ realAxis`,
its Schwarz reflection `F` is continuous on `U` and holomorphic on `U \ realAxis`.
Applying Cauchy–Goursat on rectangles based on the real axis and Morera's theorem
on open squares centered at real points shows that `F` is holomorphic on all of `U`.

For any triangle `T` with `T.closedInterior ⊆ U`, compactness yields an open convex
thickening `s ⊆ U` around `T.closedInterior`. Since `z ↦ F z • id` is closed on `s`,
`Convex.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric` makes its boundary
integral around `T` vanish. The same applies to small vertical shifts `T + σ i ε`,
giving both eventual vanishing and convergence as `ε ↓ 0`.
-/

@[expose] public section

open Filter Set MathlibExt.Analysis.Complex.ContinuousHolomorphicOffAxesEntireWanted
open MeasureTheory
open scoped Topology Interval

namespace Complex

private def reflPt (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

private theorem reflPt_re (x y : ℝ) : (reflPt x y).re = x := by
  simp [reflPt, Complex.mul_re]

private theorem reflPt_im (x y : ℝ) : (reflPt x y).im = y := by
  simp [reflPt, Complex.mul_im]

private theorem zero_notMem_Ioo_zero (y : ℝ) : (0 : ℝ) ∉ Ioo (min 0 y) (max 0 y) := by
  intro h
  rcases le_total 0 y with hy | hy
  · exact (lt_irrefl (0 : ℝ)) (by simpa only [min_eq_left hy] using h.1)
  · exact (lt_irrefl (0 : ℝ)) (by simpa only [max_eq_left hy] using h.2)

private theorem continuousOn_schwarzReflection {U : Set ℂ} (hsymm : MapsTo star U U)
    {f F : ℂ → ℂ} (hcont : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hreal : MapsTo f (U ∩ realAxis) realAxis)
    (hupper : EqOn F f (U ∩ {z | 0 ≤ z.im}))
    (hlower : ∀ z ∈ U, z.im < 0 → F z = star (f (star z))) :
    ContinuousOn F U := by
  have hup : ContinuousOn F (U ∩ {z | 0 ≤ z.im}) := hcont.congr hupper
  have hlow_eq : EqOn F (fun z => star (f (star z))) (U ∩ {z | z.im ≤ 0}) := by
    intro z ⟨hzU, hzim⟩
    change z.im ≤ 0 at hzim
    rcases lt_or_eq_of_le hzim with hlt | heq
    · exact hlower z hzU hlt
    · have hst : star z = z := Complex.ext rfl (by simp [heq])
      have hfz : f z ∈ realAxis := hreal ⟨hzU, heq⟩
      have hsfz : star (f z) = f z := Complex.ext rfl (by simp [realAxis] at hfz; simp [hfz])
      rw [hupper ⟨hzU, heq.symm.le⟩]
      dsimp only
      rw [hst, hsfz]
  have hlow_maps : MapsTo star (U ∩ {z | z.im ≤ 0}) (U ∩ {z | 0 ≤ z.im}) := by
    intro z ⟨hzU, hzim⟩
    change z.im ≤ 0 at hzim
    exact ⟨hsymm hzU, by simp; linarith⟩
  have hlow : ContinuousOn F (U ∩ {z | z.im ≤ 0}) :=
    (continuous_star.comp_continuousOn
      (hcont.comp continuous_star.continuousOn hlow_maps)).congr hlow_eq
  have hunion : (U ∩ {z | 0 ≤ z.im}) ∪ (U ∩ {z | z.im ≤ 0}) = U := by
    ext z; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hz
      rcases le_total 0 z.im with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
  have hcl1 : IsClosed ({z : ℂ | 0 ≤ z.im}) :=
    isClosed_le continuous_const Complex.continuous_im
  have hcl2 : IsClosed ({z : ℂ | z.im ≤ 0}) :=
    isClosed_le Complex.continuous_im continuous_const
  rw [← hunion]
  intro z hz
  rcases hz with hz1 | hz2
  · by_cases heq : z.im = 0
    · have hz2 : z ∈ U ∩ {z | z.im ≤ 0} := ⟨hz1.1, heq.le⟩
      have h1 : ContinuousWithinAt F (U ∩ {z | 0 ≤ z.im}) z := hup z hz1
      have h2 : ContinuousWithinAt F (U ∩ {z | z.im ≤ 0}) z := hlow z hz2
      exact h1.union h2
    · have hlt : 0 < z.im := lt_of_le_of_ne hz1.2 (Ne.symm heq)
      have hnhds : U ∩ {w | 0 ≤ w.im} ∈
          𝓝[(U ∩ {w | 0 ≤ w.im}) ∪ (U ∩ {w | w.im ≤ 0})] z := by
        refine mem_nhdsWithin.mpr ⟨{w : ℂ | 0 < w.im}, isOpen_lt continuous_const
          Complex.continuous_im, hlt, ?_⟩
        intro w ⟨hwpos, hwU⟩
        change 0 < w.im at hwpos
        rcases hwU with h | h
        · exact h
        · have hwle : w.im ≤ 0 := h.2
          exact absurd (lt_of_lt_of_le hwpos hwle) (lt_irrefl 0)
      exact (hup z hz1).mono_of_mem_nhdsWithin hnhds
  · by_cases heq : z.im = 0
    · have hz1 : z ∈ U ∩ {z | 0 ≤ z.im} := ⟨hz2.1, heq.symm.le⟩
      exact (hup z hz1).union (hlow z hz2)
    · have hlt : z.im < 0 := lt_of_le_of_ne hz2.2 heq
      have hnhds : U ∩ {w | w.im ≤ 0} ∈
          𝓝[(U ∩ {w | 0 ≤ w.im}) ∪ (U ∩ {w | w.im ≤ 0})] z := by
        refine mem_nhdsWithin.mpr ⟨{w : ℂ | w.im < 0}, isOpen_lt Complex.continuous_im
          continuous_const, hlt, ?_⟩
        intro w ⟨hwneg, hwU⟩
        change w.im < 0 at hwneg
        rcases hwU with h | h
        · have hwge : 0 ≤ w.im := h.2
          exact absurd (lt_of_le_of_lt hwge hwneg) (lt_irrefl 0)
        · exact h
      exact (hlow z hz2).mono_of_mem_nhdsWithin hnhds

private theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {z c : ℂ}
    (hf : HasDerivAt f c (star z)) :
    HasDerivAt (fun w => star (f (star w))) (star c) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hstar_tend : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Tendsto (star : ℂ → ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
          simpa using continuous_star.continuousAt.tendsto (x := (0 : ℂ))
        exact hc.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht)
  have hf' : Tendsto (fun t : ℂ => (star t)⁻¹ • (f (star z + star t) - f (star z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 c) := hf.comp hstar_tend
  have hcomp : Tendsto (fun t : ℂ => star ((star t)⁻¹ • (f (star z + star t) - f (star z))))
      (𝓝[≠] (0 : ℂ)) (𝓝 (star c)) :=
    (continuous_star.continuousAt.tendsto).comp hf'
  refine hcomp.congr fun t => ?_
  simp [smul_eq_mul, star_mul, star_inv₀, star_sub, star_add, mul_comm]

private theorem differentiableOn_schwarzReflection {U : Set ℂ} (hU : IsOpen U)
    (hsymm : MapsTo star U U) {f F : ℂ → ℂ}
    (hcont : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hhol : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hreal : MapsTo f (U ∩ realAxis) realAxis)
    (hupper : EqOn F f (U ∩ {z | 0 ≤ z.im}))
    (hlower : ∀ z ∈ U, z.im < 0 → F z = star (f (star z))) :
    DifferentiableOn ℂ F U := by
  have hFcont : ContinuousOn F U := continuousOn_schwarzReflection hsymm hcont hreal hupper hlower
  have hFoff : DifferentiableOn ℂ F (U ∩ {z | z.im ≠ 0}) := by
    intro z ⟨hzU, hzne⟩
    rcases lt_or_gt_of_ne hzne with hlt | hgt
    · have hopen : IsOpen (U ∩ {w : ℂ | w.im < 0}) :=
        hU.inter (isOpen_lt Complex.continuous_im continuous_const)
      have hopen_pos : IsOpen (U ∩ {w : ℂ | 0 < w.im}) :=
        hU.inter (isOpen_lt continuous_const Complex.continuous_im)
      have hsz : star z ∈ U ∩ {w : ℂ | 0 < w.im} := ⟨hsymm hzU, by simp; linarith⟩
      have hd := (hhol.differentiableAt (hopen_pos.mem_nhds hsz)).hasDerivAt
      have hc := hasDerivAt_conj_comp_conj hd
      have heq : F =ᶠ[𝓝 z] fun w => star (f (star w)) := by
        filter_upwards [hopen.mem_nhds ⟨hzU, hlt⟩] with w hw
        exact hlower w hw.1 hw.2
      exact (hc.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
    · have hopen : IsOpen (U ∩ {w : ℂ | 0 < w.im}) :=
        hU.inter (isOpen_lt continuous_const Complex.continuous_im)
      have hd := (hhol.differentiableAt (hopen.mem_nhds ⟨hzU, hgt⟩)).hasDerivAt
      have heq : F =ᶠ[𝓝 z] f := by
        filter_upwards [hopen.mem_nhds ⟨hzU, hgt⟩] with w hw
        have hwpos : 0 < w.im := hw.2
        exact hupper ⟨hw.1, hwpos.le⟩
      exact (hd.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  intro x hxU
  by_cases hxim : x.im = 0
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    set S : Set ℂ := Ioo (x.re - r / 2) (x.re + r / 2) ×ℂ Ioo (-(r / 2)) (r / 2)
    have hSopen : IsOpen S := isOpen_Ioo.reProdIm isOpen_Ioo
    have hSsub : S ⊆ U := by
      intro z hz
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hxre : |z.re - x.re| < r / 2 :=
        abs_lt.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      have hxim' : |z.im - x.im| < r / 2 := by
        rw [hxim, sub_zero]; exact abs_lt.mpr ⟨hz.2.1, hz.2.2⟩
      have hnorm_le : ‖z - x‖ ≤ |z.re - x.re| + |z.im - x.im| := by
        simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (z - x)
      linarith
    have hxS : x ∈ S := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      change x.im ∈ Ioo (-(r / 2)) (r / 2)
      rw [hxim]; exact ⟨by linarith, by linarith⟩
    have hFcontS : ContinuousOn F S := hFcont.mono hSsub
    have hFoffS : DifferentiableOn ℂ F (S ∩ {z | z.im ≠ 0}) :=
      hFoff.mono (inter_subset_inter_left _ hSsub)
    let horiz (y a b : ℝ) : ℂ := ∫ t in a..b, F (reflPt t y)
    let vert (a b c : ℝ) : ℂ := ∫ t in b..c, F (reflPt a t)
    have hcont_h : ∀ y ∈ Ioo (-(r / 2)) (r / 2),
        ContinuousOn (fun t => F (reflPt t y)) (Ioo (x.re - r / 2) (x.re + r / 2)) := by
      intro y hy
      have hc : Continuous (fun t : ℝ => reflPt t y) := by
        change Continuous (fun t : ℝ => (t : ℂ) + (y : ℂ) * I); fun_prop
      refine hFcontS.comp hc.continuousOn fun t ht => ?_
      exact ⟨by simpa [reflPt_re] using ht, by simpa [reflPt_im] using hy⟩
    have hcont_v : ∀ a ∈ Ioo (x.re - r / 2) (x.re + r / 2),
        ContinuousOn (fun t => F (reflPt a t)) (Ioo (-(r / 2)) (r / 2)) := by
      intro a ha
      have hc : Continuous (fun t : ℝ => reflPt a t) := by
        change Continuous (fun t : ℝ => (a : ℂ) + (t : ℂ) * I); fun_prop
      refine hFcontS.comp hc.continuousOn fun t ht => ?_
      exact ⟨by simpa [reflPt_re] using ha, by simpa [reflPt_im] using ht⟩
    have hrect : ∀ a ∈ Ioo (x.re - r / 2) (x.re + r / 2),
        ∀ y ∈ Ioo (-(r / 2)) (r / 2),
        horiz 0 x.re a + I * vert a 0 y = I * vert x.re 0 y + horiz y x.re a := by
      intro a ha y hy
      have h0y : (0 : ℝ) ∈ Ioo (-(r / 2)) (r / 2) := ⟨by linarith, by linarith⟩
      have hxre : x.re ∈ Ioo (x.re - r / 2) (x.re + r / 2) := ⟨by linarith, by linarith⟩
      have hbox_sub : uIcc x.re a ×ℂ uIcc 0 y ⊆ S := by
        intro z hz
        constructor
        · exact ordConnected_Ioo.uIcc_subset hxre ha hz.1
        · exact ordConnected_Ioo.uIcc_subset h0y hy hz.2
      have hD : DifferentiableOn ℂ F
          (Ioo (min (reflPt x.re 0).re (reflPt a y).re)
              (max (reflPt x.re 0).re (reflPt a y).re) ×ℂ
            Ioo (min (reflPt x.re 0).im (reflPt a y).im)
              (max (reflPt x.re 0).im (reflPt a y).im)) := by
        refine hFoffS.mono fun z hz => ?_
        have hre : z.re ∈ uIcc x.re a := by
          have := (mem_reProdIm.mp hz).1
          simp only [reflPt_re] at this
          exact Ioo_subset_Icc_self this
        have him : z.im ∈ Ioo (min 0 y) (max 0 y) := by
          simpa only [reflPt_im] using (mem_reProdIm.mp hz).2
        refine ⟨hbox_sub ⟨hre, Ioo_subset_Icc_self him⟩, ?_⟩
        intro he
        exact zero_notMem_Ioo_zero y (he ▸ him)
      have he := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
        F (reflPt x.re 0) (reflPt a y) (hFcontS.mono (by
          simpa only [reflPt_re, reflPt_im] using hbox_sub)) hD
      simp only [reflPt_re, reflPt_im, smul_eq_mul] at he
      change horiz 0 x.re a - horiz y x.re a + I * vert a 0 y - I * vert x.re 0 y = 0 at he
      linear_combination he
    let prim (z : ℂ) : ℂ := horiz 0 x.re z.re + I * vert z.re 0 z.im
    have hprim_sub : ∀ z ∈ S, ∀ w ∈ S, prim w - prim z = wedgeIntegral z w F := by
      intro z hz w hw
      have h0y : (0 : ℝ) ∈ Ioo (-(r / 2)) (r / 2) := ⟨by linarith, by linarith⟩
      have hxre : x.re ∈ Ioo (x.re - r / 2) (x.re + r / 2) := ⟨by linarith, by linarith⟩
      have hvw_int1 : IntervalIntegrable (fun t => F (reflPt w.re t)) volume 0 w.im :=
        ((hcont_v w.re hw.1).mono (ordConnected_Ioo.uIcc_subset h0y hw.2)).intervalIntegrable
      have hvw_int2 : IntervalIntegrable (fun t => F (reflPt w.re t)) volume 0 z.im :=
        ((hcont_v w.re hw.1).mono (ordConnected_Ioo.uIcc_subset h0y hz.2)).intervalIntegrable
      have hhz_int1 : IntervalIntegrable (fun t => F (reflPt t z.im)) volume x.re w.re :=
        ((hcont_h z.im hz.2).mono (ordConnected_Ioo.uIcc_subset hxre hw.1)).intervalIntegrable
      have hhz_int2 : IntervalIntegrable (fun t => F (reflPt t z.im)) volume x.re z.re :=
        ((hcont_h z.im hz.2).mono (ordConnected_Ioo.uIcc_subset hxre hz.1)).intervalIntegrable
      have hv := intervalIntegral.integral_interval_sub_left hvw_int1 hvw_int2
      have hh := intervalIntegral.integral_interval_sub_left hhz_int1 hhz_int2
      have hw_r := hrect w.re hw.1 z.im hz.2
      have hz_r := hrect z.re hz.1 z.im hz.2
      change vert w.re 0 w.im - vert w.re 0 z.im = vert w.re z.im w.im at hv
      change horiz z.im x.re w.re - horiz z.im x.re z.re = horiz z.im z.re w.re at hh
      have hwed : wedgeIntegral z w F = horiz z.im z.re w.re + I * vert w.re z.im w.im := by
        simp [wedgeIntegral, horiz, vert, reflPt, smul_eq_mul]
      dsimp only [prim]
      rw [hwed, ← hv, ← hh]
      linear_combination hw_r - hz_r
    have hcons : IsConservativeOn F S := by
      intro z w hzw
      have hz : z ∈ S := hzw ⟨left_mem_uIcc, left_mem_uIcc⟩
      have hw : w ∈ S := hzw ⟨right_mem_uIcc, right_mem_uIcc⟩
      rw [← hprim_sub z hz w hw, ← hprim_sub w hw z hz, neg_sub]
    have hdiffS : DifferentiableOn ℂ F S :=
      (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hSopen).mp ⟨hcons, hFcontS⟩
    exact (hdiffS.differentiableAt (hSopen.mem_nhds hxS)).differentiableWithinAt
  · have hopen : IsOpen (U ∩ {z : ℂ | z.im ≠ 0}) :=
      hU.inter (isOpen_ne.preimage Complex.continuous_im)
    exact ((hFoff.differentiableAt (hopen.mem_nhds ⟨hxU, hxim⟩))).differentiableWithinAt

private theorem triangle_integral_eq_zero_of_hol {U : Set ℂ} (hU : IsOpen U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) {p0 p1 p2 : ℂ}
    (hsub : convexHull ℝ ({p0, p1, p2} : Set ℂ) ⊆ U) :
    let ω := fun z ↦ F z • ContinuousLinearMap.id ℂ ℂ
    curveIntegral ω (.segment p0 p1) + curveIntegral ω (.segment p1 p2) +
      curveIntegral ω (.segment p2 p0) = 0 := by
  intro ω
  set K : Set ℂ := convexHull ℝ ({p0, p1, p2} : Set ℂ)
  have hKcomp : IsCompact K :=
    (Set.toFinite ({p0, p1, p2} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ)
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨δ, hδ, hthick⟩ := hKcomp.exists_thickening_subset_open hU hsub
  set s : Set ℂ := Metric.thickening δ K
  have hs_conv : Convex ℝ s := hKconv.thickening δ
  have hmem : ∀ x ∈ ({p0, p1, p2} : Set ℂ), x ∈ s := fun x hx =>
    Metric.self_subset_thickening hδ K (subset_convexHull ℝ _ hx)
  have hp0 : p0 ∈ s := hmem p0 (by simp)
  have hp1 : p1 ∈ s := hmem p1 (by simp)
  have hp2 : p2 ∈ s := hmem p2 (by simp)
  let mulCLM : ℂ →L[ℂ] ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ ℂ)
  let dω (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℂ] ℂ :=
    (mulCLM.comp (ContinuousLinearMap.toSpanSingleton ℂ (deriv F z))).restrictScalars ℝ
  have hω_deriv : ∀ z ∈ s, HasFDerivWithinAt ω (dω z) s z := by
    intro z hz
    have hFz : HasDerivAt F (deriv F z) z :=
      (hF.differentiableAt (hU.mem_nhds (hthick hz))).hasDerivAt
    have hcomp := mulCLM.hasFDerivAt.comp z hFz.hasFDerivAt
    exact (hcomp.restrictScalars ℝ).hasFDerivWithinAt
  have hdω_symm : ∀ a ∈ s, ∀ u ∈ tangentConeAt ℝ s a, ∀ v ∈ tangentConeAt ℝ s a,
      dω a u v = dω a v u := by
    intro a _ u _ v _
    change (u * deriv F a) * v = (v * deriv F a) * u
    ring
  have hadd := hs_conv.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    hω_deriv hdω_symm hp0 hp1 hp2
  have hsymm : curveIntegral ω (.segment p2 p0) = -curveIntegral ω (.segment p0 p2) := by
    have h0 := hs_conv.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
      hω_deriv hdω_symm hp0 hp2 hp0
    have hself : curveIntegral ω (.segment p0 p0) = 0 := by
      rw [curveIntegral_segment]; simp
    rw [hself] at h0
    exact eq_neg_of_add_eq_zero_right h0
  rw [hsymm, hadd, add_neg_cancel]

private theorem triangle_closedInterior_eq_convexHull (T : Affine.Triangle ℝ ℂ) :
    T.closedInterior = convexHull ℝ ({T.points 0, T.points 1, T.points 2} : Set ℂ) := by
  have hrange : range T.points = ({T.points 0, T.points 1, T.points 2} : Set ℂ) := by
    ext z; simp [Fin.exists_fin_succ, eq_comm]
  rw [← hrange]
  apply Set.Subset.antisymm
  · rintro z ⟨w, hwsum, hw01, rfl⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum 0]
    have hcm : Finset.univ.weightedVSubOfPoint T.points (0 : ℂ) w +ᵥ (0 : ℂ) =
        Finset.univ.centerMass w T.points := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum, Finset.weightedVSubOfPoint_apply]
      simp [vsub_eq_sub]
    rw [hcm]
    exact Finset.centerMass_mem_convexHull _ (fun i _ => (hw01 i).1)
      (by linarith) (fun i _ => Set.mem_range_self i)
  · refine convexHull_min ?_ ?_
    · rintro z ⟨i, rfl⟩
      exact T.point_mem_closedInterior i
    · intro x hx y hy a b ha hb hab
      obtain ⟨wx, hwx, hwx01, rfl⟩ := hx
      obtain ⟨wy, hwy, hwy01, rfl⟩ := hy
      have hwsum : ∑ i, (a • wx + b • wy) i = 1 := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hwx, hwy, hab]
      refine ⟨a • wx + b • wy, hwsum, ?_, ?_⟩
      · intro i
        change a * wx i + b * wy i ∈ Icc (0 : ℝ) 1
        exact ⟨by have := (hwx01 i).1; have := (hwy01 i).1; nlinarith,
          by have := (hwx01 i).2; have := (hwy01 i).2; nlinarith⟩
      · rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum 0,
          Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwx 0,
          Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwy 0]
        simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
          mul_smul, Finset.smul_sum]

/-- **Triangle integrals in Schwarz reflection.** Let $U$ be a nonempty connected open subset
of $\mathbb C$ invariant under conjugation. Suppose $f$ is continuous on
$U\cap\{\operatorname{Im}z\ge 0\}$, holomorphic on $U\cap\{\operatorname{Im}z>0\}$ and real-valued
on $U\cap\mathbb R$. On $U$, let $F(z)=f(z)$ for $\operatorname{Im}z\ge 0$ and
$F(z)=\overline{f(\bar z)}$ for $\operatorname{Im}z<0$.

Then $\int_{\partial T}F(z)\,dz=0$ for every nondegenerate triangle $T$ whose closed filled region
lies in $U$, even when $T$ crosses the real axis. The boundary integral is the sum of the three
oriented segment integrals in vertex order $0\to 1\to 2\to 0$.

For $\sigma\in\{1,-1\}$ with the triangle in the closed half-plane $\sigma\operatorname{Im}z\ge 0$,
the boundary integrals of $F$ on $T+\sigma i\varepsilon$ vanish for all sufficiently small
$\varepsilon>0$ and converge to the boundary integral on $T$ as $\varepsilon\downarrow 0$.

Note: this proof establishes holomorphicity of $F$ on all of $U$ via Cauchy–Goursat on rectangles
and Morera's theorem on open squares centered at real points, then applies the Poincaré lemma
(`Convex.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric`) on an open convex
thickening of the triangle's closed interior. The frozen hypothesis `_hconn : IsConnected U` is
unused because holomorphicity and the triangle integral are established locally on convex
thickenings of `T.closedInterior`; the binder is kept with a `_`-prefix to preserve the exact
statement.

Source: [Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*
(v1.10, §10.1, proof of Theorem 10.1.1, pp. 220–221,
Figure 10.1)][lebl2026gcca] (not read; unverified). -/
theorem triangleIntegral_schwarzReflection_eq_zero {U : Set ℂ} (hU : IsOpen U)
    (_hconn : IsConnected U) (hsymm : MapsTo star U U) {f F : ℂ → ℂ}
    (hcont : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hhol : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hreal : MapsTo f (U ∩ realAxis) realAxis)
    (hupper : EqOn F f (U ∩ {z | 0 ≤ z.im}))
    (hlower : ∀ z ∈ U, z.im < 0 → F z = star (f (star z)))
    (T : Affine.Triangle ℝ ℂ) (hT : T.closedInterior ⊆ U) :
    let ω := fun z ↦ F z • ContinuousLinearMap.id ℂ ℂ
    let boundary (w : ℂ) :=
      let p := fun i ↦ T.points i + w
      curveIntegral ω (.segment (p 0) (p 1)) + curveIntegral ω (.segment (p 1) (p 2)) +
        curveIntegral ω (.segment (p 2) (p 0))
    boundary 0 = 0 ∧
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → T.closedInterior ⊆ {z | 0 ≤ σ * z.im} →
        let shifted := fun ε : ℝ ↦ boundary (↑(σ * ε) * I)
    Tendsto shifted (𝓝[>] 0) (𝓝 (boundary 0)) ∧
      ∀ᶠ ε in 𝓝[>] 0, shifted ε = 0 := by
  intro ω boundary
  have hF : DifferentiableOn ℂ F U :=
    differentiableOn_schwarzReflection hU hsymm hcont hhol hreal hupper hlower
  have hhull_eq : convexHull ℝ ({T.points 0, T.points 1, T.points 2} : Set ℂ) =
      T.closedInterior := (triangle_closedInterior_eq_convexHull T).symm
  have hb0 : boundary 0 = 0 := by
    have h0 : ∀ i, T.points i + 0 = T.points i := fun i => add_zero _
    change curveIntegral ω (.segment (T.points 0 + 0) (T.points 1 + 0)) +
      curveIntegral ω (.segment (T.points 1 + 0) (T.points 2 + 0)) +
      curveIntegral ω (.segment (T.points 2 + 0) (T.points 0 + 0)) = 0
    rw [h0 0, h0 1, h0 2]
    exact triangle_integral_eq_zero_of_hol hU hF (hhull_eq.symm ▸ hT)
  refine ⟨hb0, fun σ hσ _ => ?_⟩
  intro shifted
  have hcomp : IsCompact T.closedInterior := by
    rw [← hhull_eq]
    exact (Set.toFinite ({T.points 0, T.points 1, T.points 2} : Set ℂ)).isCompact_convexHull
      (𝕜 := ℝ)
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hU hT
  have hev : ∀ᶠ ε in 𝓝[>] 0, shifted ε = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    set w : ℂ := ↑(σ * ε) * I
    have hw_norm : ‖w‖ < δ := by
      rw [show w = ↑(σ * ε) * I from rfl, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos hε.1]
      rcases hσ with rfl | rfl <;> simpa using hε.2
    have hsub_w :
        convexHull ℝ ({T.points 0 + w, T.points 1 + w, T.points 2 + w} : Set ℂ) ⊆ U := by
      intro z hz
      have htrans : (fun u : ℂ => u + w) ''
          convexHull ℝ ({T.points 0, T.points 1, T.points 2} : Set ℂ) =
          convexHull ℝ ({T.points 0 + w, T.points 1 + w, T.points 2 + w} : Set ℂ) := by
        have hlin : (fun u : ℂ => u + w) = ⇑(AffineEquiv.vaddConst ℝ w).toAffineMap := by
          funext u; simp
        rw [hlin, AffineMap.image_convexHull]
        congr 1; ext u; simp [add_comm]
      rw [← htrans] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨u, hhull_eq ▸ hu, ?_⟩
      simpa [dist_eq_norm] using hw_norm
    exact triangle_integral_eq_zero_of_hol hU hF hsub_w
  refine ⟨?_, hev⟩
  rw [hb0]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

end Complex
