/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GompertzSurfaceDynamics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extinction, barriers, and terminal control in a surface-loss volume model

`IsForwardVolume` asks for a nonnegative path solving the field on a forward half-line, not
for extinction, monotonicity, or convergence. In the early phase, time is elapsed from the
jump; its initial value may be set to `resection η ε pre` without identifying the two stages.
The controlled phase is a different equation. Its measurable controls need not be continuous,
so its state equation is imposed almost everywhere on an absolutely continuous path.

Source: Sumit Roy, *A Mathematical Model to Predict Growth and Treatment for UPS Cancer*,
<https://doi.org/10.1007/s11538-026-01694-4>, author's version
<https://arxiv.org/html/2512.21620v3>, Theorem 2.1, Proposition 2, Theorems 4.1 and 4.4.
The equilibrium and jump properties are in `Domains.Biology.CancerGenomics.GompertzSurfaceLoss`.
-/

open Set Filter MeasureTheory
open scoped Topology
open Domains.Biology.CancerGenomics.GompertzSurfaceLoss
open Domains.Biology.CancerGenomics.GompertzSurfaceDynamics

namespace WantedExt.Biology.CancerGenomics.GompertzSurfaceDynamicsWanted

section Helpers

/-- If `f` is continuous on `[a, b]` with zero derivative on `(a, b)`, then `f b = f a`. -/
private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hc hd
    have h0 : (f b - f a) / (b - a) = 0 := hs.symm
    have hsub : f b - f a = 0 := (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith

/-- Any forward volume solution is continuous on `[a, ∞)`. -/
private lemma continuousOn_of_isForwardVolume {f : ℝ → ℝ} {a : ℝ} {x : ℝ → ℝ}
    (hx : IsForwardVolume f a x) : ContinuousOn x (Ici a) :=
  fun t ht ↦ (hx t ht).2.continuousWithinAt

/-- At any interior point `t > a`, a forward volume solution has a full derivative. -/
private lemma hasDerivAt_of_isForwardVolume {f : ℝ → ℝ} {a t : ℝ} {x : ℝ → ℝ}
    (hx : IsForwardVolume f a x) (ht : a < t) : HasDerivAt x (f (x t)) t :=
  (hx t ht.le).2.hasDerivAt (Ici_mem_nhds ht)

/-- Zero absorption: if `f v ≤ 0` on `(0, d)` for some `d > 0`, then any forward volume
solution that vanishes at `t₀ ≥ a` remains identically zero on `[t₀, ∞)`. -/
private lemma eq_zero_of_hit_zero {f : ℝ → ℝ} {a t₀ d : ℝ} {x : ℝ → ℝ}
    (hx : IsForwardVolume f a x) (hd : 0 < d) (hf : ∀ v ∈ Ioo 0 d, f v ≤ 0)
    (ht₀ : a ≤ t₀) (hzero : x t₀ = 0) : ∀ t ∈ Ici t₀, x t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < x t := lt_of_le_of_ne (hx t (ht₀.trans ht)).1 (Ne.symm hne)
  have hlt : t₀ < t := lt_of_le_of_ne ht (fun he ↦ hne (he ▸ hzero))
  let S : Set ℝ := {u ∈ Icc t₀ t | x u = 0}
  have hSne : S.Nonempty := ⟨t₀, ⟨le_rfl, hlt.le⟩, hzero⟩
  have hSbdd : BddAbove S := ⟨t, fun _ hu ↦ hu.1.2⟩
  let s := sSup S
  have hs_mem : s ∈ Icc t₀ t :=
    ⟨le_csSup hSbdd ⟨⟨le_rfl, hlt.le⟩, hzero⟩, csSup_le hSne (fun _ hu ↦ hu.1.2)⟩
  have hs_zero : x s = 0 := by
    have hcont : ContinuousOn x (Icc t₀ t) :=
      (continuousOn_of_isForwardVolume hx).mono (fun _ hu ↦ ht₀.trans hu.1)
    have hcl : IsClosed (Icc t₀ t ∩ x ⁻¹' {0}) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact (hcl.csSup_mem hSne hSbdd).2
  have hslt : s < t := lt_of_le_of_ne hs_mem.2 (fun he ↦ hne (he ▸ hs_zero))
  have hpos_after : ∀ u ∈ Ioc s t, 0 < x u := by
    intro u hu
    have hu0 : x u ≠ 0 := fun h0 ↦ not_lt.mpr (le_csSup hSbdd ⟨⟨hs_mem.1.trans hu.1.le, hu.2⟩, h0⟩)
      hu.1
    exact lt_of_le_of_ne (hx u (ht₀.trans (hs_mem.1.trans hu.1.le))).1 (Ne.symm hu0)
  have hcont_s : ContinuousWithinAt x (Ici a) s :=
    continuousOn_of_isForwardVolume hx s (ht₀.trans hs_mem.1)
  have hev : ∀ᶠ u in 𝓝[Ici a] s, x u < d :=
    hcont_s.eventually (Iio_mem_nhds (by linarith : x s < d))
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  let r := min t (s + δ / 2)
  have hsr : s < r := lt_min hslt (by linarith)
  have hrt : r ≤ t := min_le_left _ _
  have hcont_sr : ContinuousOn x (Icc s r) :=
    (continuousOn_of_isForwardVolume hx).mono (fun _ hu ↦ ht₀.trans (hs_mem.1.trans hu.1))
  have hderiv_sr : ∀ u ∈ Ioo s r, HasDerivAt x (f (x u)) u := fun u hu ↦
    hasDerivAt_of_isForwardVolume hx (lt_of_le_of_lt (ht₀.trans hs_mem.1) hu.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x (fun u ↦ f (x u)) hsr hcont_sr hderiv_sr
  have hxc_pos : 0 < x c := hpos_after c ⟨hc.1, hc.2.le.trans hrt⟩
  have hxc_lt : x c < d := by
    refine hδ_prop ⟨?_, ht₀.trans (hs_mem.1.trans hc.1.le)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    have hcr : c < s + δ / 2 := lt_of_lt_of_le hc.2 (min_le_right _ _)
    linarith
  have hf_nonpos : f (x c) ≤ 0 := hf (x c) ⟨hxc_pos, hxc_lt⟩
  have hxr_pos : 0 < x r := hpos_after r ⟨hsr, hrt⟩
  have hslope_pos : 0 < (x r - x s) / (r - s) := div_pos (by linarith) (sub_pos.mpr hsr)
  linarith

/-- If `f v ≤ 0` on `(0, d)` and `x a < d`, then `x t < d` for all `t ≥ a`. -/
private lemma lt_of_drift_nonpos {f : ℝ → ℝ} {a d : ℝ} {x : ℝ → ℝ}
    (hx : IsForwardVolume f a x) (hf : ∀ v ∈ Ioo 0 d, f v ≤ 0) (ha : x a < d) :
    ∀ t ∈ Ici a, x t < d := by
  intro t ht
  by_contra hge
  push Not at hge
  have hlt : a < t := lt_of_le_of_ne ht (fun he ↦ by linarith [he ▸ hge])
  let S : Set ℝ := {u ∈ Icc a t | d ≤ x u}
  have hSne : S.Nonempty := ⟨t, ⟨hlt.le, le_rfl⟩, hge⟩
  have hSbdd : BddBelow S := ⟨a, fun _ hu ↦ hu.1.1⟩
  let s := sInf S
  have hcont : ContinuousOn x (Icc a t) :=
    (continuousOn_of_isForwardVolume hx).mono (fun _ hu ↦ hu.1)
  have hcl : IsClosed (Icc a t ∩ x ⁻¹' Ici d) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hs_mem : s ∈ S := hcl.csInf_mem hSne hSbdd
  have has : a < s := lt_of_le_of_ne hs_mem.1.1 (fun he ↦ by linarith [he ▸ hs_mem.2])
  have hxs_eq : x s = d := by
    by_contra hne
    have hgt : d < x s := lt_of_le_of_ne hs_mem.2 (Ne.symm hne)
    have hev : ∀ᶠ u in 𝓝[Icc a t] s, d < x u :=
      (hcont s hs_mem.1).eventually (Ioi_mem_nhds hgt)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
    obtain ⟨δ, hδ, hδp⟩ := hev
    let u := max a (s - δ / 2)
    have hus : u < s := max_lt has (by linarith)
    have hu_mem : u ∈ Icc a t := ⟨le_max_left _ _, hus.le.trans hs_mem.1.2⟩
    have hdu : u ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hus)]
      have : s - δ / 2 ≤ u := le_max_right _ _
      linarith
    have hgtu : d < x u := hδp ⟨hdu, hu_mem⟩
    exact not_lt.mpr (csInf_le hSbdd ⟨hu_mem, hgtu.le⟩) hus
  have hlt_before : ∀ u ∈ Ico a s, x u < d := by
    intro u hu
    by_contra hgeu
    push Not at hgeu
    exact not_lt.mpr (csInf_le hSbdd ⟨⟨hu.1, hu.2.le.trans hs_mem.1.2⟩, hgeu⟩) hu.2
  -- Find `r ∈ [a, s)` such that `x > 0` on `[r, s]`
  have hpos_s : 0 < x s := by linarith [hxs_eq, (hx a le_rfl).1]
  have hev0 : ∀ᶠ u in 𝓝[Icc a t] s, 0 < x u :=
    (hcont s hs_mem.1).eventually (Ioi_mem_nhds hpos_s)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev0
  obtain ⟨δ, hδ, hδ0⟩ := hev0
  let r := max a (s - δ / 2)
  have hrs : r < s := max_lt has (by linarith)
  have hcont_rs : ContinuousOn x (Icc r s) :=
    (continuousOn_of_isForwardVolume hx).mono (fun _ hu ↦ (le_max_left _ _).trans hu.1)
  have hderiv_rs : ∀ u ∈ Ioo r s, HasDerivAt x (f (x u)) u := fun u hu ↦
    hasDerivAt_of_isForwardVolume hx (lt_of_le_of_lt (le_max_left _ _) hu.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x (fun u ↦ f (x u)) hrs hcont_rs hderiv_rs
  have hxc_pos : 0 < x c := by
    refine hδ0 ⟨?_, (le_max_left _ _).trans hc.1.le, hc.2.le.trans hs_mem.1.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    have : s - δ / 2 ≤ c := (le_max_right _ _).trans hc.1.le
    linarith
  have hxc_lt : x c < d := hlt_before c ⟨(le_max_left _ _).trans hc.1.le, hc.2⟩
  have hxr_lt : x r < d := hlt_before r ⟨le_max_left _ _, hrs⟩
  have hf_nonpos : f (x c) ≤ 0 := hf (x c) ⟨hxc_pos, hxc_lt⟩
  have hslope_pos : 0 < (x s - x r) / (s - r) := div_pos (by linarith) (sub_pos.mpr hrs)
  linarith

/-- Local Gronwall upper barrier: if `f` is `C¹` (has continuous derivative `f'`) on `(0, ∞)`
and `f b ≤ 0` for `b > 0`, then any forward volume solution starting in `[0, b]` stays in
`[0, b]` for all `t ≥ a`. -/
private lemma upper_barrier_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} {x : ℝ → ℝ}
    (hb : 0 < b) (hfb : f b ≤ 0)
    (hfderiv : ∀ v > 0, HasDerivAt f (f' v) v) (hf'cont : ContinuousOn f' (Ioi 0))
    (hx : IsForwardVolume f a x) (hstart : x a ∈ Icc 0 b) :
    MapsTo x (Ici a) (Icc 0 b) := by
  intro t ht
  refine ⟨(hx t ht).1, ?_⟩
  by_contra hgt
  push Not at hgt
  have hlt : a < t := lt_of_le_of_ne ht (fun he ↦ by linarith [he ▸ hstart.2])
  let S : Set ℝ := {u ∈ Icc a t | x u ≤ b}
  have hSne : S.Nonempty := ⟨a, ⟨le_rfl, hlt.le⟩, hstart.2⟩
  have hSbdd : BddAbove S := ⟨t, fun _ hu ↦ hu.1.2⟩
  let s := sSup S
  have hcont : ContinuousOn x (Icc a t) :=
    (continuousOn_of_isForwardVolume hx).mono (fun _ hu ↦ hu.1)
  have hcl : IsClosed (Icc a t ∩ x ⁻¹' Iic b) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hs_mem : s ∈ S := hcl.csSup_mem hSne hSbdd
  have hslt : s < t := lt_of_le_of_ne hs_mem.1.2 (fun he ↦ by linarith [he ▸ hs_mem.2])
  have hgt_after : ∀ u ∈ Ioc s t, b < x u := by
    intro u hu
    by_contra hleu
    push Not at hleu
    exact not_lt.mpr (le_csSup hSbdd ⟨⟨hs_mem.1.1.trans hu.1.le, hu.2⟩, hleu⟩) hu.1
  have hxs_eq : x s = b := by
    refine le_antisymm hs_mem.2 ?_
    by_contra hltb
    push Not at hltb
    have hev : ∀ᶠ u in 𝓝[Icc a t] s, x u < b :=
      (hcont s hs_mem.1).eventually (Iio_mem_nhds hltb)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
    obtain ⟨δ, hδ, hδp⟩ := hev
    let u := min t (s + δ / 2)
    have hsu : s < u := lt_min hslt (by linarith)
    have hu_mem : u ∈ Icc a t := ⟨hs_mem.1.1.trans hsu.le, min_le_left _ _⟩
    have hdu : u ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsu)]
      have : u ≤ s + δ / 2 := min_le_right _ _
      linarith
    have hlt_u : x u < b := hδp ⟨hdu, hu_mem⟩
    exact not_lt.mpr (hgt_after u ⟨hsu, min_le_left _ _⟩).le hlt_u
  -- On `[s, t]`, `x u ∈ [b, M]` for some `M ≥ b`.
  have hcont_st : ContinuousOn x (Icc s t) :=
    hcont.mono (fun _ hu ↦ ⟨hs_mem.1.1.trans hu.1, hu.2⟩)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_st
  let M' := max b M
  have hbM' : b ≤ M' := le_max_left _ _
  have hx_in : ∀ u ∈ Icc s t, x u ∈ Icc b M' := by
    intro u hu
    refine ⟨?_, (le_abs_self _).trans ((hM u hu).trans (le_max_right _ _))⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hsu
    · exact hxs_eq.ge
    · exact (hgt_after u ⟨hsu, hu.2⟩).le
  -- Bound `|f'|` on `[b, M']`.
  have hf'cont_bm : ContinuousOn f' (Icc b M') :=
    hf'cont.mono (fun _ hv ↦ lt_of_lt_of_le hb hv.1)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'cont_bm
  have hL_nonneg : 0 ≤ L := (norm_nonneg (f' b)).trans (hL b ⟨le_rfl, hbM'⟩)
  -- Gronwall function `y u = (x u - b) * exp (-L * (u - s))`.
  let y : ℝ → ℝ := fun u ↦ (x u - b) * Real.exp (-L * (u - s))
  have hy_cont : ContinuousOn y (Icc s t) :=
    (hcont_st.sub continuousOn_const).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hy_deriv : ∀ u ∈ Ioo s t, HasDerivAt y
      ((f (x u) - L * (x u - b)) * Real.exp (-L * (u - s))) u := by
    intro u hu
    have hxu : HasDerivAt x (f (x u)) u :=
      hasDerivAt_of_isForwardVolume hx (lt_of_le_of_lt hs_mem.1.1 hu.1)
    have hexp : HasDerivAt (fun z ↦ Real.exp (-L * (z - s)))
        (-L * Real.exp (-L * (u - s))) u := by
      have hlin : HasDerivAt (fun z ↦ -L * (z - s)) (-L) u := by
        simpa using ((hasDerivAt_id u).sub_const s).const_mul (-L)
      convert hlin.exp using 1; ring
    convert (hxu.sub_const b).mul hexp using 1; ring
  have hy_nonpos : ∀ u ∈ Ioo s t, (f (x u) - L * (x u - b)) * Real.exp (-L * (u - s)) ≤ 0 := by
    intro u hu
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hxu_gt : b < x u := hgt_after u ⟨hu.1, hu.2.le⟩
    have hxu_mem : x u ∈ Icc b M' := hx_in u ⟨hu.1.le, hu.2.le⟩
    have hdiff_le : f (x u) - f b ≤ L * (x u - b) := by
      have hfc : ContinuousOn f (Icc b (x u)) := fun v hv ↦
        (hfderiv v (lt_of_lt_of_le hb hv.1)).continuousAt.continuousWithinAt
      have hfd : ∀ v ∈ Ioo b (x u), HasDerivAt f (f' v) v := fun v hv ↦
        hfderiv v (hb.trans hv.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxu_gt hfc hfd
      have hfc_le : f' c ≤ L :=
        (le_abs_self _).trans (hL c ⟨hc.1.le, hc.2.le.trans hxu_mem.2⟩)
      have hmul : f' c * (x u - b) = f (x u) - f b := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxu_gt.ne')]
      nlinarith
    linarith
  have hy_anti : AntitoneOn y (Icc s t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) hy_cont
      (fun u hu ↦ (hy_deriv u (by simpa [interior_Icc] using hu)).hasDerivWithinAt)
      (fun u hu ↦ hy_nonpos u (by simpa [interior_Icc] using hu))
  have hyt_le : y t ≤ y s := hy_anti ⟨le_rfl, hslt.le⟩ ⟨hslt.le, le_rfl⟩ hslt.le
  have hys : y s = 0 := by simp [y, hxs_eq]
  have hyt_pos : 0 < y t := mul_pos (sub_pos.mpr hgt) (Real.exp_pos _)
  linarith

/-- Derivative of `growth r K loss v - δ * v` for `v > 0`. -/
private lemma adjustedGrowth_hasDerivAt {r K loss δ v : ℝ} (hK : 0 < K) (hv : 0 < v) :
    HasDerivAt (fun w ↦ growth r K loss w - δ * w)
      (r * Real.log (K / v) - r - (2 / 3) * loss * v ^ (-1 / 3 : ℝ) - δ) v := by
  have hlog : HasDerivAt (fun w : ℝ ↦ Real.log (K / w)) (-1 / v) v := by
    convert (((hasDerivAt_const v K).fun_div (hasDerivAt_id' v) hv.ne').log
      (div_pos hK hv).ne') using 1
    field_simp; ring
  have hpow := Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hv.ne')
  have hg := (((hasDerivAt_id' v).const_mul r).fun_mul hlog).sub (hpow.const_mul loss)
  have hlin := (hasDerivAt_id' v).const_mul δ
  convert hg.sub hlin using 1
  · rfl
  · rw [show (2 / 3 - 1 : ℝ) = -1 / 3 by norm_num]
    field_simp; ring

private lemma adjustedGrowth_deriv_continuousOn (r K loss δ : ℝ) (hK : 0 < K) :
    ContinuousOn (fun v ↦ r * Real.log (K / v) - r - (2 / 3) * loss * v ^ (-1 / 3 : ℝ) - δ)
      (Ioi 0) := by
  intro v (hv : 0 < v)
  have h1 : ContinuousAt (fun w : ℝ ↦ Real.log (K / w)) v :=
    ((continuousAt_const.div continuousAt_id hv.ne').log (div_pos hK hv).ne')
  have h2 : ContinuousAt (fun w : ℝ ↦ w ^ (-1 / 3 : ℝ)) v :=
    continuousAt_id.rpow continuousAt_const (Or.inl hv.ne')
  exact ((((continuousAt_const.mul h1).sub continuousAt_const).sub
    (continuousAt_const.mul h2)).sub continuousAt_const).continuousWithinAt

/-- Derivative of `rootProfile r κ v₀ (t - a)`. -/
private lemma hasDerivAt_rootProfile (r κ v₀ a t : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s ↦ rootProfile r κ v₀ (s - a))
      ((r * rootProfile r κ v₀ (t - a) - κ) / 3) t := by
  have hlin : HasDerivAt (fun s ↦ r * (s - a) / 3) (r / 3) t :=
    ((((hasDerivAt_id t).sub_const a).const_mul r).div_const 3).congr_deriv (by ring)
  have h := (hlin.exp.const_mul (v₀ ^ (1 / 3 : ℝ) - κ / r)).add_const (κ / r)
  apply h.congr_deriv
  unfold rootProfile
  field_simp [hr]
  ring

/-- `rootProfile` stays strictly negative after hitting `0` when `κ > 0`. -/
private lemma rootProfile_neg_of_eq_zero {r κ v₀ s₀ s : ℝ} (hr : r ≠ 0) (hκ : 0 < κ)
    (h0 : rootProfile r κ v₀ s₀ = 0) (hs : s₀ < s) :
    rootProfile r κ v₀ s < 0 := by
  have hfactor : (v₀ ^ (1 / 3 : ℝ) - κ / r) * Real.exp (r * s₀ / 3) = -(κ / r) := by
    unfold rootProfile at h0; linarith
  have hval : rootProfile r κ v₀ s = (κ / r) * (1 - Real.exp (r * (s - s₀) / 3)) := by
    unfold rootProfile
    have hexp : Real.exp (r * s / 3) = Real.exp (r * s₀ / 3) * Real.exp (r * (s - s₀) / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc, hfactor]
    ring
  rw [hval]
  rcases lt_or_gt_of_ne hr with hrn | hrp
  · have harg : r * (s - s₀) / 3 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hrn (sub_pos.mpr hs)) (by norm_num)
    have h1 : Real.exp (r * (s - s₀) / 3) < 1 := Real.exp_lt_one_iff.mpr harg
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hκ hrn) (sub_pos.mpr h1)
  · have harg : 0 < r * (s - s₀) / 3 :=
      div_pos (mul_pos hrp (sub_pos.mpr hs)) (by norm_num)
    have h1 : 1 < Real.exp (r * (s - s₀) / 3) := Real.one_lt_exp_iff.mpr harg
    exact mul_neg_of_pos_of_neg (div_pos hκ hrp) (sub_neg.mpr h1)

end Helpers

/-- **Finite-time extinction of small volumes for any real growth rate.** Let $r \in \mathbb{R}$,
$K > 0$, and $\mathrm{loss} > 0$. Then there exists $d > 0$ such that every nonnegative forward
solution $x$ of $x' = r x \log(K / x) - \mathrm{loss}\, x^{2/3}$ from time $a$ with
$0 < x(a) < d$ satisfies $x(t) > 0$ on $[a, b)$ and $x(t) = 0$ on $[b, \infty)$ for some
$b \in (a, a + 6\, x(a)^{1/3} / \mathrm{loss}]$.

Source: derived here. -/
public theorem smallVolume_firstZero_of_real {r K loss : ℝ} (hK : 0 < K)
    (hloss : 0 < loss) : ∃ d > 0, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth r K loss) a x → x a ∈ Ioo 0 d →
    ∃ b ∈ Ioc a (a + 6 * (x a) ^ (1 / 3 : ℝ) / loss),
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ∈ Ici b, x t = 0 := by
  obtain ⟨d, hd, hdrift⟩ := small_volume_drift r hK hloss
  have hf_nonpos : ∀ v ∈ Ioo 0 d, growth r K loss v ≤ 0 := fun v hv ↦ by
    have h1 := (hdrift v hv).2
    have h2 : 0 ≤ (loss / 2) * v ^ (2 / 3 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hv.1.le _)
    linarith
  refine ⟨d, hd, fun a x hx hxa ↦ ?_⟩
  have hlt_d : ∀ t ∈ Ici a, x t < d := lt_of_drift_nonpos hx hf_nonpos hxa.2
  let T := a + 6 * (x a) ^ (1 / 3 : ℝ) / loss
  have haT : a < T := by
    have : 0 < 6 * (x a) ^ (1 / 3 : ℝ) / loss :=
      div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hxa.1 _)) hloss
    linarith
  -- Show `x` must hit `0` on `[a, T]`.
  have hhit : ∃ t ∈ Icc a T, x t = 0 := by
    by_contra hno
    push Not at hno
    have hpos_all : ∀ t ∈ Icc a T, 0 < x t := fun t ht ↦
      lt_of_le_of_ne (hx t ht.1).1 (Ne.symm (hno t ht))
    let u : ℝ → ℝ := fun t ↦ (x t) ^ (1 / 3 : ℝ) + (loss / 6) * (t - a)
    have hu_cont : ContinuousOn u (Icc a T) := by
      have h1 : ContinuousOn (fun t ↦ (x t) ^ (1 / 3 : ℝ)) (Icc a T) :=
        (Real.continuous_rpow_const (by norm_num)).comp_continuousOn
          ((continuousOn_of_isForwardVolume hx).mono (fun _ h ↦ h.1))
      exact h1.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hu_anti : AntitoneOn u (Icc a T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ (1 / 3 : ℝ) * (x t) ^ (1 / 3 - 1 : ℝ) * growth r K loss (x t) + loss / 6)
        (convex_Icc a T) hu_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have hxt_pos := hpos_all t ⟨ht.1.le, ht.2.le⟩
        have hdx := (hasDerivAt_of_isForwardVolume hx ht.1).rpow_const (p := (1 / 3 : ℝ))
          (Or.inl hxt_pos.ne')
        have hlin : HasDerivAt (fun z ↦ (loss / 6) * (z - a)) (loss / 6) t := by
          simpa using ((hasDerivAt_id t).sub_const a).const_mul (loss / 6)
        exact ((hdx.add hlin).congr_deriv (by ring)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hxt_pos := hpos_all t ⟨ht.1.le, ht.2.le⟩
        have hxt_lt := hlt_d t ht.1.le
        have h1 := (hdrift (x t) ⟨hxt_pos, hxt_lt⟩).2
        have hpow : (x t) ^ (1 / 3 - 1 : ℝ) * (x t) ^ (2 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add hxt_pos]; norm_num
        have hnonneg : 0 ≤ (1 / 3 : ℝ) * (x t) ^ (1 / 3 - 1 : ℝ) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg hxt_pos.le _)
        have hmul := mul_le_mul_of_nonneg_left h1 hnonneg
        have hsimp : (1 / 3 : ℝ) * (x t) ^ (1 / 3 - 1 : ℝ) * (-(loss / 2) * (x t) ^ (2 / 3 : ℝ)) =
            -(loss / 6) := by
          calc
            _ = -(loss / 6) * ((x t) ^ (1 / 3 - 1 : ℝ) * (x t) ^ (2 / 3 : ℝ)) := by ring
            _ = -(loss / 6) := by rw [hpow, mul_one]
        linarith
    have hle := hu_anti ⟨le_rfl, haT.le⟩ ⟨haT.le, le_rfl⟩ haT.le
    have huT : u T = (x T) ^ (1 / 3 : ℝ) + (x a) ^ (1 / 3 : ℝ) := by
      simp only [u, T]
      field_simp [hloss.ne']
      ring
    have hua : u a = (x a) ^ (1 / 3 : ℝ) := by simp [u]
    have hposT : 0 < (x T) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (hpos_all T ⟨haT.le, le_rfl⟩) _
    linarith
  -- Let `b` be the first zero in `[a, T]`.
  let S : Set ℝ := {t ∈ Icc a T | x t = 0}
  have hSne : S.Nonempty := hhit
  have hSbdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  let b := sInf S
  have hcont : ContinuousOn x (Icc a T) :=
    (continuousOn_of_isForwardVolume hx).mono (fun _ ht ↦ ht.1)
  have hcl : IsClosed (Icc a T ∩ x ⁻¹' {0}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hb_mem : b ∈ S := hcl.csInf_mem hSne hSbdd
  have hab : a < b := lt_of_le_of_ne hb_mem.1.1 (fun he ↦ hxa.1.ne' (he ▸ hb_mem.2))
  refine ⟨b, ⟨hab, hb_mem.1.2⟩, ?_, eq_zero_of_hit_zero hx hd hf_nonpos hab.le hb_mem.2⟩
  intro t ht
  have hne : x t ≠ 0 := fun h0 ↦
    not_lt.mpr (csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hb_mem.1.2⟩, h0⟩) ht.2
  exact lt_of_le_of_ne (hx t ht.1).1 (Ne.symm hne)

-- Fixed wanted statement; `hr` is unused because `smallVolume_firstZero_of_real`
-- holds for all `r : ℝ`.
set_option linter.unusedVariables false in
/-- Theorem 2.1(i). Let `r > 0`, `K > 0` and `loss > 0`. Then there is `d > 0`, depending
only on `r`, `K` and `loss`, with the following property. Let `a` be a real time and let `x`
be a nonnegative forward solution of `x′ = r x log(K/x) − loss x^(2/3)` from `a`: for every
`t ≥ a`, `x(t) ≥ 0` and `x′(t) = r x(t) log(K/x(t)) − loss x(t)^(2/3)` (with value `0` at
`x(t) = 0`), with the derivative taken within `[a,∞)`, a right derivative at `t = a`. If
`0 < x(a) < d`, then there is `b` with `a < b ≤ a + 6 x(a)^(1/3)/loss` such that `x(t) > 0`
for `a ≤ t < b` and `x(t) = 0` for every `t ≥ b`. Negative drift at an arbitrary volume is
not assumed. -/
public theorem smallVolume_firstZero {r K loss : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hloss : 0 < loss) : ∃ d > 0, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth r K loss) a x → x a ∈ Ioo 0 d →
    ∃ b ∈ Ioc a (a + 6 * (x a) ^ (1 / 3 : ℝ) / loss),
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ∈ Ici b, x t = 0 :=
  smallVolume_firstZero_of_real hK hloss

/-- **Upper barrier invariance for adjusted Gompertz surface-loss growth.** Let $r, \mathrm{loss},
\delta, a \in \mathbb{R}$ and $K, b > 0$ satisfy $r \log(K / b) - \mathrm{loss}\, b^{-1/3} \le
\delta$. Every nonnegative forward solution of $x' = r x \log(K / x) - \mathrm{loss}\, x^{2/3}
- \delta x$ from time $a$ starting in $[0, b]$ stays in $[0, b]$ for all $t \ge a$.

Source: derived here. -/
public theorem adjustedGrowth_forwardInvariant_of_barrier {r K loss δ b a : ℝ}
    (hK : 0 < K) (hb : 0 < b)
    (hbar : r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ) ≤ δ) (x : ℝ → ℝ)
    (hx : IsForwardVolume (fun v ↦ growth r K loss v - δ * v) a x) (hstart : x a ∈ Icc 0 b) :
    MapsTo x (Ici a) (Icc 0 b) :=
  upper_barrier_of_hasDerivAt hb ((adjusted_growth_nonpos_iff hb r K loss δ).mpr hbar)
    (fun _ hv ↦ adjustedGrowth_hasDerivAt hK hv)
    (adjustedGrowth_deriv_continuousOn r K loss δ hK) hx hstart

-- Fixed wanted statement; `hr`, `hloss`, `hδ` are unused because
-- `adjustedGrowth_forwardInvariant_of_barrier` does not require them.
set_option linter.unusedVariables false in
/-- Proposition 2, upper barrier: let `r,K,loss,b > 0` and `δ ≥ 0` with
`δ ≥ r log(K/b) − loss b^(−1/3)`. A nonnegative forward solution of
`x′ = growth(r,K,loss,x) − δ x` starting in `[0,b]` stays in `[0,b]` at every later time.
The hypothesis includes equality and says nothing about trajectories starting above `b`. -/
public theorem adjustedGrowth_forwardInvariant {r K loss δ b a : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hloss : 0 < loss) (hδ : 0 ≤ δ) (hb : 0 < b)
    (hbar : r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ) ≤ δ) (x : ℝ → ℝ)
    (hx : IsForwardVolume (fun v ↦ growth r K loss v - δ * v) a x) (hstart : x a ∈ Icc 0 b) :
    MapsTo x (Ici a) (Icc 0 b) :=
  adjustedGrowth_forwardInvariant_of_barrier hK hb hbar x hx hstart

/-- **Uniform gap below carrying capacity for any real growth rate.** Let $r \in \mathbb{R}$,
$K > 0$, and $\mathrm{loss} > 0$. Then there exists $d \in (0, K)$ such that for every
nonnegative forward solution $x$ of $x' = r x \log(K / x) - \mathrm{loss}\, x^{2/3}$ from time
$a$ with $0 < x(a) < K$, there is $b \ge a$ with $x(t) \le K - d$ for all $t \ge b$.

Source: derived here. -/
public theorem eventually_below_capacity_of_real {r K loss : ℝ} (hK : 0 < K)
    (hloss : 0 < loss) : ∃ d ∈ Ioo 0 K, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth r K loss) a x → x a ∈ Ioo 0 K →
    ∃ b ≥ a, ∀ t ≥ b, x t ≤ K - d := by
  let c := loss * K ^ (2 / 3 : ℝ) / 2
  have hc : 0 < c := by positivity
  have hgK : growth r K loss K = -2 * c := by
    simp only [growth, div_self hK.ne', Real.log_one, mul_zero, zero_sub, c]
    ring
  have hcontK : ContinuousAt (growth r K loss) K := by
    have h := (adjustedGrowth_hasDerivAt (r := r) (loss := loss) (δ := 0) hK hK).continuousAt
    simpa using h
  have hev : ∀ᶠ v in 𝓝 K, growth r K loss v < -c :=
    hcontK.eventually (Iio_mem_nhds (by linarith : growth r K loss K < -c))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεp⟩ := hev
  let d := min (ε / 2) (K / 2)
  have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
  have hd_lt : d < K := (min_le_right _ _).trans_lt (by linarith)
  have hKd_pos : 0 < K - d := by linarith
  have hdrift : ∀ v ∈ Icc (K - d) K, growth r K loss v ≤ -c := by
    intro v hv
    apply (hεp (y := v) _).le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv.2)]
    have : d ≤ ε / 2 := min_le_left _ _
    linarith [hv.1]
  have hbar_Kd : r * Real.log (K / (K - d)) - loss * (K - d) ^ (-1 / 3 : ℝ) ≤ 0 := by
    rw [← adjusted_growth_nonpos_iff hKd_pos r K loss 0]
    simpa using (hdrift (K - d) ⟨le_rfl, by linarith⟩).trans (by linarith)
  have hbar_K : r * Real.log (K / K) - loss * K ^ (-1 / 3 : ℝ) ≤ 0 := by
    rw [← adjusted_growth_nonpos_iff hK r K loss 0]
    simpa using (hdrift K ⟨by linarith, le_rfl⟩).trans (by linarith)
  refine ⟨d, ⟨hd_pos, hd_lt⟩, fun a x hx hxa ↦ ?_⟩
  have hx_adj : IsForwardVolume (fun v ↦ growth r K loss v - 0 * v) a x := by
    simpa using hx
  have hle_K : ∀ t ≥ a, x t ≤ K := fun t ht ↦
    (adjustedGrowth_forwardInvariant_of_barrier hK hK hbar_K x hx_adj
      ⟨hxa.1.le, hxa.2.le⟩ ht).2
  -- Show there exists `b ≥ a` with `x b ≤ K - d`.
  have hex : ∃ b ≥ a, x b ≤ K - d := by
    by_contra hno
    push Not at hno
    let T := a + d / c + 1
    have haT : a < T := by have : 0 < d / c := div_pos hd_pos hc; linarith
    let u : ℝ → ℝ := fun t ↦ x t + c * (t - a)
    have hu_cont : ContinuousOn u (Icc a T) :=
      ((continuousOn_of_isForwardVolume hx).mono Icc_subset_Ici_self).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hu_anti : AntitoneOn u (Icc a T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ growth r K loss (x t) + c) (convex_Icc a T) hu_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have hlin : HasDerivAt (fun z ↦ c * (z - a)) c t := by
          simpa using ((hasDerivAt_id t).sub_const a).const_mul c
        exact ((hasDerivAt_of_isForwardVolume hx ht.1).add hlin).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h1 := hdrift (x t) ⟨(hno t ht.1.le).le, hle_K t ht.1.le⟩
        linarith
    have hle := hu_anti ⟨le_rfl, haT.le⟩ ⟨haT.le, le_rfl⟩ haT.le
    have hT_gt : K - d < x T := hno T haT.le
    have hmul : c * (T - a) = d + c := by simp only [T]; field_simp [hc.ne']; ring
    simp only [u, sub_self, mul_zero, add_zero, hmul] at hle
    linarith [hxa.2]
  obtain ⟨b, hba, hxb⟩ := hex
  refine ⟨b, hba, fun t htb ↦ ?_⟩
  have hxb_fwd : IsForwardVolume (fun v ↦ growth r K loss v - 0 * v) b x := fun s hs ↦
    ⟨(hx s (hba.trans hs)).1, by
      simpa using (hx s (hba.trans hs)).2.mono (Ici_subset_Ici.mpr hba)⟩
  exact (adjustedGrowth_forwardInvariant_of_barrier hK hKd_pos hbar_Kd x hxb_fwd
    ⟨(hx b hba).1, hxb⟩ htb).2

-- Fixed wanted statement; `hr` is unused because `eventually_below_capacity_of_real`
-- holds for all `r : ℝ`.
set_option linter.unusedVariables false in
/-- Theorem 2.1(ii). Let `r > 0`, `K > 0` and `loss > 0`. Then there is a gap `d` with
`0 < d < K`, depending only on `r`, `K` and `loss`, with the following property. Let `a` be a
real time and let `x` be a nonnegative forward solution of `x′ = r x log(K/x) − loss x^(2/3)`
from `a`: for every `t ≥ a`, `x(t) ≥ 0` and `x′(t) = r x(t) log(K/x(t)) − loss x(t)^(2/3)`
(with value `0` at `x(t) = 0`), with the derivative taken within `[a,∞)`. If `0 < x(a) < K`,
then there is a time `b ≥ a`, depending on the solution, such that `x(t) ≤ K − d` for every
`t ≥ b`. -/
public theorem eventually_below_capacity {r K loss : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hloss : 0 < loss) : ∃ d ∈ Ioo 0 K, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth r K loss) a x → x a ∈ Ioo 0 K →
    ∃ b ≥ a, ∀ t ≥ b, x t ≤ K - d :=
  eventually_below_capacity_of_real hK hloss

/-- Theorem 4.1, equation (4.2). Let `r ≠ 0`, `κ ≥ 0`, `v₀ > 0` and let `a` be a real time.
Write `rootProfile(r, κ, v₀, s) = (v₀^(1/3) − κ/r) exp(rs/3) + κ/r` and define the shifted
profile `φ(t) = (max(0, rootProfile(r, κ, v₀, t − a)))³`. Then `φ(a) = v₀`, and `φ` is a
nonnegative forward solution of `x′ = r x − κ x^(2/3)` from `a`: for every `t ≥ a`,
`φ(t) ≥ 0` and `φ′(t) = r φ(t) − κ φ(t)^(2/3)`, with the derivative taken within `[a,∞)`,
including at any time where `φ` first reaches zero. Moreover, every nonnegative forward
solution `x` of `x′ = r x − κ x^(2/3)` from `a` with `x(a) = v₀` satisfies `x(t) = φ(t)` for
every `t ≥ a`; nothing is claimed before `a`. Zero surface loss `κ = 0` is allowed, as in
Table 1. Finite extinction, Theorem 4.1(i) and (ii), is stated separately with `κ > 0`. -/
public theorem earlyGrowth_absorbedProfile {r κ v₀ : ℝ} (hr : r ≠ 0) (hκ : 0 ≤ κ)
    (hv₀ : 0 < v₀) (a : ℝ) :
    let φ := fun t : ℝ ↦ (max 0 (rootProfile r κ v₀ (t - a))) ^ 3
    φ a = v₀ ∧ IsForwardVolume (earlyGrowth r κ) a φ ∧
      ∀ x, x a = v₀ → IsForwardVolume (earlyGrowth r κ) a x → EqOn x φ (Ici a) := by
  intro φ
  let u : ℝ → ℝ := fun t ↦ rootProfile r κ v₀ (t - a)
  have hu_a : u a = v₀ ^ (1 / 3 : ℝ) := by simp [u, rootProfile_zero]
  have hφ_a : φ a = v₀ := by
    simp only [φ, sub_self, rootProfile_zero, max_eq_right (Real.rpow_nonneg hv₀.le _),
      ← Real.rpow_mul_natCast hv₀.le]
    norm_num
  have hφ_fwd : IsForwardVolume (earlyGrowth r κ) a φ := by
    intro t _
    refine ⟨pow_nonneg (le_max_left _ _) 3, ?_⟩
    have hdu : HasDerivAt u ((r * u t - κ) / 3) t := hasDerivAt_rootProfile r κ v₀ a t hr
    have hda : HasDerivAt φ (earlyGrowth r κ (φ t)) t := by
      rcases lt_trichotomy (u t) 0 with hneg | hzero | hpos
      · have hev : φ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hdu.continuousAt.eventually (Iio_mem_nhds hneg)] with s hs
          simp [φ, u, max_eq_left hs.le]
        have hφ0 : φ t = 0 := by simp [φ, u, max_eq_left hneg.le]
        rw [hφ0, show earlyGrowth r κ 0 = 0 by simp [earlyGrowth]]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · have hφ0 : φ t = 0 := by simp [φ, u, hzero]
        rw [hφ0, show earlyGrowth r κ 0 = 0 by simp [earlyGrowth],
          hasDerivAt_iff_tendsto_slope_zero]
        have hslope_u := hasDerivAt_iff_tendsto_slope_zero.mp hdu
        have hzero_u : Tendsto (fun s : ℝ ↦ u (t + s)) (𝓝[≠] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun s : ℝ ↦ u (t + s)) 0 :=
            ContinuousAt.comp (f := fun s : ℝ ↦ t + s) (g := u)
              (by simpa using hdu.continuousAt) (by fun_prop)
          have ht0 : Tendsto (fun s : ℝ ↦ u (t + s)) (𝓝 0) (𝓝 0) := by
            simpa [add_zero, hzero] using hc.tendsto
          exact ht0.mono_left nhdsWithin_le_nhds
        have hprod : Tendsto (fun s : ℝ ↦ |s⁻¹ * (u (t + s) - u t)| * |u (t + s)| ^ 2)
            (𝓝[≠] 0) (𝓝 0) := by
          have h1 := (hslope_u.norm).mul (hzero_u.norm.pow 2)
          simpa [Real.norm_eq_abs, smul_eq_mul] using h1
        refine squeeze_zero_norm' ?_ hprod
        filter_upwards [self_mem_nhdsWithin] with s _
        rw [Real.norm_eq_abs, hφ0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
        have hmax_le : max 0 (u (t + s)) ≤ |u (t + s)| := max_le (abs_nonneg _) (le_abs_self _)
        have hpow_le : max 0 (u (t + s)) ^ 3 ≤ |u (t + s)| ^ 3 :=
          pow_le_pow_left₀ (le_max_left _ _) hmax_le 3
        have habs_φ : |φ (t + s)| = max 0 (u (t + s)) ^ 3 :=
          abs_of_nonneg (pow_nonneg (le_max_left _ _) 3)
        rw [habs_φ]
        calc
          |s|⁻¹ * max 0 (u (t + s)) ^ 3 ≤ |s|⁻¹ * |u (t + s)| ^ 3 :=
            mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (abs_nonneg _))
          _ = |s⁻¹ * (u (t + s) - u t)| * |u (t + s)| ^ 2 := by
            rw [hzero, sub_zero, abs_mul, abs_inv]; ring
      · have hev : φ =ᶠ[𝓝 t] fun s ↦ (u s) ^ 3 := by
          filter_upwards [hdu.continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
          simp [φ, u, max_eq_right hs.le]
        have hd3 : HasDerivAt (fun s ↦ (u s) ^ 3) (3 * (u t) ^ 2 * ((r * u t - κ) / 3)) t := by
          simpa using hdu.fun_pow 3
        refine (hd3.congr_of_eventuallyEq hev).congr_deriv ?_
        have hφt : φ t = (u t) ^ 3 := by simp [φ, u, max_eq_right hpos.le]
        rw [hφt, earlyGrowth, ← Real.rpow_natCast (u t) 3, ← Real.rpow_mul hpos.le]
        have h2 : (3 : ℝ) * (2 / 3 : ℝ) = 2 := by norm_num
        simp only [Nat.cast_ofNat, h2, Real.rpow_two]
        have h3 : (u t) ^ (3 : ℝ) = (u t) ^ 3 := Real.rpow_natCast (u t) 3
        rw [h3]
        ring
    exact hda.hasDerivWithinAt
  refine ⟨hφ_a, hφ_fwd, fun x hxa hx ↦ ?_⟩
  -- Uniqueness: separate `κ = 0` and `κ > 0`.
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · -- `κ = 0`: `x' = r x`
    intro t ht
    have hφ_eq : φ t = v₀ * Real.exp (r * (t - a)) := by
      have hu_pos : 0 < u t := by
        simp only [u, rootProfile, zero_div, sub_zero, add_zero]
        exact mul_pos (Real.rpow_pos_of_pos hv₀ _) (Real.exp_pos _)
      have h3 : (1 / 3 : ℝ) * (3 : ℕ) = 1 := by norm_num
      change max 0 (u t) ^ 3 = v₀ * Real.exp (r * (t - a))
      rw [max_eq_right hu_pos.le]
      simp only [u, rootProfile, zero_div, sub_zero, add_zero, mul_pow,
        ← Real.rpow_mul_natCast hv₀.le, h3, Real.rpow_one, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hφ_eq]
    rcases eq_or_lt_of_le ht with rfl | hat
    · simp [hxa]
    · let g : ℝ → ℝ := fun s ↦ x s * Real.exp (-r * (s - a))
      have hg_cont : ContinuousOn g (Icc a t) :=
        ((continuousOn_of_isForwardVolume hx).mono Icc_subset_Ici_self).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      have hg_deriv : ∀ s ∈ Ioo a t, HasDerivAt g 0 s := by
        intro s hs
        have hdx := hasDerivAt_of_isForwardVolume hx hs.1
        have hexp : HasDerivAt (fun z ↦ Real.exp (-r * (z - a)))
            (-r * Real.exp (-r * (s - a))) s := by
          have hlin : HasDerivAt (fun z ↦ -r * (z - a)) (-r) s := by
            simpa using ((hasDerivAt_id s).sub_const a).const_mul (-r)
          convert hlin.exp using 1; ring
        convert hdx.mul hexp using 1
        simp [earlyGrowth]; ring
      have hg_const : g t = g a := eq_of_hasDerivAt_zero hat.le hg_cont hg_deriv
      simp only [g, sub_self, mul_zero, Real.exp_zero, mul_one, hxa] at hg_const
      calc
        x t = x t * Real.exp (-r * (t - a)) * Real.exp (r * (t - a)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
        _ = v₀ * Real.exp (r * (t - a)) := by rw [hg_const]
  · -- `κ > 0`: first establish uniqueness on any interval `[a, T]` where `x > 0`.
    have huniq_pos : ∀ T ≥ a, (∀ s ∈ Ico a T, 0 < x s) →
        ∀ s ∈ Icc a T, (x s) ^ (1 / 3 : ℝ) = u s := by
      intro T hT hpos s hs
      rcases eq_or_lt_of_le hs.1 with rfl | has
      · rw [hxa, hu_a]
      · let w : ℝ → ℝ := fun z ↦ ((x z) ^ (1 / 3 : ℝ) - u z) * Real.exp (-r * (z - a) / 3)
        have hw_cont : ContinuousOn w (Icc a s) := by
          have h1 : ContinuousOn (fun z ↦ (x z) ^ (1 / 3 : ℝ)) (Icc a s) :=
            (Real.continuous_rpow_const (by norm_num)).comp_continuousOn
              ((continuousOn_of_isForwardVolume hx).mono (fun _ hz ↦ hz.1))
          have h2 : ContinuousOn u (Icc a s) := fun z _ ↦
            (hasDerivAt_rootProfile r κ v₀ a z hr).continuousAt.continuousWithinAt
          exact (h1.sub h2).mul
            (Real.continuous_exp.comp
              ((continuous_const.mul
                (continuous_id.sub continuous_const)).div_const 3)).continuousOn
        have hw_deriv : ∀ z ∈ Ioo a s, HasDerivAt w 0 z := by
          intro z hz
          have hxz_pos : 0 < x z := hpos z ⟨hz.1.le, hz.2.trans_le hs.2⟩
          have hdx13 : HasDerivAt (fun y ↦ (x y) ^ (1 / 3 : ℝ))
              ((r * (x z) ^ (1 / 3 : ℝ) - κ) / 3) z :=
            (earlyGrowth_cubeRoot_derivative hx hz.1.le hxz_pos).hasDerivAt (Ici_mem_nhds hz.1)
          have hdu := hasDerivAt_rootProfile r κ v₀ a z hr
          have hexp : HasDerivAt (fun y ↦ Real.exp (-r * (y - a) / 3))
              ((-r / 3) * Real.exp (-r * (z - a) / 3)) z := by
            have hlin : HasDerivAt (fun y ↦ -r * (y - a) / 3) (-r / 3) z :=
              ((((hasDerivAt_id z).sub_const a).const_mul (-r)).div_const 3).congr_deriv (by ring)
            exact hlin.exp.congr_deriv (by ring)
          exact ((hdx13.sub hdu).mul hexp).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
        have hw_const : w s = w a := eq_of_hasDerivAt_zero has.le hw_cont hw_deriv
        have hwa : w a = 0 := by simp [w, hxa, hu_a]
        rw [hwa] at hw_const
        have hsub0 : (x s) ^ (1 / 3 : ℝ) - u s = 0 :=
          (mul_eq_zero.mp hw_const).resolve_right (Real.exp_pos _).ne'
        linarith
    -- Zero absorption for `earlyGrowth r κ` with `κ > 0`.
    have habsorb : ∃ d > 0, ∀ v ∈ Ioo 0 d, earlyGrowth r κ v ≤ 0 := by
      rcases lt_or_gt_of_ne hr with hrn | hrp
      · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
        unfold earlyGrowth
        have h1 : r * v < 0 := mul_neg_of_neg_of_pos hrn hv.1
        have h2 : 0 ≤ κ * v ^ (2 / 3 : ℝ) := mul_nonneg hκ_pos.le (Real.rpow_nonneg hv.1.le _)
        linarith
      · refine ⟨(κ / (2 * r)) ^ 3, by positivity, fun v hv ↦ ?_⟩
        have hv13 : v ^ (1 / 3 : ℝ) < κ / (2 * r) := by
          have h1 : v ^ (1 / 3 : ℝ) < ((κ / (2 * r)) ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_lt_rpow hv.1.le hv.2 (by norm_num)
          rwa [← Real.rpow_natCast (κ / (2 * r)) 3, ← Real.rpow_mul (by positivity),
            show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        have hpow : v ^ (2 / 3 : ℝ) * v ^ (1 / 3 : ℝ) = v := by
          rw [← Real.rpow_add hv.1]; norm_num
        unfold earlyGrowth
        have hmul : r * v ^ (1 / 3 : ℝ) < κ := by
          have : r * v ^ (1 / 3 : ℝ) < r * (κ / (2 * r)) := mul_lt_mul_of_pos_left hv13 hrp
          have h2 : r * (κ / (2 * r)) = κ / 2 := by field_simp [hrp.ne']
          linarith
        calc
          r * v - κ * v ^ (2 / 3 : ℝ) = v ^ (2 / 3 : ℝ) * (r * v ^ (1 / 3 : ℝ) - κ) := by
            conv_lhs => arg 1; rhs; rw [← hpow]
            ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hv.1.le _) (by linarith)
    obtain ⟨d, hd, hfd⟩ := habsorb
    intro t ht
    by_cases hall : ∀ s ∈ Icc a t, 0 < x s
    · have h13 := huniq_pos t ht (fun s hs ↦ hall s ⟨hs.1, hs.2.le⟩) t ⟨ht, le_rfl⟩
      have hu_pos : 0 < u t := h13 ▸ Real.rpow_pos_of_pos (hall t ⟨ht, le_rfl⟩) _
      have hφt : φ t = (u t) ^ 3 := by simp [φ, u, max_eq_right hu_pos.le]
      rw [hφt, ← h13, ← Real.rpow_mul_natCast (hall t ⟨ht, le_rfl⟩).le]
      norm_num
    · push Not at hall
      obtain ⟨t₁, ht₁, hxt₁_le⟩ := hall
      have hxt₁ : x t₁ = 0 := le_antisymm hxt₁_le (hx t₁ ht₁.1).1
      let S : Set ℝ := {s ∈ Icc a t | x s = 0}
      have hSne : S.Nonempty := ⟨t₁, ht₁, hxt₁⟩
      have hSbdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
      let b := sInf S
      have hcont : ContinuousOn x (Icc a t) :=
        (continuousOn_of_isForwardVolume hx).mono (fun _ hs ↦ hs.1)
      have hcl : IsClosed (Icc a t ∩ x ⁻¹' {0}) :=
        hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hb_mem : b ∈ S := hcl.csInf_mem hSne hSbdd
      have hpos_before : ∀ s ∈ Ico a b, 0 < x s := by
        intro s hs
        have hne : x s ≠ 0 := fun h0 ↦
          not_lt.mpr (csInf_le hSbdd ⟨⟨hs.1, hs.2.le.trans hb_mem.1.2⟩, h0⟩) hs.2
        exact lt_of_le_of_ne (hx s hs.1).1 (Ne.symm hne)
      have hub : u b = 0 := by
        have h13 := huniq_pos b hb_mem.1.1 hpos_before b ⟨hb_mem.1.1, le_rfl⟩
        rw [hb_mem.2, Real.zero_rpow (by norm_num)] at h13
        exact h13.symm
      have hxt0 : x t = 0 := eq_zero_of_hit_zero hx hd hfd hb_mem.1.1 hb_mem.2 t hb_mem.1.2
      have hut_le : u t ≤ 0 := by
        rcases eq_or_lt_of_le hb_mem.1.2 with hbt | hbt
        · rw [← hbt]; exact hub.le
        · exact (rootProfile_neg_of_eq_zero hr hκ_pos hub (by linarith)).le
      simp [φ, u, hxt0, max_eq_left hut_le]

/-- Theorem 4.1(i). Let `r < 0`, `κ > 0`, let `a` be a real time and let `x` be a nonnegative
forward solution of `x′ = r x − κ x^(2/3)` from `a`: for every `t ≥ a`, `x(t) ≥ 0` and
`x′(t) = r x(t) − κ x(t)^(2/3)`, with the derivative taken within `[a,∞)`. Suppose `x(a) > 0`
and put `b = a + (3/|r|) log(1 + |r| x(a)^(1/3)/κ)`. Then `a < b`, `x` is strictly decreasing
on `[a,b]`, `x(t) > 0` for `a ≤ t < b`, and `x(t) = 0` for every `t ≥ b`. -/
public theorem earlyGrowth_negativeRate_extinction {r κ a : ℝ} (hr : r < 0) (hκ : 0 < κ)
    (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth r κ) a x) (hstart : 0 < x a) :
    let b := a + 3 / |r| * Real.log (1 + |r| * (x a) ^ (1 / 3 : ℝ) / κ)
    a < b ∧ StrictAntiOn x (Icc a b) ∧ (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ≥ b, x t = 0 := by
  intro b
  have hprof := (earlyGrowth_absorbedProfile hr.ne hκ.le hstart a).2.2 x rfl hx
  have habs : |r| = -r := abs_of_neg hr
  have h1 : 0 < |r| * (x a) ^ (1 / 3 : ℝ) / κ :=
    div_pos (mul_pos (abs_pos.mpr hr.ne) (Real.rpow_pos_of_pos hstart _)) hκ
  have hab : a < b := by
    have hlog : 0 < Real.log (1 + |r| * (x a) ^ (1 / 3 : ℝ) / κ) :=
      Real.log_pos (by linarith)
    have hpos : 0 < 3 / |r| * Real.log (1 + |r| * (x a) ^ (1 / 3 : ℝ) / κ) :=
      mul_pos (div_pos (by norm_num) (abs_pos.mpr hr.ne)) hlog
    linarith
  let u : ℝ → ℝ := fun t ↦ rootProfile r κ (x a) (t - a)
  have hcoef : 0 < (x a) ^ (1 / 3 : ℝ) - κ / r := by
    have h1' : 0 < (x a) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hstart _
    have h2' : κ / r < 0 := div_neg_of_pos_of_neg hκ hr
    linarith
  have hu_anti : StrictAnti u := by
    intro s t hst
    dsimp only [u, rootProfile]
    have hexp : Real.exp (r * (t - a) / 3) < Real.exp (r * (s - a) / 3) := by
      rw [Real.exp_lt_exp]; nlinarith
    nlinarith
  have hub : u b = 0 := by
    unfold u rootProfile
    have hba : r * (b - a) / 3 = -Real.log (1 + |r| * (x a) ^ (1 / 3 : ℝ) / κ) := by
      simp only [b, habs]
      field_simp [hr.ne]
      ring
    rw [hba, Real.exp_neg, Real.exp_log (by linarith), habs]
    have hpos13 : 0 < (x a) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hstart _
    generalize (x a) ^ (1 / 3 : ℝ) = v at hpos13 ⊢
    have hne : κ - v * r ≠ 0 := by nlinarith
    have hden_ne : 1 + -r * v / κ ≠ 0 := by
      have : 0 < -r * v / κ := div_pos (by nlinarith) hκ
      linarith
    field_simp [hr.ne, hκ.ne', hden_ne]
    linear_combination -κ * mul_inv_cancel₀ hne
  refine ⟨hab, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    rw [hprof hs.1, hprof ht.1]
    have hus : 0 ≤ u s := hub ▸ (hu_anti.antitone hs.2)
    have hut : 0 ≤ u t := hub ▸ (hu_anti.antitone ht.2)
    change max 0 (u t) ^ 3 < max 0 (u s) ^ 3
    rw [max_eq_right hus, max_eq_right hut]
    exact pow_lt_pow_left₀ (hu_anti hst) hut (by norm_num)
  · intro t ht
    rw [hprof ht.1]
    have hut : 0 < u t := hub ▸ hu_anti ht.2
    change 0 < max 0 (u t) ^ 3
    rw [max_eq_right hut.le]
    positivity
  · intro t htb
    rw [hprof (hab.le.trans htb)]
    have hut : u t ≤ 0 := hub ▸ hu_anti.antitone htb
    change max 0 (u t) ^ 3 = 0
    simp [max_eq_left hut]

/-- Theorem 4.1(ii). Let `r > 0`, `κ > 0`, let `a` be a real time and let `x` be a nonnegative
forward solution of `x′ = r x − κ x^(2/3)` from `a`: for every `t ≥ a`, `x(t) ≥ 0` and
`x′(t) = r x(t) − κ x(t)^(2/3)`, with the derivative taken within `[a,∞)`. Suppose `x(a) > 0`
and put `v* = (κ/r)³`. If `x(a) < v*`, then there is `b > a` such that `x` is strictly
decreasing on `[a,b]`, `x(t) > 0` for `a ≤ t < b`, and `x(t) = 0` for every `t ≥ b`. If
`x(a) = v*`, then `x(t) = v*` for every `t ≥ a`. If `x(a) > v*`, then `x` is strictly
increasing on `[a,∞)`. -/
public theorem earlyGrowth_positiveRate_threshold {r κ a : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth r κ) a x) (hstart : 0 < x a) :
    let vStar := (κ / r) ^ 3
    (x a < vStar → ∃ b > a, StrictAntiOn x (Icc a b) ∧
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ≥ b, x t = 0) ∧
    (x a = vStar → ∀ t ≥ a, x t = vStar) ∧
    (vStar < x a → StrictMonoOn x (Ici a)) := by
  intro vStar
  have hprof := (earlyGrowth_absorbedProfile hr.ne' hκ.le hstart a).2.2 x rfl hx
  let u : ℝ → ℝ := fun t ↦ rootProfile r κ (x a) (t - a)
  have hkr : 0 < κ / r := div_pos hκ hr
  have hv13 : vStar ^ (1 / 3 : ℝ) = κ / r := by
    simp only [vStar, ← Real.rpow_natCast (κ / r) 3, ← Real.rpow_mul hkr.le]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have h13_lt : (x a) ^ (1 / 3 : ℝ) < κ / r := by
      rw [← hv13]
      exact Real.rpow_lt_rpow hstart.le hlt (by norm_num)
    have hcoef : (x a) ^ (1 / 3 : ℝ) - κ / r < 0 := by linarith
    have hden : 0 < κ / r - (x a) ^ (1 / 3 : ℝ) := by linarith
    let b := a + 3 / r * Real.log ((κ / r) / (κ / r - (x a) ^ (1 / 3 : ℝ)))
    have hratio : 1 < (κ / r) / (κ / r - (x a) ^ (1 / 3 : ℝ)) := by
      rw [one_lt_div hden]
      have : 0 < (x a) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hstart _
      linarith
    have hab : a < b := by
      have : 0 < 3 / r * Real.log ((κ / r) / (κ / r - (x a) ^ (1 / 3 : ℝ))) :=
        mul_pos (div_pos (by norm_num) hr) (Real.log_pos hratio)
      linarith
    have hu_anti : StrictAnti u := by
      intro s t hst
      dsimp only [u, rootProfile]
      have hexp : Real.exp (r * (s - a) / 3) < Real.exp (r * (t - a) / 3) := by
        rw [Real.exp_lt_exp]; nlinarith
      nlinarith
    have hub : u b = 0 := by
      unfold u rootProfile
      have hba : r * (b - a) / 3 = Real.log ((κ / r) / (κ / r - (x a) ^ (1 / 3 : ℝ))) := by
        simp only [b]; field_simp [hr.ne']; ring
      rw [hba, Real.exp_log (div_pos hkr hden)]
      have hne : κ - (x a) ^ (1 / 3 : ℝ) * r ≠ 0 := by
        have hlt_kr : (x a) ^ (1 / 3 : ℝ) * r < κ := (lt_div_iff₀ hr).mp h13_lt
        linarith
      field_simp [hr.ne', hden.ne', hne]
      ring
    refine ⟨b, hab, ?_, ?_, ?_⟩
    · intro s hs t ht hst
      rw [hprof hs.1, hprof ht.1]
      have hus : 0 ≤ u s := hub ▸ hu_anti.antitone hs.2
      have hut : 0 ≤ u t := hub ▸ hu_anti.antitone ht.2
      change max 0 (u t) ^ 3 < max 0 (u s) ^ 3
      rw [max_eq_right hus, max_eq_right hut]
      exact pow_lt_pow_left₀ (hu_anti hst) hut (by norm_num)
    · intro t ht
      rw [hprof ht.1]
      have hut : 0 < u t := hub ▸ hu_anti ht.2
      change 0 < max 0 (u t) ^ 3
      rw [max_eq_right hut.le]
      positivity
    · intro t htb
      rw [hprof (hab.le.trans htb)]
      have hut : u t ≤ 0 := hub ▸ hu_anti.antitone htb
      change max 0 (u t) ^ 3 = 0
      simp [max_eq_left hut]
  · intro heq t ht
    rw [hprof ht]
    have h13 : (x a) ^ (1 / 3 : ℝ) = κ / r := heq ▸ hv13
    have hut : u t = κ / r := by
      dsimp only [u, rootProfile]
      rw [h13]
      ring
    change max 0 (u t) ^ 3 = vStar
    rw [hut, max_eq_right hkr.le]
  · intro hgt
    have h13_gt : κ / r < (x a) ^ (1 / 3 : ℝ) := by
      rw [← hv13]
      exact Real.rpow_lt_rpow (by positivity) hgt (by norm_num)
    have hcoef : 0 < (x a) ^ (1 / 3 : ℝ) - κ / r := by linarith
    have hu_mono : StrictMono u := by
      intro s t hst
      dsimp only [u, rootProfile]
      have hexp : Real.exp (r * (s - a) / 3) < Real.exp (r * (t - a) / 3) := by
        rw [Real.exp_lt_exp]; nlinarith
      nlinarith
    have hu_pos : ∀ t ≥ a, 0 < u t := fun t ht ↦ by
      have hua : 0 < u a := by
        simp only [u, sub_self, rootProfile_zero]
        exact Real.rpow_pos_of_pos hstart _
      exact lt_of_lt_of_le hua (hu_mono.monotone ht)
    intro s hs t ht hst
    rw [hprof hs, hprof ht]
    change max 0 (u s) ^ 3 < max 0 (u t) ^ 3
    rw [max_eq_right (hu_pos s hs).le, max_eq_right (hu_pos t ht).le]
    exact pow_lt_pow_left₀ (hu_mono hst) (hu_pos s hs).le (by norm_num)

/-- The state identity in Theorem 4.4, with existence and uniqueness. Let `T > 0`, let `v₀` be
any real initial value, let `ψ` be continuous on `[0,T]`, and let `u` be admissible: `u` is
integrable on `[0,T]`, `0 ≤ u(t) ≤ cap` for almost every `t ∈ [0,T]`, and
`∫_[0,T] u(t) dt ≤ budget`. Then the profile `φ(t) = v₀ exp(−∫_[0,t] ψ(s)u(s) ds)`, with the
Lebesgue integral over `[0,t]`, is a controlled state: `φ(0) = v₀`, `φ` is absolutely
continuous on `[0,T]`, and `φ′(t) = −ψ(t)u(t)φ(t)` for almost every `t ∈ [0,T]`. Every path
`x` with `x(0) = v₀` that is absolutely continuous on `[0,T]` and satisfies
`x′(t) = −ψ(t)u(t)x(t)` for almost every `t ∈ [0,T]` agrees with `φ` on `[0,T]`. In
particular its terminal state is `x(T) = terminalVolume T v₀ ψ u = v₀ exp(−∫_[0,T] ψu)`. -/
public theorem controlledVolume_terminal {T cap budget : ℝ} (hT : 0 < T)
    (v₀ : ℝ) {u ψ : ℝ → ℝ} (hu : AdmissibleControl T cap budget u)
    (hψ : ContinuousOn ψ (Icc 0 T)) :
    let φ := fun t ↦ terminalVolume t v₀ ψ u
    IsControlledState T v₀ ψ u φ ∧ ∀ x, IsControlledState T v₀ ψ u x → EqOn x φ (Icc 0 T) := by
  intro φ
  let f : ℝ → ℝ := fun s ↦ ψ s * u s
  have hf_int : IntegrableOn f (Icc 0 T) := by
    simpa only [f, mul_comm] using hu.1.mul_continuousOn hψ isCompact_Icc
  have hf_iint : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf_int
  let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hg_eq : ∀ t ≥ 0, (∫ s in Icc 0 t, f s) = g t := fun t ht ↦ by
    dsimp only [g]
    rw [intervalIntegral.integral_of_le ht, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T :=
    hf_iint.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  have hg_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt g (f t) t := by
    have h1 := hf_iint.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h1] with t ht ht_mem
    exact ht (by rwa [uIcc_of_le hT.le]) 0 left_mem_uIcc
  have hexp_neg_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-g t)) 0 T := by
    obtain ⟨M, hM⟩ := hg_ac.exists_bound
    have hlip : LipschitzOnWith (Real.nnabs (Real.exp M)) (fun y ↦ Real.exp (-y))
        (Icc (-M) M) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun y ↦ -Real.exp (-y)) (convex_Icc (-M) M)
        (fun y _ ↦ (((hasDerivAt_id y).neg.exp).congr_deriv (by simp)).hasDerivWithinAt) ?_
      intro y hy
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_nnabs,
        abs_of_pos (Real.exp_pos M), abs_neg, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [hy.1])
    refine hlip.comp_absolutelyContinuousOnInterval (fun t ht ↦ ?_) hg_ac
    have h1 := hM t ht
    rw [Real.norm_eq_abs, abs_le] at h1
    exact h1
  have hφ_eq_on : EqOn φ (fun t ↦ v₀ * Real.exp (-g t)) (uIcc 0 T) := by
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    simp only [φ, terminalVolume, f, hg_eq t ht.1]
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 T :=
    (hexp_neg_ac.const_mul v₀).congr (fun t ht ↦ (hφ_eq_on ht).symm)
  have hφ_0 : φ 0 = v₀ := by
    simp [φ, terminalVolume, Icc_self]
  have hφ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt φ (-(ψ t * u t) * φ t) t := by
    have hIoo : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T := by
      have hsub : Ioo 0 T =ᵐ[volume] Icc 0 T := Ioo_ae_eq_Icc
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
      have hT' : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [h0, hT'] with t ht0 htT ht
      exact ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 htT⟩
    filter_upwards [hg_deriv, hIoo] with t hgt ht_oo
    have hev : φ =ᶠ[𝓝 t] fun s ↦ v₀ * Real.exp (-g s) := by
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
      exact hφ_eq_on (by rw [uIcc_of_le hT.le]; exact ⟨hs.1.le, hs.2.le⟩)
    have hd : HasDerivAt (fun s ↦ v₀ * Real.exp (-g s))
        (-(ψ t * u t) * (v₀ * Real.exp (-g t))) t := by
      have h1 := ((hgt.neg).exp).const_mul v₀
      convert h1 using 1; simp [f]; ring
    rw [hφ_eq_on (by rw [uIcc_of_le hT.le]; exact ⟨ht_oo.1.le, ht_oo.2.le⟩)]
    exact hd.congr_of_eventuallyEq hev
  refine ⟨⟨hφ_0, hφ_ac, hφ_deriv⟩, fun x hx ↦ ?_⟩
  -- Uniqueness: `h t = x t * exp (g t)` is AC on `[0, T]` with a.e. zero derivative.
  have hexp_pos_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (g t)) 0 T := by
    obtain ⟨M, hM⟩ := hg_ac.exists_bound
    have hlip : LipschitzOnWith (Real.nnabs (Real.exp M)) Real.exp (Icc (-M) M) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc (-M) M)
        (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) ?_
      intro y hy
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_nnabs,
        abs_of_pos (Real.exp_pos M), abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hy.2
    refine hlip.comp_absolutelyContinuousOnInterval (fun t ht ↦ ?_) hg_ac
    have h1 := hM t ht
    rw [Real.norm_eq_abs, abs_le] at h1
    exact h1
  let h : ℝ → ℝ := fun t ↦ x t * Real.exp (g t)
  have hh_ac : AbsolutelyContinuousOnInterval h 0 T := hx.2.1.mul hexp_pos_ac
  have hh_deriv : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt h 0 t := by
    rw [uIcc_of_le hT.le]
    have hcomb : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt h 0 t := by
      filter_upwards [hx.2.2, hg_deriv] with t hxt hgt
      convert hxt.mul hgt.exp using 1
      simp [f]; ring
    exact (ae_restrict_iff' measurableSet_Icc).mp hcomb
  obtain ⟨C, hC⟩ := hh_ac.const_of_ae_hasDerivAt_zero hh_deriv
  have hC_eq : C = v₀ := by
    have h0 := hC 0 left_mem_uIcc
    simp only [h, hx.1, g, intervalIntegral.integral_same, Real.exp_zero, mul_one] at h0
    exact h0.symm
  intro t ht
  have hht := hC t (by rwa [uIcc_of_le hT.le])
  rw [hC_eq] at hht
  dsimp only [h] at hht
  rw [hφ_eq_on (by rwa [uIcc_of_le hT.le])]
  calc
    x t = x t * Real.exp (g t) * Real.exp (-g t) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    _ = v₀ * Real.exp (-g t) := by rw [hht]

/-- **Threshold form of a minimizing control without positivity of cap, budget, or period.**
Let $T > 0$, $v_0 > 0$, $\alpha, \beta \ge 0$, and $\mathrm{cap}, \mathrm{budget}, \tau \in
\mathbb{R}$ with $\psi(t) = \alpha + \beta \sin(2\pi t / \tau) \ge 0$ on $[0, T]$. If $u$
satisfies `AdmissibleControl T cap budget u` with state $x$ satisfying
`IsControlledState T v₀ ψ u x`, and $x(T) \le y(T)$ for every $w$ satisfying
`AdmissibleControl T cap budget w` and state $y$ satisfying `IsControlledState T v₀ ψ w y`,
then there exists $c \ge 0$ such that $u = \mathrm{cap}$ a.e. on $\{t \in [0, T] : \psi(t) > c\}$,
$u = 0$ a.e. on $\{t \in [0, T] : \psi(t) < c\}$, and $\int_{[0, T]} u = \mathrm{budget}$
whenever $c > 0$.

Source: derived here. -/
public theorem minimizingControl_threshold_general {T cap budget v₀ α β τ : ℝ}
    (hT : 0 < T) (hv : 0 < v₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hψ : ∀ t ∈ Icc 0 T, 0 ≤ sensitivity α β τ t)
    (u x : ℝ → ℝ) (hu : AdmissibleControl T cap budget u)
    (hx : IsControlledState T v₀ (sensitivity α β τ) u x)
    (hmin : ∀ w y, AdmissibleControl T cap budget w →
      IsControlledState T v₀ (sensitivity α β τ) w y → x T ≤ y T) :
    ∃ c ≥ 0, (0 < c → (∫ t in Icc 0 T, u t) = budget) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (c < sensitivity α β τ t → u t = cap) ∧ (sensitivity α β τ t < c → u t = 0) := by
  let ψ := sensitivity α β τ
  have hψ_cont : Continuous ψ := by
    unfold ψ sensitivity; fun_prop
  have hψ_contOn : ContinuousOn ψ (Icc 0 T) := hψ_cont.continuousOn
  -- Optimality in integral form: `∫ ψ w ≤ ∫ ψ u` for every admissible `w`.
  have hopt : ∀ w, AdmissibleControl T cap budget w →
      (∫ t in Icc 0 T, ψ t * w t) ≤ ∫ t in Icc 0 T, ψ t * u t := by
    intro w hw
    have hx_eq := (controlledVolume_terminal hT v₀ hu hψ_contOn).2 x hx ⟨hT.le, le_rfl⟩
    have hy_st := (controlledVolume_terminal hT v₀ hw hψ_contOn).1
    have hle := hmin w (fun t ↦ terminalVolume t v₀ ψ w) hw hy_st
    rw [hx_eq] at hle
    exact (terminalVolume_le_iff hv T ψ u w).mp hle
  let μ := volume.restrict (Icc 0 T)
  have hμ_fin : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Icc]
  -- Define threshold `c = sInf {a ≥ 0 | μ {t | ψ t > a ∧ u t < cap} = 0}`.
  let S : Set ℝ := {a : ℝ | 0 ≤ a ∧ μ {t | a < ψ t ∧ u t < cap} = 0}
  have hS_ne : S.Nonempty := by
    refine ⟨α + β + 1, by linarith, ?_⟩
    have hemp : {t | α + β + 1 < ψ t ∧ u t < cap} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hlt
      have hsin : Real.sin (2 * Real.pi * t / τ) ≤ 1 := Real.sin_le_one _
      have hle : ψ t ≤ α + β := by unfold ψ sensitivity; nlinarith
      linarith
    simp [hemp]
  have hS_bdd : BddBelow S := ⟨0, fun _ ha ↦ ha.1⟩
  let c := sInf S
  have hc_nonneg : 0 ≤ c := le_csInf hS_ne (fun _ ha ↦ ha.1)
  -- Helper: if `a < c` and `0 ≤ a`, then `∃ δ > 0, ∃ E` measurable subset of `Icc 0 T` with
  -- `0 < μ E` on which `a < ψ` and `u ≤ cap - δ`.
  have hpos_below : ∀ a, 0 ≤ a → a < c →
      ∃ δ > 0, ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc 0 T ∧ 0 < μ E ∧
        (∀ t ∈ E, a < ψ t) ∧ (∀ᵐ t ∂μ, t ∈ E → u t ≤ cap - δ) := by
    intro a ha hac
    have hnotS : a ∉ S := fun h ↦ not_lt.mpr (csInf_le hS_bdd h) hac
    have hne0 : μ {t | a < ψ t ∧ u t < cap} ≠ 0 := fun h0 ↦ hnotS ⟨ha, h0⟩
    -- Replace `u` by a measurable representative `u'` equal a.e. on `Icc 0 T`.
    let u' := hu.1.aestronglyMeasurable.mk u
    have hu'_meas : Measurable u' := hu.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hu'_ae : u =ᵐ[μ] u' := hu.1.aestronglyMeasurable.ae_eq_mk
    have hne0' : μ {t | a < ψ t ∧ u' t < cap} ≠ 0 := by
      intro h0
      apply hne0
      refine measure_mono_null_ae ?_ h0
      filter_upwards [hu'_ae] with t ht ⟨h1, h2⟩
      exact ⟨h1, ht ▸ h2⟩
    have hunion : {t | a < ψ t ∧ u' t < cap} =
        ⋃ n : ℕ, {t | a < ψ t ∧ u' t ≤ cap - 1 / ((n : ℝ) + 1)} := by
      ext t; simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h2)
        exact ⟨n, h1, by linarith⟩
      · rintro ⟨n, h1, h2⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨h1, by linarith⟩
    rw [hunion] at hne0'
    have hex_n : ∃ n : ℕ, μ {t | a < ψ t ∧ u' t ≤ cap - 1 / ((n : ℝ) + 1)} ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne0' (measure_iUnion_null hall)
    obtain ⟨n, hn⟩ := hex_n
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    let E : Set ℝ := Icc 0 T ∩ {t | a < ψ t ∧ u' t ≤ cap - δ}
    have hEm : MeasurableSet E :=
      measurableSet_Icc.inter ((measurableSet_lt measurable_const hψ_cont.measurable).inter
        (measurableSet_le hu'_meas measurable_const))
    have hE_pos : 0 < μ E := by
      rw [pos_iff_ne_zero]
      intro h0
      apply hn
      have hm_set : MeasurableSet {t | a < ψ t ∧ u' t ≤ cap - δ} :=
        (measurableSet_lt measurable_const hψ_cont.measurable).inter
          (measurableSet_le hu'_meas measurable_const)
      have : μ E = μ {t | a < ψ t ∧ u' t ≤ cap - δ} := by
        simp only [μ]
        rw [Measure.restrict_apply hEm, Measure.restrict_apply hm_set]
        congr 1
        ext t
        simp only [E, mem_inter_iff, mem_ofPred_eq]
        tauto
      exact this ▸ h0
    refine ⟨δ, by positivity, E, hEm, inter_subset_left, hE_pos, fun t ht ↦ ht.2.1, ?_⟩
    filter_upwards [hu'_ae] with t ht htE
    rw [ht]
    exact htE.2.2
  -- Part 1: `u = cap` a.e. on `{c < ψ}`.
  have hpart1 : ∀ᵐ t ∂μ, c < ψ t → u t = cap := by
    have hnull : μ {t | c < ψ t ∧ u t < cap} = 0 := by
      have hunion : {t | c < ψ t ∧ u t < cap} =
          ⋃ n : ℕ, {t | c + 1 / ((n : ℝ) + 1) < ψ t ∧ u t < cap} := by
        ext t; simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
          exact ⟨n, by linarith, h2⟩
        · rintro ⟨n, h1, h2⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨by linarith, h2⟩
      rw [hunion]
      refine measure_iUnion_null fun n ↦ ?_
      have hlt : c < c + 1 / ((n : ℝ) + 1) := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨a, haS, ha_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
      exact measure_mono_null
        (s := {t | c + 1 / ((n : ℝ) + 1) < ψ t ∧ u t < cap})
        (t := {t | a < ψ t ∧ u t < cap})
        (fun t ht ↦ ⟨ha_lt.trans ht.1, ht.2⟩) haS.2
    have hae : ∀ᵐ t ∂μ, ¬ (c < ψ t ∧ u t < cap) := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hae, hu.2.1] with t ht huc hcψ
    exact le_antisymm huc.2 (not_lt.mp fun hlt ↦ ht ⟨hcψ, hlt⟩)
  -- Part 2: `0 < c → ∫ u = budget`.
  have hpart2 : 0 < c → (∫ t in Icc 0 T, u t) = budget := by
    intro hc_pos
    refine le_antisymm hu.2.2 ?_
    by_contra hlt_bud
    push Not at hlt_bud
    obtain ⟨δ, hδ, E, hEm, hEsub, hEpos, hEψ, hEu⟩ :=
      hpos_below (c / 2) (by linarith) (by linarith)
    have hμE_ne_top : μ E ≠ ⊤ := measure_ne_top μ E
    have hmE_pos : 0 < μ.real E := ENNReal.toReal_pos hEpos.ne' hμE_ne_top
    let r := budget - ∫ t in Icc 0 T, u t
    have hr_pos : 0 < r := sub_pos.mpr hlt_bud
    let lam := min δ (r / μ.real E)
    have hlam_pos : 0 < lam := lt_min hδ (div_pos hr_pos hmE_pos)
    let w : ℝ → ℝ := fun t ↦ u t + E.indicator (fun _ ↦ lam) t
    have hind_int : IntegrableOn (E.indicator (fun _ ↦ lam)) (Icc 0 T) :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).indicator hEm
    have hw_int : IntegrableOn w (Icc 0 T) := hu.1.add hind_int
    have hw_bounds : ∀ᵐ t ∂μ, w t ∈ Icc 0 cap := by
      filter_upwards [hu.2.1, hEu] with t ht htu
      by_cases htE : t ∈ E
      · simp only [w, indicator_of_mem htE, mem_Icc]
        exact ⟨by linarith [ht.1, hlam_pos], by linarith [htu htE, min_le_left δ (r / μ.real E)]⟩
      · simpa [w, indicator_of_notMem htE] using ht
    have hw_bud : (∫ t in Icc 0 T, w t) ≤ budget := by
      rw [integral_add hu.1 hind_int, setIntegral_indicator hEm, inter_eq_right.mpr hEsub,
        setIntegral_const, smul_eq_mul]
      have hlam_le : lam * μ.real E ≤ r := by
        have := mul_le_mul_of_nonneg_right (min_le_right δ (r / μ.real E)) hmE_pos.le
        rwa [div_mul_cancel₀ _ hmE_pos.ne'] at this
      have hμE_eq : volume.real E = μ.real E := by
        simp [μ, Measure.real, Measure.restrict_apply hEm, inter_eq_left.mpr hEsub]
      rw [hμE_eq]
      linarith
    have hw_adm : AdmissibleControl T cap budget w := ⟨hw_int, hw_bounds, hw_bud⟩
    have hopt_w := hopt w hw_adm
    have hψu_int : IntegrableOn (fun t ↦ ψ t * u t) (Icc 0 T) := by
      simpa only [mul_comm] using hu.1.mul_continuousOn hψ_contOn isCompact_Icc
    have hψind_int : IntegrableOn (fun t ↦ ψ t * E.indicator (fun _ ↦ lam) t) (Icc 0 T) := by
      simpa only [mul_comm] using hind_int.mul_continuousOn hψ_contOn isCompact_Icc
    have hdiff : (∫ t in Icc 0 T, ψ t * w t) =
        (∫ t in Icc 0 T, ψ t * u t) + ∫ t in Icc 0 T, ψ t * E.indicator (fun _ ↦ lam) t := by
      rw [← integral_add hψu_int hψind_int]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      simp [w, mul_add]
    have hgain : 0 < ∫ t in Icc 0 T, ψ t * E.indicator (fun _ ↦ lam) t := by
      have heq : (∫ t in Icc 0 T, ψ t * E.indicator (fun _ ↦ lam) t) =
          ∫ t in E, ψ t * lam := by
        have h1 : (fun t ↦ ψ t * E.indicator (fun _ ↦ lam) t) =
            E.indicator (fun t ↦ ψ t * lam) := by
          ext t; by_cases ht : t ∈ E <;> simp [ht]
        rw [h1, setIntegral_indicator hEm, inter_eq_right.mpr hEsub]
      rw [heq]
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (c / 2) * lam) E :=
        integrableOn_const (hs := by
          have : volume E = μ E := by
            simp [μ, Measure.restrict_apply hEm, inter_eq_left.mpr hEsub]
          exact this ▸ hμE_ne_top)
      have hψlam_int' : IntegrableOn (fun t ↦ ψ t * lam) E := by
        have h1 := hψind_int.mono_set hEsub
        exact h1.congr_fun (fun t ht ↦ by simp [indicator_of_mem ht]) hEm
      have hle_int : (∫ _ in E, (c / 2) * lam) ≤ ∫ t in E, ψ t * lam := by
        refine setIntegral_mono_on hconst_int hψlam_int' hEm fun t ht ↦ ?_
        exact mul_le_mul_of_nonneg_right (hEψ t ht).le hlam_pos.le
      rw [setIntegral_const, smul_eq_mul] at hle_int
      have hvolE : volume.real E = μ.real E := by
        simp [μ, Measure.real, Measure.restrict_apply hEm, inter_eq_left.mpr hEsub]
      rw [hvolE] at hle_int
      have hpos_lhs : 0 < μ.real E * ((c / 2) * lam) := by positivity
      linarith
    linarith
  -- Part 3: `u = 0` a.e. on `{ψ < c}`.
  have hpart3 : ∀ᵐ t ∂μ, ψ t < c → u t = 0 := by
    have hnull : μ {t | ψ t < c ∧ 0 < u t} = 0 := by
      by_contra hne0
      let u' := hu.1.aestronglyMeasurable.mk u
      have hu'_meas : Measurable u' := hu.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hu'_ae : u =ᵐ[μ] u' := hu.1.aestronglyMeasurable.ae_eq_mk
      have hne0' : μ {t | ψ t < c ∧ 0 < u' t} ≠ 0 := by
        intro h0
        apply hne0
        refine measure_mono_null_ae ?_ h0
        filter_upwards [hu'_ae] with t ht ⟨h1, h2⟩
        exact ⟨h1, ht ▸ h2⟩
      have hunion : {t | ψ t < c ∧ 0 < u' t} =
          ⋃ n : ℕ, {t | ψ t < c - 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ u' t} := by
        ext t; simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr h1) h2)
          exact ⟨n, by linarith [lt_of_lt_of_le hn (min_le_left _ _)],
            by linarith [lt_of_lt_of_le hn (min_le_right _ _)]⟩
        · rintro ⟨n, h1, h2⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨by linarith, by linarith⟩
      rw [hunion] at hne0'
      have hex_n : ∃ n : ℕ,
          μ {t | ψ t < c - 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ u' t} ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne0' (measure_iUnion_null hall)
      obtain ⟨n, hn⟩ := hex_n
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let E₁ : Set ℝ := Icc 0 T ∩ {t | ψ t < c - ε ∧ ε ≤ u' t}
      have hE₁m : MeasurableSet E₁ :=
        measurableSet_Icc.inter ((measurableSet_lt hψ_cont.measurable measurable_const).inter
          (measurableSet_le measurable_const hu'_meas))
      have hE₁_pos : 0 < μ E₁ := by
        rw [pos_iff_ne_zero]
        intro h0
        apply hn
        have hm_set : MeasurableSet {t | ψ t < c - ε ∧ ε ≤ u' t} :=
          (measurableSet_lt hψ_cont.measurable measurable_const).inter
            (measurableSet_le measurable_const hu'_meas)
        have : μ E₁ = μ {t | ψ t < c - ε ∧ ε ≤ u' t} := by
          simp only [μ]
          rw [Measure.restrict_apply hE₁m, Measure.restrict_apply hm_set]
          congr 1
          ext t
          simp only [E₁, mem_inter_iff, mem_ofPred_eq]
          tauto
        exact this ▸ h0
      have hE₁_ne : E₁.Nonempty := nonempty_of_measure_ne_zero hE₁_pos.ne'
      obtain ⟨t₀, ht₀⟩ := hE₁_ne
      have hcε_nonneg : 0 ≤ c - ε / 2 := by
        have := hψ t₀ ht₀.1
        linarith [ht₀.2.1]
      obtain ⟨δ₂, hδ₂, E₂, hE₂m, hE₂sub, hE₂_pos, hE₂ψ, hE₂u⟩ :=
        hpos_below (c - ε / 2) hcε_nonneg (by linarith)
      have hE₁sub : E₁ ⊆ Icc 0 T := inter_subset_left
      have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
        linarith [ht1.2.1, hE₂ψ t ht2]
      have hμE₁_nt : μ E₁ ≠ ⊤ := measure_ne_top μ E₁
      have hμE₂_nt : μ E₂ ≠ ⊤ := measure_ne_top μ E₂
      have hm₁ : 0 < μ.real E₁ := ENNReal.toReal_pos hE₁_pos.ne' hμE₁_nt
      have hm₂ : 0 < μ.real E₂ := ENNReal.toReal_pos hE₂_pos.ne' hμE₂_nt
      let lam := min (ε / μ.real E₂) (δ₂ / μ.real E₁)
      have hlam_pos : 0 < lam := lt_min (div_pos hε hm₂) (div_pos hδ₂ hm₁)
      have hlam₁ : lam * μ.real E₂ ≤ ε := by
        have := mul_le_mul_of_nonneg_right (min_le_left (ε / μ.real E₂) (δ₂ / μ.real E₁)) hm₂.le
        rwa [div_mul_cancel₀ _ hm₂.ne'] at this
      have hlam₂ : lam * μ.real E₁ ≤ δ₂ := by
        have := mul_le_mul_of_nonneg_right (min_le_right (ε / μ.real E₂) (δ₂ / μ.real E₁)) hm₁.le
        rwa [div_mul_cancel₀ _ hm₁.ne'] at this
      let g₁ : ℝ → ℝ := E₁.indicator (fun _ ↦ lam * μ.real E₂)
      let g₂ : ℝ → ℝ := E₂.indicator (fun _ ↦ lam * μ.real E₁)
      let w : ℝ → ℝ := fun t ↦ u t - g₁ t + g₂ t
      have hg₁_int : IntegrableOn g₁ (Icc 0 T) :=
        (continuousOn_const.integrableOn_compact isCompact_Icc).indicator hE₁m
      have hg₂_int : IntegrableOn g₂ (Icc 0 T) :=
        (continuousOn_const.integrableOn_compact isCompact_Icc).indicator hE₂m
      have hw_int : IntegrableOn w (Icc 0 T) := (hu.1.sub hg₁_int).add hg₂_int
      have hw_bounds : ∀ᵐ t ∂μ, w t ∈ Icc 0 cap := by
        filter_upwards [hu.2.1, hu'_ae, hE₂u] with t ht htu htu₂
        by_cases ht1 : t ∈ E₁
        · have ht2 : t ∉ E₂ := Set.disjoint_left.mp hdisj ht1
          simp only [w, g₁, g₂, indicator_of_mem ht1, indicator_of_notMem ht2, add_zero, mem_Icc]
          have hε_le : ε ≤ u t := htu ▸ ht1.2.2
          exact ⟨by linarith, by linarith [ht.2, mul_pos hlam_pos hm₂]⟩
        · by_cases ht2 : t ∈ E₂
          · simp only [w, g₁, g₂, indicator_of_notMem ht1, indicator_of_mem ht2, sub_zero, mem_Icc]
            exact ⟨by linarith [ht.1, mul_pos hlam_pos hm₁], by linarith [htu₂ ht2]⟩
          · simpa [w, g₁, g₂, indicator_of_notMem ht1, indicator_of_notMem ht2] using ht
      have hw_bud : (∫ t in Icc 0 T, w t) ≤ budget := by
        have hsub : IntegrableOn (fun t ↦ u t - g₁ t) (Icc 0 T) := hu.1.sub hg₁_int
        have h1 : (∫ t in Icc 0 T, w t) =
            (∫ t in Icc 0 T, u t) - (∫ t in Icc 0 T, g₁ t) + ∫ t in Icc 0 T, g₂ t := by
          dsimp only [w]
          rw [integral_add hsub hg₂_int, integral_sub hu.1 hg₁_int]
        rw [h1, setIntegral_indicator hE₁m, setIntegral_indicator hE₂m,
          inter_eq_right.mpr hE₁sub, inter_eq_right.mpr hE₂sub,
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
        have hv1 : volume.real E₁ = μ.real E₁ := by
          simp [μ, Measure.real, Measure.restrict_apply hE₁m, inter_eq_left.mpr hE₁sub]
        have hv2 : volume.real E₂ = μ.real E₂ := by
          simp [μ, Measure.real, Measure.restrict_apply hE₂m, inter_eq_left.mpr hE₂sub]
        rw [hv1, hv2]
        linarith [hu.2.2]
      have hopt_w := hopt w ⟨hw_int, hw_bounds, hw_bud⟩
      have hψu_int : IntegrableOn (fun t ↦ ψ t * u t) (Icc 0 T) := by
        simpa only [mul_comm] using hu.1.mul_continuousOn hψ_contOn isCompact_Icc
      have hψg₁_int : IntegrableOn (fun t ↦ ψ t * g₁ t) (Icc 0 T) := by
        simpa only [mul_comm] using hg₁_int.mul_continuousOn hψ_contOn isCompact_Icc
      have hψg₂_int : IntegrableOn (fun t ↦ ψ t * g₂ t) (Icc 0 T) := by
        simpa only [mul_comm] using hg₂_int.mul_continuousOn hψ_contOn isCompact_Icc
      have hdiff : (∫ t in Icc 0 T, ψ t * w t) =
          (∫ t in Icc 0 T, ψ t * u t) - (∫ t in Icc 0 T, ψ t * g₁ t) +
            ∫ t in Icc 0 T, ψ t * g₂ t := by
        have hψsub : IntegrableOn (fun t ↦ ψ t * u t - ψ t * g₁ t) (Icc 0 T) :=
          hψu_int.sub hψg₁_int
        have heq : (∫ t in Icc 0 T, ψ t * w t) =
            ∫ t in Icc 0 T, (ψ t * u t - ψ t * g₁ t) + ψ t * g₂ t := by
          refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
          simp [w]; ring
        rw [heq, integral_add hψsub hψg₂_int, integral_sub hψu_int hψg₁_int]
      -- Bound `∫ ψ g₁ ≤ (c - ε) * lam * m₁ * m₂` and `∫ ψ g₂ ≥ (c - ε/2) * lam * m₁ * m₂`.
      have hI1 : (∫ t in Icc 0 T, ψ t * g₁ t) ≤ μ.real E₁ * ((c - ε) * (lam * μ.real E₂)) := by
        have h1 : (∫ t in Icc 0 T, ψ t * g₁ t) = ∫ t in E₁, ψ t * (lam * μ.real E₂) := by
          have : (fun t ↦ ψ t * g₁ t) = E₁.indicator (fun t ↦ ψ t * (lam * μ.real E₂)) := by
            ext t; by_cases ht : t ∈ E₁ <;> simp [g₁, ht]
          rw [this, setIntegral_indicator hE₁m, inter_eq_right.mpr hE₁sub]
        rw [h1]
        have hint1 : IntegrableOn (fun t ↦ ψ t * (lam * μ.real E₂)) E₁ :=
          (hψg₁_int.mono_set hE₁sub).congr_fun (fun t ht ↦ by simp [g₁, indicator_of_mem ht]) hE₁m
        have hvol1 : volume E₁ ≠ ⊤ := by
          have : volume E₁ = μ E₁ := by
            simp [μ, Measure.restrict_apply hE₁m, inter_eq_left.mpr hE₁sub]
          exact this ▸ hμE₁_nt
        have hle := setIntegral_mono_on hint1 (integrableOn_const (hs := hvol1)) hE₁m
          (fun t ht ↦ mul_le_mul_of_nonneg_right ht.2.1.le (mul_pos hlam_pos hm₂).le)
        rw [setIntegral_const, smul_eq_mul] at hle
        have hvr : volume.real E₁ = μ.real E₁ := by
          simp [μ, Measure.real, Measure.restrict_apply hE₁m, inter_eq_left.mpr hE₁sub]
        rwa [hvr] at hle
      have hI2 : μ.real E₂ * ((c - ε / 2) * (lam * μ.real E₁)) ≤ ∫ t in Icc 0 T, ψ t * g₂ t := by
        have h2 : (∫ t in Icc 0 T, ψ t * g₂ t) = ∫ t in E₂, ψ t * (lam * μ.real E₁) := by
          have : (fun t ↦ ψ t * g₂ t) = E₂.indicator (fun t ↦ ψ t * (lam * μ.real E₁)) := by
            ext t; by_cases ht : t ∈ E₂ <;> simp [g₂, ht]
          rw [this, setIntegral_indicator hE₂m, inter_eq_right.mpr hE₂sub]
        rw [h2]
        have hint2 : IntegrableOn (fun t ↦ ψ t * (lam * μ.real E₁)) E₂ :=
          (hψg₂_int.mono_set hE₂sub).congr_fun (fun t ht ↦ by simp [g₂, indicator_of_mem ht]) hE₂m
        have hvol2 : volume E₂ ≠ ⊤ := by
          have : volume E₂ = μ E₂ := by
            simp [μ, Measure.restrict_apply hE₂m, inter_eq_left.mpr hE₂sub]
          exact this ▸ hμE₂_nt
        have hle := setIntegral_mono_on (integrableOn_const (hs := hvol2)) hint2 hE₂m
          (fun t ht ↦ mul_le_mul_of_nonneg_right (hE₂ψ t ht).le (mul_pos hlam_pos hm₁).le)
        rw [setIntegral_const, smul_eq_mul] at hle
        have hvr : volume.real E₂ = μ.real E₂ := by
          simp [μ, Measure.real, Measure.restrict_apply hE₂m, inter_eq_left.mpr hE₂sub]
        rwa [hvr] at hle
      have hstrict : 0 < μ.real E₂ * ((c - ε / 2) * (lam * μ.real E₁)) -
          μ.real E₁ * ((c - ε) * (lam * μ.real E₂)) := by
        have : μ.real E₂ * ((c - ε / 2) * (lam * μ.real E₁)) -
            μ.real E₁ * ((c - ε) * (lam * μ.real E₂)) =
            (ε / 2) * lam * μ.real E₁ * μ.real E₂ := by ring
        rw [this]; positivity
      linarith
    have hae : ∀ᵐ t ∂μ, ¬ (ψ t < c ∧ 0 < u t) := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hae, hu.2.1] with t ht huc hψc
    exact le_antisymm (not_lt.mp fun hpos ↦ ht ⟨hψc, hpos⟩) huc.1
  refine ⟨c, hc_nonneg, hpart2, ?_⟩
  filter_upwards [hpart1, hpart3] with t h1 h3
  exact ⟨h1, h3⟩

-- Fixed wanted statement; `hcap`, `hbudget`, `hτ` are unused because
-- `minimizingControl_threshold_general` does not require them.
set_option linter.unusedVariables false in
/-- Theorem 4.4, threshold form of a minimizing control. Let `T > 0`, `cap > 0`,
`budget > 0` and `v₀ > 0`. Let the sensitivity be `ψ(t) = α + β sin(2πt/τ)` with `α ≥ 0`,
`β ≥ 0` and `τ > 0`, and assume `ψ(t) ≥ 0` for every `t ∈ [0,T]`. Call a control `w`
admissible if `w` is integrable on `[0,T]`, `0 ≤ w(t) ≤ cap` for almost every `t ∈ [0,T]`,
and `∫_[0,T] w(t) dt ≤ budget`. Call `y` a state for `w` if `y(0) = v₀`, `y` is absolutely
continuous on `[0,T]`, and `y′(t) = −ψ(t)w(t)y(t)` for almost every `t ∈ [0,T]`. Let `u` be
admissible with a state `x`, and suppose that `x(T) ≤ y(T)` for every admissible `w` and
every state `y` for `w`. Then there is a threshold `c ≥ 0` such that `u = cap` almost
everywhere on `{t ∈ [0,T] : ψ(t) > c}` and `u = 0` almost everywhere on
`{t ∈ [0,T] : ψ(t) < c}`. If `c > 0`, then `∫_[0,T] u(t) dt = budget`. On the tie set
`{t ∈ [0,T] : ψ(t) = c}` only the admissibility constraints apply. The minimizing pair is
a hypothesis, not an existence claim; `controlledVolume_terminal` states that every
admissible control has a state. -/
public theorem minimizingControl_threshold {T cap budget v₀ α β τ : ℝ}
    (hT : 0 < T) (hcap : 0 < cap) (hbudget : 0 < budget) (hv : 0 < v₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (hψ : ∀ t ∈ Icc 0 T, 0 ≤ sensitivity α β τ t)
    (u x : ℝ → ℝ) (hu : AdmissibleControl T cap budget u)
    (hx : IsControlledState T v₀ (sensitivity α β τ) u x)
    (hmin : ∀ w y, AdmissibleControl T cap budget w →
      IsControlledState T v₀ (sensitivity α β τ) w y → x T ≤ y T) :
    ∃ c ≥ 0, (0 < c → (∫ t in Icc 0 T, u t) = budget) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (c < sensitivity α β τ t → u t = cap) ∧ (sensitivity α β τ t < c → u t = 0) :=
  minimizingControl_threshold_general hT hv hα hβ hψ u x hu hx hmin

end WantedExt.Biology.CancerGenomics.GompertzSurfaceDynamicsWanted
