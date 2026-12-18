/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.HopfUmlaufsatz
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Connected.Basic
import MathlibExt.Topology.Geometric.JordanCurve
import MathlibExt.Analysis.Calculus.GreensTheorem
import MathlibExt.Analysis.Integration.DiskGreenDomain
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Shear flow and torsion of a single closed cell

Jordan separation supplies the two sides of the midline. A short normal displacement stays on
one side throughout the circuit. Green's theorem identifies the bounded side's orientation and
area, and comparison with a small circle inside it gives the winding integral.

## References

* [P. A. Lagace, *Review of 'Basic' Torsion Theory* (Handout 3-3, “Thin-walled closed
  sections”)][lagace2002torsion].
-/

open MeasureTheory Set Filter Metric Complex
open scoped Topology
open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz

namespace WantedExt.Physics

private theorem period_pos : 0 < period := by unfold period; positivity

-- Work in complex coordinates to rotate a velocity through a positive right angle.
private structure Loop (z : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 z
  per : Function.Periodic z period
  inj : InjOn z (Ico 0 period)
  reg : ∀ t, deriv z t ≠ 0

variable {z : ℝ → ℂ}

private theorem trace_period (hp : Function.Periodic z period) :
    z '' Icc 0 period = range z := by
  refine Subset.antisymm (image_subset_range ..) ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs, he⟩ := hp.exists_mem_Ico₀ period_pos t
  exact ⟨s, Ico_subset_Icc_self hs, he.symm⟩

-- Descend the periodic curve to the parameter circle before applying Jordan separation.
private theorem jordan_sides (h : Loop z) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      Disjoint U V ∧ U ∪ V = (range z)ᶜ ∧ frontier U = range z := by
  let : Fact (0 < period) := ⟨period_pos⟩
  let g := AddCircle.liftIco period 0 z
  have hc : Continuous g := AddCircle.liftIco_zero_continuous
    (by simpa using (h.per 0).symm) h.smooth.continuous.continuousOn
  have hi : Function.Injective g := by
    intro x y he
    apply (AddCircle.equivIco period 0).injective
    apply Subtype.ext
    apply h.inj _ _ he <;> simpa using (AddCircle.equivIco period 0 _).property
  let e := (AddCircle.homeomorphCircle period_pos.ne').symm
  obtain ⟨U, V, hU, hV, hcU, -, hbU, -, hd, huv, hf, -⟩ :=
    MathlibExt.Topology.Geometric.JordanSchoenfliesWanted.jordan_curve_separation
      (g ∘ e) (hc.comp e.continuous) (hi.comp e.injective)
  have hr : range (g ∘ e) = range z := by
    rw [e.surjective.range_comp]
    refine Subset.antisymm (fun _ ⟨x, hx⟩ => ⟨_, hx⟩) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, he⟩ := h.per.exists_mem_Ico₀ period_pos t
    exact ⟨s, (AddCircle.liftIco_zero_coe_apply hs).trans he.symm⟩
  exact ⟨U, V, hU, hV, hcU, hbU, hd, huv.trans (congrArg _ hr), hf.trans hr⟩

-- Two parameters less than a period apart coincide if their images do.
private theorem short_chord (h : Loop z) (t d : ℝ) (hd : |d| < period)
    (he : z t = z (t + d)) : d = 0 := by
  have hm := h.inj (toIcoMod_mem_Ico' period_pos t) (toIcoMod_mem_Ico' period_pos (t + d))
    (by simpa only [toIcoMod, h.per.sub_zsmul_eq] using he)
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod period_pos).mp hm
  rw [add_sub_cancel_left, zsmul_eq_mul] at hn
  rw [hn, abs_mul, abs_of_pos period_pos] at hd
  have hlt : |(n : ℝ)| < 1 := (mul_lt_mul_iff_left₀ period_pos).mp (hd.trans_eq (one_mul _).symm)
  have hn0 : |n| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at hn0
  have : n = 0 := by omega
  simp [hn, this]

-- Average velocity along a chord, including the zero-length chord.
private noncomputable def chord (z : ℝ → ℂ) (t d : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, deriv z (t + u * d)

private theorem chord_cont (h : Loop z) : Continuous fun p : ℝ × ℝ => chord z p.1 p.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (u : ℝ) => deriv z (p.1 + u * p.2))
    ((h.smooth.continuous_deriv le_rfl).comp (by fun_prop)) 0 1

private theorem chord_step (h : Loop z) (t d : ℝ) :
    d • chord z t d = z (t + d) - z t := by
  have hd (u : ℝ) : HasDerivAt (fun x => z (t + x * d)) (d • deriv z (t + u * d)) u := by
    convert ((h.smooth.differentiable one_ne_zero _).hasDerivAt).scomp u
      (((hasDerivAt_id u).mul_const d).const_add t) using 1 <;> simp [Function.comp_def]
  have hc : Continuous fun u : ℝ => d • deriv z (t + u * d) :=
    (continuous_const (y := d)).smul ((h.smooth.continuous_deriv le_rfl).comp
      (show Continuous (fun u : ℝ => t + u * d) by fun_prop))
  simpa [chord, intervalIntegral.integral_smul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun u _ => hd u)
      (hc.intervalIntegrable _ _)

-- Nonzero short normal steps miss the trace uniformly. At a collision with parameter difference
-- tending to zero, the limiting chord would be both tangent and perpendicular to the tangent.
private theorem normal_radius (h : Loop z) : ∃ r > 0, ∀ t ∈ Icc 0 period, ∀ e : ℝ,
    e ≠ 0 → |e| < r → z t + e • (I * deriv z t) ∉ range z := by
  let K := Icc 0 period ×ˢ Icc (-(period / 2)) (period / 2)
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let F := fun (e : ℝ) (p : ℝ × ℝ) => z p.1 + e • (I * deriv z p.1)
  have hf : Continuous (Function.uncurry F) := by
    change Continuous fun p : ℝ × ℝ × ℝ => z p.2.1 + p.1 • (I * deriv z p.2.1)
    have hz := h.smooth.continuous
    have hz' := h.smooth.continuous_deriv le_rfl
    fun_prop
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ p ∈ K, e ≠ 0 → F e p ≠ z (p.1 + p.2) := by
    apply hc.eventually_forall_of_forall_eventually
    rintro ⟨t, d⟩ ⟨_, hd⟩
    by_cases hd0 : d = 0
    · subst d
      have hc' : Continuous fun p : ℝ × ℝ => (chord z p.1 p.2 / deriv z p.1).re :=
        Complex.continuous_re.comp ((chord_cont h).div
          ((h.smooth.continuous_deriv le_rfl).comp continuous_fst) (fun p => h.reg p.1))
      have hne : (chord z t 0 / deriv z t).re ≠ 0 := by simp [chord, h.reg t]
      have ev := (isOpen_ne.preimage (hc'.comp (continuous_snd (X := ℝ)))).mem_nhds
        (x := (0, t, 0)) hne
      filter_upwards [ev] with p hp
      rcases p with ⟨e,s,d⟩
      change (chord z s d / deriv z s).re ≠ 0 at hp
      intro he heq
      change z s + e • (I * deriv z s) = z (s + d) at heq
      have hv := chord_step h s d
      rw [← heq, add_sub_cancel_left] at hv
      rcases eq_or_ne d 0 with rfl | hd
      · simp [he, h.reg s] at hv
      · have key := congrArg (fun w : ℂ => (w / deriv z s).re) hv
        simp only [div_eq_mul_inv, smul_mul_assoc, Complex.smul_re, smul_eq_mul,
          mul_assoc, mul_inv_cancel₀ (h.reg s), mul_one, I_re, mul_zero] at key
        exact hp ((mul_eq_zero.mp key).resolve_left hd)
    · have hlt : |d| < period := abs_lt.mpr ⟨by linarith [hd.1, period_pos],
          by linarith [hd.2, period_pos]⟩
      have hne : F 0 (t,d) ≠ z (t+d) := by simpa [F] using mt (short_chord h t d hlt) hd0
      have hc' : Continuous fun p : ℝ × (ℝ × ℝ) => z (p.2.1 + p.2.2) :=
        h.smooth.continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun hf hc').mem_nhds hne] with p hp using fun _ => hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr, fun t ht e he her ⟨s, hs⟩ => ?_⟩
  obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico period_pos (s - t) (-(period / 2))).exists
  let d := s - t - n • period
  have hd : d ∈ Icc (-(period / 2)) (period / 2) := ⟨hn.1, by linarith [hn.2]⟩
  apply hball (mem_ball_zero_iff.mpr her) (t,d) ⟨ht,hd⟩ he
  change _ = z (t + (s - t - n • period))
  rw [show t + (s - t - n • period) = s - n • period by abel, h.per.sub_zsmul_eq]
  exact hs.symm

-- Interior points approach the trace. At a closest boundary point the displacement to such a
-- point is normal; the positive minimum speed bounds its normal coefficient.
private theorem normal_hits_interior (h : Loop z) {U : Set ℂ} (hU : IsOpen U)
    (hf : frontier U = range z) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Icc 0 period, ∃ e : ℝ, e ≠ 0 ∧ |e| < r ∧ z t + e • (I * deriv z t) ∈ U := by
  have h0 : (0 : ℝ) ∈ Icc 0 period := ⟨le_rfl, period_pos.le⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩
    (h.smooth.continuous_deriv le_rfl).norm.continuousOn
  have hb : z 0 ∈ frontier U := hf ▸ mem_range_self 0
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hb)
    _ (mul_pos hr (norm_pos_iff.mpr (h.reg a)))
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩
    ((h.smooth.continuous.sub (continuous_const (y := p))).norm.continuousOn)
  have hm (s : ℝ) : ‖z t - p‖ ≤ ‖z s - p‖ := by
    obtain ⟨s', hs', he⟩ := h.per.exists_mem_Ico₀ period_pos s
    rw [he]; exact hmin (Ico_subset_Icc_self hs')
  have hl : IsLocalMin (fun s => ‖z s - p‖ ^ 2) t :=
    .of_forall fun s => pow_le_pow_left₀ (norm_nonneg _) (hm s) 2
  have horth := hl.hasDerivAt_eq_zero
    (((h.smooth.differentiable one_ne_zero t).hasDerivAt.sub_const p).norm_sq)
  rw [Complex.inner] at horth
  let w := (p - z t) / deriv z t
  have hre : w.re = 0 := by
    simp [Complex.mul_re, sub_re, sub_im] at horth
    simp only [w, div_re, sub_re, sub_im]
    ring_nf at horth ⊢
    linear_combination -(normSq (deriv z t))⁻¹ * horth
  have heq : z t + w.im • (I * deriv z t) = p := by
    have he : (w.im : ℂ) * I = w := by simpa [hre] using w.re_add_im
    rw [Complex.real_smul, ← mul_assoc, he, div_mul_cancel₀ _ (h.reg t), add_sub_cancel]
  refine ⟨t, ht, w.im, ?_, ?_, heq ▸ hp⟩
  · intro he
    rw [he, zero_smul, add_zero] at heq
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hU.inter_frontier_eq)
      hp (hf ▸ ⟨t, heq⟩)
  · have hn := congrArg norm (eq_sub_of_add_eq' heq)
    rw [norm_smul, norm_mul, norm_I, one_mul, Real.norm_eq_abs, norm_sub_rev] at hn
    have hlower := ha ht
    change ‖deriv z a‖ ≤ ‖deriv z t‖ at hlower
    rw [dist_eq_norm] at hdist
    have hlt := (hm 0).trans_lt hdist
    exact (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr (h.reg t))).mp
      (hn.trans_lt (hlt.trans_le (mul_le_mul_of_nonneg_left hlower hr.le)))

private def LeftOf (z : ℝ → ℂ) (U : Set ℂ) : Prop :=
  ∀ t ∈ Icc 0 period, ∃ r > 0, ∀ e : ℝ, 0 < e → e < r → z t + e • (I * deriv z t) ∈ U

-- Each thin one-sided strip is connected and misses the trace, so the interior contains one
-- entire strip. Reflecting the parametrization in the real axis interchanges the two sides.
private theorem normal_side (h : Loop z) {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (huv : U ∪ V = (range z)ᶜ) (hf : frontier U = range z) :
    LeftOf z U ∨ ∀ t ∈ Icc 0 period, ∃ r > 0, ∀ e : ℝ, 0 < e → e < r →
      z t + (-e) • (I * deriv z t) ∈ U := by
  obtain ⟨r, hr, hrange⟩ := normal_radius h
  obtain ⟨t, ht, e, he, her, hu⟩ := normal_hits_interior h hU hf hr
  let F := fun p : ℝ × ℝ => z p.1 + p.2 • (I * deriv z p.1)
  have hz := h.smooth.continuous
  have hz' := h.smooth.continuous_deriv le_rfl
  have hc : Continuous F := by dsimp [F]; fun_prop
  have strip (S : Set ℝ) (hs : IsPreconnected S) (heS : e ∈ S)
      (hS : ∀ a ∈ S, a ≠ 0 ∧ |a| < r) : F '' (Icc 0 period ×ˢ S) ⊆ U := by
    have hsub : F '' (Icc 0 period ×ˢ S) ⊆ U ∪ V := by
      rw [huv]; rintro _ ⟨⟨s,a⟩, ⟨hs,ha⟩,rfl⟩
      exact hrange s hs a (hS a ha).1 (hS a ha).2
    refine (((isPreconnected_Icc.prod hs).image _ hc.continuousOn).subset_or_subset
      hU hV hd hsub).resolve_right fun hv => ?_
    exact Set.disjoint_left.mp hd hu (hv ⟨(t,e), ⟨ht,heS⟩, rfl⟩)
  rcases he.lt_or_gt with hneg | hpos
  · right
    have hn := strip (Ioo (-r) 0) isPreconnected_Ioo ⟨(abs_lt.mp her).1, hneg⟩
      (fun a ha => ⟨ha.2.ne, by rw [abs_of_neg ha.2]; linarith [ha.1]⟩)
    exact fun s hs => ⟨r, hr, fun a ha har =>
      hn ⟨(s,-a), ⟨hs, neg_lt_neg har, neg_lt_zero.mpr ha⟩, rfl⟩⟩
  · left
    have hp := strip (Ioo 0 r) isPreconnected_Ioo ⟨hpos, (abs_lt.mp her).2⟩
      (fun a ha => ⟨ha.1.ne', (abs_of_pos ha.1).trans_lt ha.2⟩)
    exact fun s hs => ⟨r, hr, fun a ha har => hp ⟨(s,a), ⟨hs, ha, har⟩, rfl⟩⟩

-- The planar curl of the real one-form Im(F dz).
private noncomputable def curl (F : ℂ → ℂ) (p : ℂ) : ℝ :=
  (fderiv ℝ F p 1).re - (fderiv ℝ F p I).im

-- Green's theorem in complex coordinates, for a regular parametrization with interior on its left.
private theorem complex_green (h : Loop z) {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hf : frontier U = range z) (left : LeftOf z U)
    {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) :
    (∫ s in (0 : ℝ)..period, (F (z s) * deriv z s).im) = ∫ p in U, curl F p := by
  classical
  let E := Complex.equivRealProdCLM
  let γ := E ∘ z
  let L := Complex.im ∘ F ∘ E.symm
  let M := Complex.re ∘ F ∘ E.symm
  have hγ : ContDiff ℝ 1 γ := E.contDiff.comp h.smooth
  have hd (s : ℝ) := (E.hasFDerivAt (x := z s)).comp_hasDerivAt s
    (h.smooth.differentiable one_ne_zero s).hasDerivAt
  have heq (s : ℝ) : deriv γ s = E (deriv z s) := (hd s).deriv
  have htr : γ '' Icc 0 period = frontier (E '' U) := by
    rw [image_comp, trace_period h.per, ← hf]; exact E.toHomeomorph.image_frontier U
  have h0 : (0 : ℝ) ∈ Ico 0 period := ⟨le_rfl, period_pos⟩
  have hi : InjOn γ (Ico 0 period) := E.injective.injOn.comp h.inj (mapsTo_univ ..)
  have H := MetaMathlibExt.greens_theorem univ (E '' U) 0 period γ L M isOpen_univ
    (subset_univ _) (E.toContinuousLinearMap.lipschitzWith.isBounded_image hb)
    (E.toHomeomorph.isOpenMap _ hU).measurableSet
    ((Complex.imCLM.contDiff.comp (hF.comp E.symm.contDiff)).contDiffOn)
    ((Complex.reCLM.contDiff.comp (hF.comp E.symm.contDiff)).contDiffOn) period_pos
    hγ.continuous.continuousOn (congrArg E (by simpa using (h.per 0).symm)) hi
    (fun s hs he => hs.1.ne' (hi ⟨hs.1.le,hs.2⟩ h0 he)) htr (fun _ _ => trivial) (by
      refine ⟨{0,period}, by simp, by simp, ?_, hγ.contDiffOn, fun _ _ _ _ _ _ => hγ.contDiffOn, ?_⟩
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [period_pos.le]
      · intro s hs
        rw [heq]
        refine ⟨fun he => h.reg s (E.injective (he.trans E.map_zero.symm)), ?_⟩
        obtain ⟨r, hr, hnorm⟩ := left s (Ioo_subset_Icc_self hs.1)
        refine ⟨r, hr, fun a ha har => ⟨_, hnorm a ha har, ?_⟩⟩
        rw [map_add, map_smul]; congr 2
        exact Prod.ext (by simp [E]) (by simp [E]))
  have hdx (p : ℂ) : HasDerivAt (fun x : ℝ => E.symm (x,p.im)) 1 p.re := by
    simpa [E, equivRealProdCLM_symm_apply] using
      (Complex.ofRealCLM.hasDerivAt.add_const ((p.im : ℂ) * I) (x := p.re))
  have hdy (p : ℂ) : HasDerivAt (fun y : ℝ => E.symm (p.re,y)) I p.im := by
    simpa [E, equivRealProdCLM_symm_apply] using
      ((Complex.ofRealCLM.hasDerivAt (x := p.im)).mul_const I |>.const_add (p.re : ℂ))
  rw [show E '' U = Complex.measurableEquivRealProd '' U from rfl,
    Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
      Complex.measurableEquivRealProd.measurableEmbedding] at H
  refine (intervalIntegral.integral_congr fun s _ => ?_).trans (H.trans ?_)
  · have dx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (h.smooth.differentiable one_ne_zero s).hasDerivAt
    have dy := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      (h.smooth.differentiable one_ne_zero s).hasDerivAt
    change _ = (F (z s)).im * deriv (⇑Complex.reCLM ∘ z) s +
      (F (z s)).re * deriv (⇑Complex.imCLM ∘ z) s
    rw [dx.deriv, dy.deriv, Complex.mul_im]; simp [add_comm]
  · refine setIntegral_congr_fun hU.measurableSet (fun p _ => ?_)
    have hFp := (hF.differentiable one_ne_zero p).hasFDerivAt
    have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.re (hFp.comp_hasDerivAt _ (hdx p))
    have hy := Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.im (hFp.comp_hasDerivAt _ (hdy p))
    exact congrArg₂ (· - ·) hx.deriv hy.deriv

open scoped ComplexConjugate

private noncomputable def areaTwice (z : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..period, (conj (z t) * deriv z t).im

private theorem area_of_left (h : Loop z) {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hf : frontier U = range z) (left : LeftOf z U) :
    areaTwice z = 2 * (volume U).toReal := by
  have hc (p : ℂ) : curl conjCLE p = 2 := by
    rw [curl, conjCLE.hasFDerivAt.fderiv]
    simp; norm_num
  have H := complex_green h hU hb hf left (F := conjCLE) conjCLE.contDiff
  simp_rw [hc] at H
  simpa [areaTwice, conjCLE_apply, Measure.real, mul_comm] using H

-- Positive signed area rules out the orientation for which the interior is on the right.
private theorem positive_left (h : Loop z) {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hb : Bornology.IsBounded U) (hd : Disjoint U V) (huv : U ∪ V = (range z)ᶜ)
    (hf : frontier U = range z) (hA : 0 < areaTwice z) : LeftOf z U := by
  refine (normal_side h hU hV hd huv hf).resolve_right fun hr => ?_
  let w := conjCLE ∘ z
  let D := conjCLE '' U
  have hdw (t : ℝ) : deriv w t = conj (deriv z t) :=
    (conjCLE.hasFDerivAt.comp_hasDerivAt t (h.smooth.differentiable one_ne_zero t).hasDerivAt).deriv
  have hw : Loop w := ⟨conjCLE.contDiff.comp h.smooth, fun t => congrArg conjCLE (h.per t),
    fun _ hs _ ht he => h.inj hs ht (conjCLE.injective he),
    fun t => by rw [hdw]; simpa using h.reg t⟩
  have hD : IsOpen D := conjCLE.toHomeomorph.isOpenMap _ hU
  have hDb : Bornology.IsBounded D := conjLIE.isometry.lipschitzWith.isBounded_image hb
  have hDf : frontier D = range w := by
    change frontier (conjCLE.toHomeomorph '' U) = _
    rw [← Homeomorph.image_frontier, hf, ← Set.range_comp]; rfl
  have hl : LeftOf w D := by
    intro t ht
    obtain ⟨r, hr0, hstep⟩ := hr t ht
    refine ⟨r, hr0, fun e he her => ⟨_, hstep e he her, ?_⟩⟩
    change conjCLE (z t + -e • (I * deriv z t)) = conjCLE (z t) + _
    rw [map_add, map_smul, hdw, conjCLE_apply (I * _), map_mul, conj_I]
    simp
  have hneg : areaTwice w = -areaTwice z := by
    rw [areaTwice, areaTwice, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hdw]
    simp [w, Complex.mul_im]
    ring
  have H := area_of_left hw hD hDb hDf hl
  rw [hneg] at H
  linarith [ENNReal.toReal_nonneg (a := volume D)]

-- Smooth the reciprocal near its pole. Away from the smoothing disk it is holomorphic, so the
-- Cauchy–Riemann equations make its curl vanish there.
private theorem localized_reciprocal (p : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ F : ℂ → ℂ, ContDiff ℝ 1 F ∧ ∀ x ∉ ball p r, F x = (x - p)⁻¹ ∧ curl F x = 0 := by
  let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let F := fun x : ℂ => (1 - (b x : ℂ)) / (x - p)
  refine ⟨F, contDiff_iff_contDiffAt.mpr (fun x => ?_), fun x hx => ?_⟩
  · rcases eq_or_ne x p with rfl | hxp
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [b.eventuallyEq_one] with y hy using by simp [F, hy]
    · simp only [F, div_eq_mul_inv]
      exact (contDiffAt_const.sub (ofRealCLM.contDiff.comp b.contDiff).contDiffAt).mul
        ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hxp))
  · have hdist : r ≤ dist x p := not_lt.mp hx
    have hnear : ∀ᶠ y in 𝓝 x, r / 2 < dist y p :=
      continuousAt_const.eventually_lt (continuous_id.dist (continuous_const (y := p))).continuousAt
        (show r / 2 < dist x p by linarith)
    have he : F =ᶠ[𝓝 x] fun y => (y - p)⁻¹ := by
      filter_upwards [hnear] with y hy using by simp [F, b.zero_of_le_dist hy.le]
    have hxp : x ≠ p := by rintro rfl; simp at hdist; linarith
    have hd : DifferentiableAt ℂ F x := ((differentiableAt_id.sub_const p).inv
      (sub_ne_zero.mpr hxp)).congr_of_eventuallyEq he
    refine ⟨he.eq_of_nhds, ?_⟩
    rw [curl, hd.fderiv_restrictScalars ℝ]
    simp [fderiv_eq_smul_deriv, Complex.mul_im]

-- Compare with a small circle about the observation point: both contours enclose the whole
-- support of the smoothed curl, and on the circle the angular integrand is identically one.
private theorem interior_sweep (h : Loop z) {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hf : frontier U = range z) (left : LeftOf z U)
    {p : ℂ} (hp : p ∈ U) :
    (∫ t in (0 : ℝ)..period, ((z t - p)⁻¹ * deriv z t).im) = period := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨F,hF,hoff⟩ := localized_reciprocal p hr
  let c := circleMap p r
  obtain ⟨_,_,_,_,_,htrace,_,_,hinj,hsmooth,hreg,_⟩ :=
    DiskGreenDomain.disk_typeIII_and_positive_orientation p hr
  have hc : Loop c := ⟨hsmooth, periodic_circleMap p r, hinj, hreg⟩
  have hcf : frontier (ball p r) = range c := htrace.symm.trans (trace_period hc.per)
  have hleft : LeftOf c (ball p r) := fun t _ => ⟨2, by norm_num, fun e he he2 =>
    (DiskGreenDomain.left_normal_step_mem_disk_iff p hr t e).mpr ⟨he,he2⟩⟩
  have hout (t : ℝ) : z t ∉ ball p r := fun ht =>
    Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hU.inter_frontier_eq)
      (hball ht) (hf ▸ mem_range_self t)
  calc
    _ = ∫ t in (0 : ℝ)..period, (F (z t) * deriv z t).im :=
      intervalIntegral.integral_congr fun t _ => by rw [(hoff _ (hout t)).1]
    _ = ∫ x in U, curl F x := complex_green h hU hb hf left hF
    _ = ∫ x in ball p r, curl F x := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      hU.measurableSet hball (fun x hx => (hoff x hx.2).2)
    _ = ∫ t in (0 : ℝ)..period, (F (c t) * deriv c t).im :=
      (complex_green hc isOpen_ball isBounded_ball hcf hleft hF).symm
    _ = ∫ _ in (0 : ℝ)..period, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hd := mem_sphere.mp (circleMap_mem_sphere p hr.le t)
      rw [(hoff (c t) (not_lt_of_ge hd.ge)).1]
      simp only [c, circleMap_sub_center, deriv_circleMap, ← mul_assoc,
        inv_mul_cancel₀ (circleMap_ne_center (c := 0) hr.ne'), one_mul, I_im]
    _ = period := by simp

-- The real and imaginary parts of the complex inner product are the dot product and determinant.
private noncomputable def coord : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem det_coord (u v : Plane) : det2 u v = (conj (coord u) * coord v).im := by
  simp [coord, Complex.orthonormalBasisOneI_repr_symm_apply, det2]
  ring

-- Transport Jordan separation, area and winding back through the volume-preserving isometry.
private theorem midline_interior {ρ : ℝ → Plane} (hs : ContDiff ℝ 1 ρ)
    (hp : Function.Periodic ρ period) (hv : ∀ t, velocity ρ t ≠ 0)
    (hi : InjOn ρ (Ico 0 period)) (ha : 0 < signedArea ρ) :
    ∃ U : Set Plane, IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      frontier U = range ρ ∧ (volume U).toReal = signedArea ρ ∧
      ∀ O ∈ U, (∫ t in (0 : ℝ)..period,
        det2 (ρ t - O) (velocity ρ t) / ‖ρ t - O‖ ^ 2) = 2 * Real.pi := by
  let z := coord ∘ ρ
  have hd (t : ℝ) : deriv z t = coord (velocity ρ t) :=
    (coord.hasFDerivAt.comp_hasDerivAt t (hs.differentiable one_ne_zero t).hasDerivAt).deriv
  have h : Loop z := ⟨coord.contDiff.comp hs, fun t => congrArg coord (hp t),
    fun _ hx _ hy he => hi hx hy (coord.injective he), fun t => by rw [hd]; simpa using hv t⟩
  have hA : areaTwice z = 2 * signedArea ρ := by
    simp only [areaTwice, signedArea, hd, z, Function.comp_apply, ← det_coord]
    ring
  obtain ⟨U,V,hU,hV,hc,hb,hdj,huv,hf⟩ := jordan_sides h
  have hl := positive_left h hU hV hb hdj huv hf (hA ▸ mul_pos (by norm_num) ha)
  have hm := area_of_left h hU hb hf hl
  have he : coord ⁻¹' U = coord.symm '' U := by
    ext x
    exact ⟨fun hx => ⟨coord x, hx, coord.symm_apply_apply x⟩,
      fun ⟨y, hy, hxy⟩ => hxy ▸ (show coord.symm y ∈ coord ⁻¹' U by simpa using hy)⟩
  refine ⟨coord ⁻¹' U, hU.preimage coord.continuous,
    he ▸ hc.image _ coord.symm.continuous.continuousOn,
    he ▸ coord.symm.isometry.lipschitzWith.isBounded_image hb, ?_, ?_, ?_⟩
  · change frontier (coord.toHomeomorph ⁻¹' U) = _
    rw [← Homeomorph.preimage_frontier, hf]
    exact (Set.range_comp coord ρ) ▸ (Set.preimage_image_eq _ coord.injective)
  · rw [coord.measurePreserving.measure_preimage hU.measurableSet.nullMeasurableSet]
    linarith
  · intro O hO
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans (interior_sweep h hU hb hf hl hO)
    rw [hd, det_coord, ← coord.norm_map (ρ t - O), map_sub, Complex.sq_norm]
    change _ = (((coord (ρ t) - coord O)⁻¹) * coord (velocity ρ t)).im
    simp [Complex.inv_re, Complex.inv_im, Complex.mul_im]
    ring

-- Changing the moment center subtracts an exact differential. Its primitive has the same value
-- at the two ends of the circuit.
private theorem moment_integral {ρ : ℝ → Plane} (hs : ContDiff ℝ 1 ρ)
    (hp : Function.Periodic ρ period) (O : Plane) :
    (∫ t in (0 : ℝ)..period, det2 (ρ t - O) (velocity ρ t)) = 2 * signedArea ρ := by
  let f : Plane →L[ℝ] ℝ := O 0 • PiLp.proj 2 _ 1 - O 1 • PiLp.proj 2 _ 0
  have hprim (t : ℝ) : HasDerivAt (f ∘ ρ) (f (velocity ρ t)) t :=
    f.hasFDerivAt.comp_hasDerivAt t (hs.differentiable one_ne_zero t).hasDerivAt
  have hc : Continuous (velocity ρ) := hs.continuous_deriv le_rfl
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := period)
    (fun t _ => hprim t) ((f.continuous.comp hc).intervalIntegrable _ _)
  have hend : ρ period = ρ 0 := by simpa using hp 0
  simp only [Function.comp_apply, hend, sub_self] at hz
  have hdet : Continuous fun t => det2 (ρ t) (velocity ρ t) := by
    simp only [det_coord]
    fun_prop (disch := exact hs.continuous)
  have heq (t : ℝ) : det2 (ρ t - O) (velocity ρ t) =
      det2 (ρ t) (velocity ρ t) - f (velocity ρ t) := by
    simp [det2, f, PiLp.sub_apply]; ring
  simp_rw [heq]
  have hfi : IntervalIntegrable (fun t => f (velocity ρ t)) volume 0 period :=
    (f.continuous.comp hc).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hdet.intervalIntegrable _ _) hfi, hz, sub_zero, signedArea]
  ring

-- Only thickness positivity on a single circuit is needed for the pointwise stress law.
private theorem stress_of_flow {t τ : ℝ → ℝ} {q A T : ℝ} (ha : 0 < A)
    (hp : Function.Periodic t period) (ht : ∀ p ∈ Ico 0 period, 0 < t p)
    (hf : ∀ p, τ p * t p = q) (hT : T = 2 * A * q) (p : ℝ) :
    τ p = T / (2 * A * t p) := by
  obtain ⟨s, hs, he⟩ := hp.exists_mem_Ico₀ period_pos p
  have hpos : 0 < t p := he ▸ ht s hs
  apply (eq_div_iff (by positivity)).mpr
  rw [hT, ← hf p]; ring

/-- Bredt's formulas for a single thin-walled closed cell with a regular, simple, `C¹`,
`2π`-periodic midline `ρ`, positive signed area `A`, continuous positive periodic thickness `t`,
and shear modulus `G > 0`. The shear flow `q = τ(p) * t(p)` is constant, and the twist rate `θ'`
satisfies the circuit compatibility condition. Put `Λ = ∮ ds / t`, let `T` be the moment about
zero, and put `J = 4 * A ^ 2 / Λ`. Then the moment about every point is `2 * A * q`,
`q = T / (2 * A)`, `τ(p) = T / (2 * A * t(p))`, and `T = G * J * θ'`.

The midline bounds an open, connected, bounded interior of area `A`. Counterclockwise traversal
is expressed by a winding-angle integral of `2π` about every interior point. No unit-speed or
constant-thickness assumption is made.

This is the thin-wall model: shear stress is tangent to the midline and uniform through the
thickness, longitudinal normal-stress gradients are neglected, and the section warps freely.
The compatibility condition expresses return of the axial warping displacement after one circuit.

Source: P. A. Lagace, *16.20 Structural Mechanics*, Handout #3, "Review of 'Basic' Torsion
Theory", MIT, Fall 2002, section "Thin-walled closed sections" (Handout 3-3).
https://ocw.mit.edu/courses/16-20-structural-mechanics-fall-2002/a58ea050460c29f7389ff55e084521ed_ho3.pdf -/
public theorem closed_cell_shear_flow_and_torsion_constant
    (ρ : ℝ → Plane) (t τ : ℝ → ℝ) (G q θ' : ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hρ_periodic : Function.Periodic ρ period)
    (hρ_regular : ∀ p : ℝ, velocity ρ p ≠ 0)
    (hρ_simple : InjOn ρ (Ico (0 : ℝ) period)) (hA : 0 < signedArea ρ)
    (ht : Continuous t) (ht_periodic : Function.Periodic t period)
    (ht_positive : ∀ p : ℝ, 0 < t p) (hG : 0 < G)
    (hflow : ∀ p : ℝ, τ p * t p = q)
    (hcompat : (∫ p in (0 : ℝ)..period, q / (G * t p) * ‖velocity ρ p‖) =
      2 * signedArea ρ * θ') :
    let A := signedArea ρ
    let Λ := ∫ p in (0 : ℝ)..period, ‖velocity ρ p‖ / t p
    let torque := fun O : Plane =>
      q * ∫ p in (0 : ℝ)..period, det2 (ρ p - O) (velocity ρ p)
    let T := torque 0
    let J := 4 * A ^ 2 / Λ
    (∃ U : Set Plane, IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      frontier U = range ρ ∧ (volume U).toReal = A ∧
      ∀ O ∈ U, (∫ p in (0 : ℝ)..period,
        det2 (ρ p - O) (velocity ρ p) / ‖ρ p - O‖ ^ 2) = 2 * Real.pi) ∧
    (∀ O : Plane, torque O = 2 * A * q) ∧
    q = T / (2 * A) ∧
    (∀ p : ℝ, τ p = T / (2 * A * t p)) ∧
    T = G * J * θ' := by
  intro A Λ torque T J
  have htorque (O : Plane) : torque O = 2 * A * q := by
    dsimp only [torque, A]; rw [moment_integral hρ hρ_periodic]; ring
  have hT : T = 2 * A * q := htorque 0
  have ha : 0 < A := hA
  refine ⟨midline_interior hρ hρ_periodic hρ_regular hρ_simple hA, htorque,
    (eq_div_iff (by positivity)).mpr ((mul_comm ..).trans hT.symm),
    stress_of_flow ha ht_periodic (fun p _ => ht_positive p) hflow hT, ?_⟩
  have hc : Continuous (velocity ρ) := hρ.continuous_deriv le_rfl
  have hΛ : 0 < Λ := intervalIntegral.intervalIntegral_pos_of_pos
    ((hc.norm.div ht fun p => (ht_positive p).ne').intervalIntegrable _ _)
    (fun p => div_pos (norm_pos_iff.mpr (hρ_regular p)) (ht_positive p)) period_pos
  have hcompat' : q / G * Λ = 2 * A * θ' := by
    rw [show q / G * Λ = ∫ p in (0 : ℝ)..period, q / G * (‖velocity ρ p‖ / t p) from
      (intervalIntegral.integral_const_mul ..).symm]
    refine (intervalIntegral.integral_congr fun p _ => ?_).trans hcompat
    ring
  change T = G * (4 * A ^ 2 / Λ) * θ'
  rw [hT]
  field_simp [hG.ne'] at hcompat'
  field_simp [hΛ.ne']
  linear_combination 2 * hcompat'

end WantedExt.Physics
