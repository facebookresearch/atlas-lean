/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement of `exists_chiral_knot` is adapted from `LeanEval.KnotTheory.Chiral`
in leanprover/lean-eval, commit 38361be884302c7edce1908c4aef8296eb2cb27e,
problem revision 1, submitted by Kim Morrison.
Copyright 2026 Lean FRO, LLC.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import MathlibExt.Topology.ConwayKnotShared
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Existence of a chiral knot

`MathlibExt.Topology.ChiralWanted.KnotTheory.exists_chiral_knot` exhibits a trefoil.
An isotopy to its mirror would reverse the orientation of the normal planes while preserving
the orientation along the knot. Lifting a disk bounded by the trefoil through the branched
cover then gives a nonvanishing function on a disk whose boundary has positive winding.
-/

open Filter Topology
open scoped Topology

namespace MathlibExt.Topology.ChiralWanted.KnotTheory

open MathlibExt.Topology.ConwayKnotShared.KnotTheory

noncomputable section

-- Stereographic coordinates on the weighted sphere 9 |a|² + 16 |b|² = 25.
private def project (a b : ℂ) : R3 :=
  !₂[4 * b.re / (5 - 3 * a.re), 4 * b.im / (5 - 3 * a.re), 3 * a.im / (5 - 3 * a.re)]

private def radiusSq (p : R3) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

private def cubicCoord (p : R3) : ℂ :=
  ⟨5 * (radiusSq p - 1) / (3 * (radiusSq p + 1)), 10 * p 2 / (3 * (radiusSq p + 1))⟩

private def squareCoord (p : R3) : ℂ :=
  ⟨5 * p 0 / (2 * (radiusSq p + 1)), 5 * p 1 / (2 * (radiusSq p + 1))⟩

private lemma project_den {a : ℂ} (ha : ‖a‖ = 1) : 0 < 5 - 3 * a.re := by
  linarith [a.re_le_norm]

private lemma coords_project {a b : ℂ}
    (hu : 9 * (a.re ^ 2 + a.im ^ 2) + 16 * (b.re ^ 2 + b.im ^ 2) = 25)
    (hd : 5 - 3 * a.re ≠ 0) :
    cubicCoord (project a b) = a ∧ squareCoord (project a b) = b := by
  have hr : radiusSq (project a b) = (5 + 3 * a.re) / (5 - 3 * a.re) := by
    change (4 * b.re / _) ^ 2 + (4 * b.im / _) ^ 2 + (3 * a.im / _) ^ 2 = _
    field_simp
    nlinarith only [hu]
  have hsum : radiusSq (project a b) + 1 = 10 / (5 - 3 * a.re) := by rw [hr]; field_simp; ring
  constructor <;> apply Complex.ext
  · change 5 * (radiusSq _ - 1) / (3 * (radiusSq _ + 1)) = _
    rw [hsum, hr]; field_simp; ring
  · change 10 * (3 * a.im / _) / (3 * (radiusSq _ + 1)) = _
    rw [hsum]; field_simp
  · change 5 * (4 * b.re / _) / (2 * (radiusSq _ + 1)) = _
    rw [hsum]; field_simp; ring
  · change 5 * (4 * b.im / _) / (2 * (radiusSq _ + 1)) = _
    rw [hsum]; field_simp; ring

private def phase (t : ℝ) : ℂ := circleMap 0 1 t

private def trefoilCurve (t : ℝ) := project (phase t ^ 3) (phase t ^ 2)

private lemma phase_unit (t : ℝ) : ‖phase t‖ = 1 := by simp [phase]

private lemma phase_deriv (t : ℝ) :
    HasDerivAt phase (Complex.exp (t * Complex.I) * Complex.I) t := by
  unfold phase circleMap
  simp only [Complex.ofReal_one, one_mul, zero_add]
  simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp

private lemma phase_smooth : ContDiff ℝ (⊤ : ℕ∞) phase := by
  unfold phase circleMap
  simp only [Complex.ofReal_one, one_mul, zero_add]
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

private lemma curve_smooth : ContDiff ℝ (⊤ : ℕ∞) trefoilCurve := by
  have hden (t : ℝ) : 5 - 3 * (phase t ^ 3).re ≠ 0 :=
    (project_den (by simp [norm_pow, phase_unit])).ne'
  have hr (n : ℕ) := Complex.reCLM.contDiff.comp (phase_smooth.pow n)
  have hi (n : ℕ) := Complex.imCLM.contDiff.comp (phase_smooth.pow n)
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · change ContDiff ℝ _ (fun t => 4 * (phase t ^ 2).re / (5 - 3 * (phase t ^ 3).re))
    exact (contDiff_const.mul (hr 2)).div (contDiff_const.sub (contDiff_const.mul (hr 3))) hden
  · change ContDiff ℝ _ (fun t => 4 * (phase t ^ 2).im / (5 - 3 * (phase t ^ 3).re))
    exact (contDiff_const.mul (hi 2)).div (contDiff_const.sub (contDiff_const.mul (hr 3))) hden
  · change ContDiff ℝ _ (fun t => 3 * (phase t ^ 3).im / (5 - 3 * (phase t ^ 3).re))
    exact (contDiff_const.mul (hi 3)).div (contDiff_const.sub (contDiff_const.mul (hr 3))) hden

private lemma curve_coords (t : ℝ) :
    cubicCoord (trefoilCurve t) = phase t ^ 3 ∧ squareCoord (trefoilCurve t) = phase t ^ 2 :=
  by
    have h (n : ℕ) : (phase t ^ n).re ^ 2 + (phase t ^ n).im ^ 2 = 1 := by
      simpa only [Complex.normSq_apply, ← sq, norm_pow, phase_unit, one_pow] using
        (Complex.sq_norm (phase t ^ n)).symm
    exact coords_project (by rw [h, h]; norm_num) (project_den (by simp [phase_unit])).ne'

private def phaseCoord (p : R3) : ℂ := cubicCoord p / squareCoord p

private lemma recover_phase (t : ℝ) : phaseCoord (trefoilCurve t) = phase t := by
  rw [phaseCoord, (curve_coords t).1, (curve_coords t).2]
  have hn : phase t ≠ 0 := circleMap_ne_center one_ne_zero
  field_simp

private lemma squareCoord_differentiable (p : R3) : DifferentiableAt ℝ squareCoord p := by
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun q : R3 => q i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hr : DifferentiableAt ℝ radiusSq p := by unfold radiusSq; fun_prop
  have hn : 0 < radiusSq p + 1 := by unfold radiusSq; positivity
  apply Complex.equivRealProdCLM.symm.differentiableAt.comp (f := fun q : R3 =>
    (5 * q 0 / (2 * (radiusSq q + 1)), 5 * q 1 / (2 * (radiusSq q + 1))))
  fun_prop (disch := positivity)

private def trefoil : Knot where
  curve := trefoilCurve
  smooth := curve_smooth
  periodic t := by simp only [trefoilCurve, phase, periodic_circleMap 0 1 t]
  injOn := by
    intro s hs t ht h
    apply injOn_circleMap_of_abs_sub_le' (c := 0) one_ne_zero (by simp) hs ht
    exact (recover_phase s).symm.trans ((congrArg phaseCoord h).trans (recover_phase t))
  immersion t := by
    have he : squareCoord ∘ trefoilCurve = fun u => phase u ^ 2 :=
      funext fun u => (curve_coords u).2
    intro hz
    have h := fderiv_comp_deriv t (squareCoord_differentiable _) (curve_smooth.differentiable
      (by simp) t)
    rw [he, ((phase_deriv t).fun_pow 2).deriv, hz, map_zero] at h
    simp [phase, circleMap, Complex.exp_ne_zero, Complex.I_ne_zero] at h

private lemma radius_pos (p : R3) : 0 < radiusSq p + 1 := by
  unfold radiusSq
  positivity

private lemma coords_sphere (p : R3) :
    9 * ‖cubicCoord p‖ ^ 2 + 16 * ‖squareCoord p‖ ^ 2 = 25 := by
  have h := (radius_pos p).ne'
  simp only [Complex.sq_norm, Complex.normSq_apply, cubicCoord, squareCoord]
  field_simp
  unfold radiusSq
  ring

private lemma project_coords (p : R3) : project (cubicCoord p) (squareCoord p) = p := by
  have h := (radius_pos p).ne'
  ext i
  fin_cases i <;> simp [project, squareCoord, cubicCoord, field] <;> ring

private def discr (p : R3) : ℂ := cubicCoord p ^ 2 - squareCoord p ^ 3

private lemma discr_zero (p : R3) : discr p = 0 ↔ p ∈ Set.range trefoil.curve := by
  constructor
  · intro he
    have heq := sub_eq_zero.mp he
    have hnorm := congrArg norm heq
    change ‖cubicCoord p ^ 2‖ = ‖squareCoord p ^ 3‖ at hnorm
    rw [norm_pow, norm_pow] at hnorm
    have hunit : ‖squareCoord p‖ = 1 := by
      have h := coords_sphere p
      rw [hnorm] at h
      rcases lt_trichotomy ‖squareCoord p‖ 1 with hl | hl | hl
      · exfalso
        nlinarith [pow_lt_one₀ (norm_nonneg (squareCoord p)) hl (by decide : 2 ≠ 0),
          pow_lt_one₀ (norm_nonneg (squareCoord p)) hl (by decide : 3 ≠ 0)]
      · exact hl
      · exfalso
        nlinarith [one_lt_pow₀ hl (by decide : 2 ≠ 0), one_lt_pow₀ hl (by decide : 3 ≠ 0)]
    let u := phaseCoord p
    have hb : squareCoord p ≠ 0 := norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero)
    have h2 : u ^ 2 = squareCoord p := by
      change (cubicCoord p / squareCoord p) ^ 2 = _
      rw [div_pow, heq, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
    have h3 : u ^ 3 = cubicCoord p := by
      rw [pow_succ, h2, mul_comm]
      exact div_mul_cancel₀ _ hb
    have hu : ‖u‖ = 1 := by
      have hh := congrArg norm h2
      rw [norm_pow, hunit] at hh
      nlinarith [norm_nonneg u]
    have hp : phase u.arg = u := by
      change circleMap 0 1 u.arg = u
      rw [← hu, circleMap_zero_norm_arg]
    exact ⟨u.arg, by change project _ _ = p; rw [hp, h2, h3, project_coords]⟩
  · rintro ⟨t, rfl⟩
    change cubicCoord (trefoilCurve t) ^ 2 - squareCoord (trefoilCurve t) ^ 3 = 0
    rw [(curve_coords t).1, (curve_coords t).2]
    ring

-- Scaling along a weighted ray meets the stereographic sphere once.
private def mass (a b : ℂ) (r : ℝ) : ℝ := 9 * ‖a‖ ^ 2 * r ^ 6 + 16 * ‖b‖ ^ 2 * r ^ 4

private lemma mass_mono {a b : ℂ} (hn : a ≠ 0 ∨ b ≠ 0) :
    StrictMonoOn (mass a b) (Set.Ici 0) := by
  intro r hr s _ hrs
  have h6 := pow_lt_pow_left₀ hrs hr (by decide : 6 ≠ 0)
  have h4 := pow_lt_pow_left₀ hrs hr (by decide : 4 ≠ 0)
  rcases hn with ha | hb
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h6 (by positivity))
      (mul_le_mul_of_nonneg_left h4.le (by positivity))
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h6.le (by positivity))
      (mul_lt_mul_of_pos_left h4 (by positivity))

private lemma mass_hits {a b : ℂ} (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ r > 0, mass a b r = 25 := by
  let c := 9 * ‖a‖ ^ 2 + 16 * ‖b‖ ^ 2
  have hc : 0 < c := by unfold c; rcases hn with h | h <;> positivity
  let s := max 1 (25 / c)
  have h1 : 1 ≤ s := le_max_left _ _
  have hcs : 25 ≤ c * s := by rw [mul_comm, ← div_le_iff₀ hc]; exact le_max_right _ _
  have hm : 25 ≤ mass a b s := hcs.trans <| by
    unfold mass c
    rw [add_mul]
    gcongr
    · exact le_self_pow₀ h1 (by decide)
    · exact le_self_pow₀ h1 (by decide)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (zero_le_one.trans h1)
    (f := mass a b) (by unfold mass; fun_prop) (show 25 ∈ Set.Icc (mass a b 0) (mass a b s) by
      exact ⟨by norm_num [mass], hm⟩)
  exact ⟨r, lt_of_le_of_ne hr.1 (by rintro rfl; norm_num [mass] at he), he⟩

private lemma scale_family {A B : ℂ → ℂ} (ha : Continuous A) (hb : Continuous B)
    (hne : ∀ z, A z ≠ 0 ∨ B z ≠ 0) :
    ∃ r : ℂ → ℝ, Continuous r ∧ ∀ z, 0 < r z ∧ mass (A z) (B z) (r z) = 25 := by
  choose r hr he using fun z => mass_hits (hne z)
  refine ⟨r, continuous_iff_continuousAt.mpr fun z => ?_, fun z => ⟨hr z, he z⟩⟩
  have hc (s : ℝ) : Continuous (fun w => mass (A w) (B w) s) := by unfold mass; fun_prop
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
  · by_cases hl0 : 0 ≤ l
    · have hlt := mass_mono (hne z) hl0 (hr z).le hl
      rw [he] at hlt
      filter_upwards [(hc l).continuousAt.eventually_lt (g := fun _ => (25 : ℝ))
        continuousAt_const hlt] with w hw
      exact (mass_mono (hne w)).lt_iff_lt hl0 (hr w).le |>.mp (by rwa [he])
    · exact Filter.Eventually.of_forall fun w => (lt_of_not_ge hl0).trans (hr w)
  · have hu0 := (hr z).le.trans hu.le
    have hlt := mass_mono (hne z) (hr z).le hu0 hu
    rw [he] at hlt
    filter_upwards [continuousAt_const.eventually_lt (hc u).continuousAt hlt] with w hw
    exact (mass_mono (hne w)).lt_iff_lt (hr w).le hu0 |>.mp (by rwa [he])

private def cutoff (z : ℂ) : ℝ := max 0 (min 1 (2 - ‖z‖))

-- These symmetric polynomials come from the two sheets z ± i c, with c = cutoff z.
private def diskA (z : ℂ) : ℂ := z ^ 3 - 3 * z * (cutoff z) ^ 2

private def diskB (z : ℂ) : ℂ := z ^ 2 + (cutoff z) ^ 2

private def diskDelta (z : ℂ) : ℂ := Complex.I * cutoff z * (3 * z ^ 2 - (cutoff z) ^ 2)

private lemma disk_identity (z : ℂ) : diskA z ^ 2 - diskB z ^ 3 = diskDelta z ^ 2 := by
  unfold diskA diskB diskDelta
  linear_combination -((cutoff z : ℂ) * (3 * z ^ 2 - (cutoff z) ^ 2)) ^ 2 * Complex.I_sq

private lemma diskB_zero {z : ℂ} (hz : diskB z = 0) :
    (diskA z).re = 0 ∧ diskA z ≠ 0 := by
  have hc : cutoff z ≠ 0 := by
    intro h
    have hz0 : z = 0 := by simpa [diskB, h] using hz
    simp [hz0, cutoff] at h
  have hcz : (cutoff z : ℂ) ≠ 0 := by exact_mod_cast hc
  have h : (z - Complex.I * cutoff z) * (z + Complex.I * cutoff z) = 0 := by
    unfold diskB at hz
    linear_combination hz - (cutoff z : ℂ) ^ 2 * Complex.I_sq
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h]
    set c := cutoff z
    have ec : cutoff (Complex.I * c) = c := by
      conv_lhs => rw [← sub_eq_zero.mp h]
    simp only [diskA, ec]
    have e : (Complex.I * c) ^ 3 - 3 * (Complex.I * c) * c ^ 2 =
        -4 * Complex.I * c ^ 3 := by linear_combination Complex.I * (c : ℂ) ^ 3 * Complex.I_sq
    rw [e]
    simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hc, Complex.I_ne_zero]
  · have hz' := eq_neg_of_add_eq_zero_left h
    rw [hz']
    set c := cutoff z
    have ec : cutoff (-(Complex.I * c)) = c := by
      conv_lhs => rw [← hz']
    simp only [diskA, ec]
    have e : (-(Complex.I * c)) ^ 3 - 3 * (-(Complex.I * c)) * c ^ 2 =
        4 * Complex.I * c ^ 3 := by linear_combination -Complex.I * (c : ℂ) ^ 3 * Complex.I_sq
    rw [e]
    simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hc, Complex.I_ne_zero]

private lemma disk_family :
    ∃ (P : ℂ → R3) (r : ℂ → ℝ), Continuous P ∧ Continuous r ∧
      (∀ z, 0 < r z ∧ cubicCoord (P z) = r z ^ 3 * diskA z ∧
        squareCoord (P z) = r z ^ 2 * diskB z) ∧
      (∀ t, P (2 * phase t) = trefoil.curve t) := by
  have hc : Continuous cutoff := by unfold cutoff; fun_prop
  have hA : Continuous diskA := by unfold diskA; fun_prop
  have hB : Continuous diskB := by unfold diskB; fun_prop
  obtain ⟨r, hr, hmass⟩ := scale_family hA hB (fun z => or_iff_not_imp_right.mpr fun h =>
    (diskB_zero (not_not.mp h)).2)
  let a := fun z => (r z : ℂ) ^ 3 * diskA z
  let b := fun z => (r z : ℂ) ^ 2 * diskB z
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hs (z) : 9 * ‖a z‖ ^ 2 + 16 * ‖b z‖ ^ 2 = 25 := by
    have he := (hmass z).2
    simp only [a, b, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hmass z).1]
    convert he using 1
    unfold mass
    ring
  have hd (z) : 5 - 3 * (a z).re ≠ 0 := by
    intro he
    have hm := hs z
    have hle := (a z).re_le_norm
    have hpos : 0 ≤ ‖b z‖ := norm_nonneg _
    have hb0 : b z = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg (‖a z‖ - 5 / 3)])
    have hB0 : diskB z = 0 := (mul_eq_zero.mp hb0).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hmass z).1.ne'))
    have := (diskB_zero hB0).1
    simp [a, ← Complex.ofReal_pow, this] at he
  refine ⟨fun z => project (a z) (b z), r, ?_, hr, fun z => ?_, fun t => ?_⟩
  · apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_const.mul (Complex.continuous_re.comp hb)).div
        (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp ha))) hd
    · exact (continuous_const.mul (Complex.continuous_im.comp hb)).div
        (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp ha))) hd
    · exact (continuous_const.mul (Complex.continuous_im.comp ha)).div
        (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp ha))) hd
  · have e := hs z
    simp only [Complex.sq_norm, Complex.normSq_apply, ← sq] at e
    exact ⟨(hmass z).1, coords_project e (hd z)⟩
  · let z := 2 * phase t
    have hz : ‖z‖ = 2 := by simp [z, phase_unit]
    have hcut : cutoff z = 0 := by simp [cutoff, hz]
    have hA' : diskA z = z ^ 3 := by simp [diskA, hcut]
    have hB' : diskB z = z ^ 2 := by simp [diskB, hcut]
    have he := (hmass z).2
    have hhalf : mass (diskA z) (diskB z) (1 / 2) = 25 := by
      norm_num [mass, hA', hB', hz, norm_pow]
    have hr' := (mass_mono (a := diskA z) (b := diskB z) (Or.inr (by
      rw [hB']; exact pow_ne_zero _ (norm_ne_zero_iff.mp (hz.trans_ne (by norm_num)))))).injOn
      (hmass z).1.le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (he.trans hhalf.symm)
    change project (a z) (b z) = project _ _
    simp [a, b, hr', hA', hB', z, mul_pow]

-- Away from the origin this is the quotient by (u, v) ↦ (ζ u, ζ⁻¹ v), where ζ³ = 1.
private def cubeMap (w : ℂ × ℂ) : (ℂ × ℂ) × ℂ :=
  ((w.1 ^ 3, w.2 ^ 3), w.1 * w.2)

private lemma cubeMap_proper : IsProperMap cubeMap := by
  have h : IsProperMap (fun u : ℂ => u ^ 3) := by
    convert (Polynomial.X ^ 3 : Polynomial ℂ).isProperMap_eval (by simp) using 1
    ext u; simp
  exact isProperMap_of_comp_of_t2 (by unfold cubeMap; fun_prop) continuous_fst (h.prodMap h)

private abbrev Mu := rootsOfUnity 3 ℂ

local instance instCubeSMul : SMul Mu (ℂ × ℂ) :=
  ⟨fun g w => ((g.val : ℂ) * w.1, ((g.val : ℂ)⁻¹) * w.2)⟩

local instance instCubeAction : MulAction Mu (ℂ × ℂ) where
  one_smul := by intro w; change ((1 : ℂ) * _, (1 : ℂ)⁻¹ * _) = _; simp
  mul_smul := by
    intro g h w
    change ((g.val * h.val : ℂ) * w.1, (g.val * h.val : ℂ)⁻¹ * w.2) =
      ((g.val : ℂ) * ((h.val : ℂ) * w.1), (g.val : ℂ)⁻¹ * ((h.val : ℂ)⁻¹ * w.2))
    simp [mul_assoc, mul_left_comm]

private lemma phase_ratio {u v : ℂ} (hv : v ≠ 0) (he : u ^ 3 = v ^ 3) :
    ∃ g : Mu, (g.val : ℂ) * v = u := by
  have hd : (u / v) ^ 3 = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hv)]
  have hn : u / v ≠ 0 := by intro h; simp [h] at hd
  exact ⟨⟨Units.mk0 _ hn, (mem_rootsOfUnity' ..).mpr hd⟩, div_mul_cancel₀ _ hv⟩

private lemma cube_orbit :
    ∀ {w v : ℂ × ℂ}, cubeMap w = cubeMap v ↔ w ∈ MulAction.orbit Mu v := by
  intro w v
  constructor
  · intro he
    obtain ⟨⟨h₁, h₂⟩, hm⟩ := Prod.mk.inj he |>.imp_left Prod.mk.inj
    by_cases hv : v.1 ≠ 0
    · obtain ⟨g, hg⟩ := phase_ratio hv h₁
      refine ⟨g, Prod.ext hg ?_⟩
      change (g.val : ℂ)⁻¹ * v.2 = w.2
      rw [inv_mul_eq_iff_eq_mul₀ g.val.ne_zero]
      apply mul_left_cancel₀ hv
      rw [← mul_assoc, mul_comm v.1 (g.val : ℂ), hg]
      exact hm.symm
    · have hv0 := not_not.mp hv
      have hw0 : w.1 = 0 := by simpa [hv0] using h₁
      by_cases hv2 : v.2 = 0
      · have hw2 : w.2 = 0 := by simpa [hv2] using h₂
        refine ⟨1, ?_⟩
        change (1 : Mu) • v = w
        rw [one_smul]
        exact Prod.ext (hv0.trans hw0.symm) (hv2.trans hw2.symm)
      obtain ⟨g, hg⟩ := phase_ratio hv2 h₂
      exact ⟨g⁻¹, Prod.ext (by change _ * v.1 = w.1; simp [hw0, hv0])
        (by change ((↑(g.val⁻¹) : ℂ)⁻¹) * v.2 = w.2; simpa using hg)⟩
  · rintro ⟨g, rfl⟩
    have hg := (mem_rootsOfUnity' 3 g.val).mp g.prop
    change cubeMap ((g.val : ℂ) * v.1, (g.val : ℂ)⁻¹ * v.2) = cubeMap v
    have he : (g.val : ℂ) * v.1 * ((g.val : ℂ)⁻¹ * v.2) = v.1 * v.2 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ g.val.ne_zero, one_mul]
    simp [cubeMap, mul_pow, inv_pow, hg, he]

private lemma cube_cover :
    IsCoveringMapOn (Set.rangeFactorization cubeMap) {x | x.val ≠ 0} := by
  let instCubeContinuous : ContinuousConstSMul Mu (ℂ × ℂ) :=
    ⟨fun g => (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)⟩
  have hq := (cubeMap_proper.isClosedMap.subtype_mk fun w => ⟨w, rfl⟩).isQuotientMap
    cubeMap_proper.continuous.rangeFactorization Set.rangeFactorization_surjective
  refine (hq.isCoveringMapOn_of_properlyDiscontinuousSMul (G := Mu)
    (fun {_ _} => Subtype.ext_iff.trans cube_orbit)).mono ?_
  rintro ⟨_, ⟨w, rfl⟩⟩ hw
  refine ⟨w, eq_bot_iff.mpr fun g hg => ?_, rfl⟩
  change g = 1
  have he := MulAction.mem_stabilizer_iff.mp hg
  apply Subtype.ext
  apply Units.ext
  by_cases h : w.1 = 0
  · have hn : w.2 ≠ 0 := by rintro hz; exact hw (by simp [cubeMap, h, hz])
    have ha : (g.val : ℂ)⁻¹ * w.2 = w.2 := congrArg Prod.snd he
    have hb := mul_right_cancel₀ hn (ha.trans (one_mul _).symm)
    simpa using hb
  · have ha : (g.val : ℂ) * w.1 = w.1 := congrArg Prod.fst he
    exact mul_right_cancel₀ h (ha.trans (one_mul _).symm)

private lemma lift_cubes (a b c : ℂ → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hm : ∀ z, a z * b z = c z ^ 3) (hn : ∀ z, a z ≠ 0 ∨ b z ≠ 0) :
    ∃ u v : ℂ → ℂ, Continuous u ∧ Continuous v ∧
      ∀ z, u z ^ 3 = a z ∧ v z ^ 3 = b z ∧ u z * v z = c z := by
  have hr (z) : ((a z, b z), c z) ∈ Set.range cubeMap := by
    by_cases h : a z = 0
    · obtain ⟨v, hv⟩ : ∃ v : ℂ, v ^ 3 = b z := ⟨_, Complex.cpow_nat_inv_pow _ (by decide)⟩
      have hc0 : c z = 0 := by simpa [h] using (hm z).symm
      exact ⟨(0, v), by simp [cubeMap, h, hv, hc0]⟩
    obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ 3 = a z := ⟨_, Complex.cpow_nat_inv_pow _ (by decide)⟩
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact h hu.symm
    exact ⟨(u, c z / u), by simp [cubeMap, hu, div_pow, ← hm, h, mul_div_cancel₀ _ hu0]⟩
  let f : C(ℂ, Set.range cubeMap) :=
    ⟨fun z => ⟨_, hr z⟩, ((ha.prodMk hb).prodMk hc).subtype_mk _⟩
  obtain ⟨e, he⟩ := Set.rangeFactorization_surjective (f 0)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := cube_cover.existsUnique_continuousMap_lifts f he fun z h => by
    obtain h0 : (a z, b z) = (0, 0) := congrArg Prod.fst h
    obtain ⟨ha0, hb0⟩ := Prod.mk.inj h0
    exact (hn z).elim (· ha0) (· hb0)
  refine ⟨_, _, continuous_fst.comp F.continuous, continuous_snd.comp F.continuous, fun z => ?_⟩
  have heq := congrArg Subtype.val (congrFun hF z)
  exact ⟨congrArg (fun p : (ℂ × ℂ) × ℂ => p.1.1) heq,
    congrArg (fun p : (ℂ × ℂ) × ℂ => p.1.2) heq, congrArg Prod.snd heq⟩

private def coordA (t : ℝ) (p : R3) := cubicCoord p / phase t ^ 3

private def coordB (t : ℝ) (p : R3) := squareCoord p / phase t ^ 2

-- The second coordinate cuts out the knot. The first increases along its orientation.
private def chart (t : ℝ) (p : R3) : ℝ × ℂ :=
  ((coordA t p).im, coordA t p ^ 2 - coordB t p ^ 3)

private lemma coords_smooth : ContDiff ℝ (⊤ : ℕ∞) cubicCoord ∧
    ContDiff ℝ (⊤ : ℕ∞) squareCoord := by
  have hpr (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : R3 => p i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hr : ContDiff ℝ (⊤ : ℕ∞) radiusSq := by unfold radiusSq; fun_prop
  have hn3 (p : R3) : 3 * (radiusSq p + 1) ≠ 0 := mul_ne_zero (by norm_num) (radius_pos p).ne'
  have hn2 (p : R3) : 2 * (radiusSq p + 1) ≠ 0 := mul_ne_zero (by norm_num) (radius_pos p).ne'
  constructor
  · apply Complex.equivRealProdCLM.symm.contDiff.comp (f := fun p : R3 =>
      (5 * (radiusSq p - 1) / (3 * (radiusSq p + 1)), 10 * p 2 / (3 * (radiusSq p + 1))))
    fun_prop (disch := assumption)
  · apply Complex.equivRealProdCLM.symm.contDiff.comp (f := fun p : R3 =>
      (5 * p 0 / (2 * (radiusSq p + 1)), 5 * p 1 / (2 * (radiusSq p + 1))))
    fun_prop (disch := assumption)

private lemma chart_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry chart) := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) phase := phase_smooth
  have h₁ := coords_smooth.1
  have h₂ := coords_smooth.2
  have hinv (t : ℝ) : (phase t)⁻¹ = phase (-t) := by
    simpa only [phase, inv_one] using circleMap_zero_inv 1 t
  have ha : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry coordA) := by
    unfold Function.uncurry coordA
    simp only [div_eq_mul_inv, ← inv_pow, hinv]
    fun_prop
  have hb : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry coordB) := by
    unfold Function.uncurry coordB
    simp only [div_eq_mul_inv, ← inv_pow, hinv]
    fun_prop
  exact (Complex.imCLM.contDiff.comp ha).prodMk ((ha.pow 2).sub (hb.pow 3))

private lemma chart_second (t : ℝ) (p : R3) : (chart t p).2 = discr p / phase t ^ 6 := by
  unfold chart coordA coordB discr
  dsimp
  ring

private lemma chart_curve (s t : ℝ) : chart t (trefoilCurve s) =
    (((phase s / phase t) ^ 3).im, 0) := by
  have hn : phase t ≠ 0 := circleMap_ne_center one_ne_zero
  apply Prod.ext
  · simp only [chart, coordA, (curve_coords s).1, div_pow]
  · have he : discr (trefoilCurve s) = 0 := (discr_zero _).mpr ⟨s, rfl⟩
    rw [chart_second, he, zero_div]

private lemma project_diff {a b : ℂ} (hn : 5 - 3 * a.re ≠ 0) :
    DifferentiableAt ℝ (Function.uncurry project) (a, b) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiableAt.comp
    (f := fun p : ℂ × ℂ => ![4 * p.2.re / (5 - 3 * p.1.re), 4 * p.2.im / (5 - 3 * p.1.re),
      3 * p.1.im / (5 - 3 * p.1.re)])
  apply differentiableAt_pi.mpr
  intro i
  have hr : DifferentiableAt ℝ (fun z : ℂ => z.re) a := Complex.reCLM.differentiableAt
  have hi : DifferentiableAt ℝ (fun z : ℂ => z.im) a := Complex.imCLM.differentiableAt
  have hr' : DifferentiableAt ℝ (fun z : ℂ => z.re) b := Complex.reCLM.differentiableAt
  have hi' : DifferentiableAt ℝ (fun z : ℂ => z.im) b := Complex.imCLM.differentiableAt
  fin_cases i
  · change DifferentiableAt ℝ (fun x : ℂ × ℂ => 4 * x.2.re / (5 - 3 * x.1.re)) (a, b)
    fun_prop (disch := assumption)
  · change DifferentiableAt ℝ (fun x : ℂ × ℂ => 4 * x.2.im / (5 - 3 * x.1.re)) (a, b)
    fun_prop (disch := assumption)
  · change DifferentiableAt ℝ (fun x : ℂ × ℂ => 3 * x.1.im / (5 - 3 * x.1.re)) (a, b)
    fun_prop (disch := assumption)

private lemma normalized_tangent {A B : ℝ → ℂ} {α β : ℂ}
    (hα : HasDerivAt A α 0) (hβ : HasDerivAt B β 0) (ha : A 0 = 1) (hb : B 0 = 1)
    (hs : ∀ s, 9 * ‖A s‖ ^ 2 + 16 * ‖B s‖ ^ 2 = 25)
    (hz : HasDerivAt (fun s => ((A s).im, A s ^ 2 - B s ^ 3)) (0 : ℝ × ℂ) 0) :
    α = 0 ∧ β = 0 := by
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hα).unique hz.fst
  have hdD := ((hα.fun_pow 2).sub (hβ.fun_pow 3)).unique hz.snd
  simp only [ha, hb, one_pow, mul_one, Prod.snd_zero] at hdD
  have h := ((hα.norm_sq.const_mul 9).add (hβ.norm_sq.const_mul 16))
  change HasDerivAt (fun x => 9 * ‖A x‖ ^ 2 + 16 * ‖B x‖ ^ 2) _ 0 at h
  rw [funext hs] at h
  have hreal := h.unique (hasDerivAt_const 0 25)
  simp [ha, hb] at hreal
  have hRe := congrArg Complex.re hdD
  have hIm := congrArg Complex.im hdD
  norm_num [Complex.mul_re, Complex.mul_im] at hRe hIm
  change α.im = 0 at him
  exact ⟨Complex.ext (by change α.re = 0; linarith) him,
    Complex.ext (by change β.re = 0; linarith) (by change β.im = 0; linarith)⟩

private lemma recover_tangent {line : ℝ → R3} {v : R3} (hl : HasDerivAt line v 0)
    (hca : HasDerivAt (cubicCoord ∘ line) 0 0)
    (hcb : HasDerivAt (squareCoord ∘ line) 0 0)
    (hn : 5 - 3 * (cubicCoord (line 0)).re ≠ 0) : v = 0 := by
  have hp := project_diff (b := squareCoord (line 0)) hn
  have h := hp.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (HasDerivAt.prodMk hca hcb)
  have he : (Function.uncurry project ∘ fun s => (cubicCoord (line s), squareCoord (line s))) =
      line := funext fun s => project_coords _
  change HasDerivAt (Function.uncurry project ∘ fun s =>
    (cubicCoord (line s), squareCoord (line s)))
    (fderiv ℝ (Function.uncurry project) (cubicCoord (line 0), squareCoord (line 0)) 0) (0 : ℝ) at h
  rw [map_zero, he] at h
  exact hl.unique h

private lemma chart_slice (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (chart t) :=
  chart_smooth.comp (f := fun x : R3 => (t, x)) (contDiff_const.prodMk contDiff_id)

private lemma chart_injective (t : ℝ) :
    Function.Injective (fderiv ℝ (chart t) (trefoilCurve t)) := by
  let p := trefoilCurve t
  have hu : phase t ≠ 0 := circleMap_ne_center one_ne_zero
  have hA : coordA t p = 1 := by simp [coordA, p, (curve_coords t).1, hu]
  have hB : coordB t p = 1 := by simp [coordB, p, (curve_coords t).2, hu]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let line := fun s : ℝ => p + s • v
  have hl : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const v |>.const_add p)
  have hl0 : line 0 = p := by simp [line]
  have hca := ((coords_smooth.1.differentiable (by simp)) (line 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hcb := ((coords_smooth.2.differentiable (by simp)) (line 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hd := (chart_slice t).differentiable (by simp) (line 0)
  have hz : HasDerivAt (chart t ∘ line) 0 0 := by
    have h := hd.hasFDerivAt.comp_hasDerivAt 0 hl
    rwa [hl0, hv] at h
  have hca' : HasDerivAt (coordA t ∘ line) (fderiv ℝ cubicCoord (line 0) v / phase t ^ 3) 0 :=
    hca.div_const _
  have hcb' : HasDerivAt (coordB t ∘ line) (fderiv ℝ squareCoord (line 0) v / phase t ^ 2) 0 :=
    hcb.div_const _
  obtain ⟨ha, hb⟩ := normalized_tangent (A := coordA t ∘ line) (B := coordB t ∘ line)
    hca' hcb' (by simpa only [Function.comp_apply, hl0] using hA)
    (by simpa only [Function.comp_apply, hl0] using hB) (fun s => by
      simpa [coordA, coordB, norm_div, norm_pow, phase_unit] using coords_sphere (line s)) hz
  apply recover_tangent hl
  · rwa [(div_eq_zero_iff.mp ha).resolve_right (pow_ne_zero _ hu)] at hca
  · rwa [(div_eq_zero_iff.mp hb).resolve_right (pow_ne_zero _ hu)] at hcb
  · rw [hl0, (curve_coords t).1]
    exact (project_den (by simp [phase_unit])).ne'

private lemma slice_smooth {f : ℝ → R3 → R3} (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma isotopy_det_pos (H : AmbientIsotopy) (t : ℝ) (p : R3) :
    0 < (fderiv ℝ (H.H t) p).det := by
  let d := fun s => (fderiv ℝ (H.H s) p).det
  have hc : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (Continuous.fderiv H.smooth continuous_const (by simp))
  have h0 : d 0 = 1 := by simp [d, H.start, ContinuousLinearMap.det]
  by_contra! h
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc (show (0 : ℝ) ∈ Set.Icc (d t) (d 0) by
    exact ⟨h, h0.symm ▸ zero_le_one⟩)
  have hf := (slice_smooth H.smooth s).differentiable (by simp) p
  have hg := (slice_smooth H.smooth_inv s).differentiable (by simp) (H.H s p)
  have hi : H.Hinv s ∘ H.H s = id := funext (H.inv_left s)
  have he := fderiv_comp p hg hf
  rw [hi, fderiv_id] at he
  have hprod := congrArg (fun L : R3 →L[ℝ] R3 => L.det) he
  change (LinearMap.id (R := ℝ) (M := R3)).det =
    ((fderiv ℝ (H.Hinv s) (H.H s p)).toLinearMap.comp (fderiv ℝ (H.H s) p).toLinearMap).det
    at hprod
  rw [LinearMap.det_id, LinearMap.det_comp] at hprod
  change 1 = _ * d s at hprod
  simp [hs] at hprod

private def mirrorMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, -1]

private def mirrorLinear : R3 →L[ℝ] R3 :=
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toLinearEquiv
  (e.toLinearMap ∘ₗ mirrorMatrix.toLin' ∘ₗ e.symm.toLinearMap).toContinuousLinearMap

private lemma mirror_apply (p : R3) : mirrorLinear p = reflectZ p := by
  ext i
  change (mirrorMatrix.toLin' p.ofLp) i = _
  rw [Matrix.toLin'_apply, mirrorMatrix, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [reflectZ]

private lemma mirror_det : mirrorLinear.det = -1 := by
  unfold mirrorLinear ContinuousLinearMap.det
  rw [LinearMap.coe_toContinuousLinearMap, LinearMap.det_conj, LinearMap.det_toLin',
    mirrorMatrix, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

private lemma mirror_twice (p : R3) : reflectZ (reflectZ p) = p := by
  ext i
  by_cases h : i = 2 <;> simp [reflectZ, h]

private lemma negative_symmetry_of_not_chiral {K : Knot} (h : ¬ K.Chiral) :
    ∃ (F : R3 ≃ₜ R3) (σ : CircleReparam), ContDiff ℝ (⊤ : ℕ∞) F ∧
      (∀ p, (fderiv ℝ F p).det < 0) ∧ ∀ t, F (K.curve t) = K.curve (σ.f t) := by
  classical
  unfold Knot.Chiral at h
  obtain ⟨H, σ, he⟩ := Classical.not_not.mp h
  let F : R3 ≃ₜ R3 :=
    { toFun := mirrorLinear ∘ H.H 1
      invFun := H.Hinv 1 ∘ mirrorLinear
      left_inv := fun p => by
        simp only [Function.comp_apply, mirror_apply, mirror_twice, H.inv_left]
      right_inv := fun p => by
        simp only [Function.comp_apply, H.inv_right, mirror_apply, mirror_twice]
      continuous_toFun := mirrorLinear.continuous.comp (slice_smooth H.smooth 1).continuous
      continuous_invFun := (slice_smooth H.smooth_inv 1).continuous.comp mirrorLinear.continuous }
  refine ⟨F, σ, mirrorLinear.contDiff.comp (slice_smooth H.smooth 1), fun p => ?_, fun t => ?_⟩
  · change (fderiv ℝ (mirrorLinear ∘ H.H 1) p).det < 0
    rw [mirrorLinear.fderiv_comp_left ((slice_smooth H.smooth 1).differentiable (by simp) p)]
    change (mirrorLinear.toLinearMap.comp (fderiv ℝ (H.H 1) p).toLinearMap).det < 0
    rw [LinearMap.det_comp]
    exact mul_neg_of_neg_of_pos (mirror_det.trans_lt (by norm_num)) (isotopy_det_pos H 1 p)
  · exact (mirror_apply _).trans ((congrArg reflectZ (he t)).trans (mirror_twice _))

private abbrev Model := ℝ × ℂ

private def coordinates : (Fin 3 → ℝ) ≃ₗ[ℝ] Model where
  toFun v := (v 0, ⟨v 1, v 2⟩)
  invFun v := ![v.1, v.2.re, v.2.im]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := rfl
  map_add' _ _ := rfl
  map_smul' a w := by
    apply Prod.ext
    · rfl
    · change (⟨a * w 1, a * w 2⟩ : ℂ) = a • ⟨w 1, w 2⟩
      apply Complex.ext <;> simp [Complex.real_smul]

private lemma coordinates_apply (v : Fin 3 → ℝ) : coordinates v = (v 0, ⟨v 1, v 2⟩) := rfl

open scoped ComplexConjugate in
private lemma normal_decomposition (L : Model →L[ℝ] Model) {s : ℝ}
    (hL : L.det < 0) (hs : 0 < s) (he : L (1, 0) = (s, 0)) :
    ∃ a b : ℂ, ‖a‖ < ‖b‖ ∧ ∀ z : ℂ, (L (0, z)).2 = a * z + b * conj z := by
  let u := (L (0, 1)).2
  let v := (L (0, Complex.I)).2
  let T := coordinates.symm.toLinearMap ∘ₗ L.toLinearMap ∘ₗ coordinates.toLinearMap
  have hT : T.det < 0 := by
    exact (LinearMap.det_conj L.toLinearMap coordinates.symm).trans_lt hL
  have hcol (i : Fin 3) : (LinearMap.toMatrix' T) i 0 = ![s, 0, 0] i := by
    change (coordinates.symm (L (coordinates (Pi.single 0 1)))) i = _
    rw [show coordinates (Pi.single 0 1) = (1, 0) by
      apply Prod.ext
      · simp [coordinates_apply]
      · apply Complex.ext <;> norm_num [coordinates_apply, Pi.single_apply], he]
    fin_cases i <;> rfl
  have h1 : coordinates (Pi.single 1 1) = (0, 1) := by
    apply Prod.ext
    · norm_num [coordinates_apply, Pi.single_apply]
    · apply Complex.ext <;> norm_num [coordinates_apply, Pi.single_apply]
  have h2 : coordinates (Pi.single 2 1) = (0, Complex.I) := by
    apply Prod.ext
    · norm_num [coordinates_apply, Pi.single_apply]
    · apply Complex.ext <;> norm_num [coordinates_apply, Pi.single_apply]
  have hminor : u.re * v.im - v.re * u.im < 0 := by
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_three] at hT
    simp only [Fin.isValue, hcol, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
      LinearMap.toMatrix'_apply, Matrix.cons_val_one, mul_zero, zero_mul, sub_zero,
      Matrix.cons_val, add_zero, sub_neg] at hT
    change s * (coordinates.symm (L (coordinates (Pi.single 1 1)))) 1 *
      (coordinates.symm (L (coordinates (Pi.single 2 1)))) 2 <
      s * (coordinates.symm (L (coordinates (Pi.single 2 1)))) 1 *
      (coordinates.symm (L (coordinates (Pi.single 1 1)))) 2 at hT
    rw [h1, h2] at hT
    change s * u.re * v.im < s * v.re * u.im at hT
    by_contra! hn
    nlinarith only [hT, mul_nonneg hs.le hn]
  refine ⟨(u - Complex.I * v) / 2, (u + Complex.I * v) / 2, ?_, fun z => ?_⟩
  · rw [norm_div, norm_div, div_lt_div_iff_of_pos_right (by norm_num)]
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    nlinarith only [hminor]
  · have heq : ((0, z) : Model) =
        z.re • ((0, 1) : Model) + z.im • ((0, Complex.I) : Model) := by
      apply Prod.ext
      · simp
      · apply Complex.ext <;> simp [Complex.real_smul]
    rw [heq, map_add, map_smul, map_smul]
    change z.re • u + z.im • v = _
    apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

private def chartDeriv (t : ℝ) : R3 ≃L[ℝ] Model :=
  (LinearEquiv.ofBijective (fderiv ℝ (chart t) (trefoilCurve t)).toLinearMap
    ⟨chart_injective t, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := R3) (V₂ := Model)
      (by norm_num [Model, R3, Module.finrank_prod, Complex.finrank_real_complex])).mp
        (chart_injective t)⟩).toContinuousLinearEquiv

private lemma chartDeriv_coe (t : ℝ) : (chartDeriv t).toContinuousLinearMap =
    fderiv ℝ (chart t) (trefoilCurve t) := rfl

private lemma chart_hasDeriv (t : ℝ) :
    HasFDerivAt (chart t) (chartDeriv t).toContinuousLinearMap (trefoilCurve t) := by
  rw [chartDeriv_coe]
  exact ((chart_slice t).differentiable (by simp) _).hasFDerivAt

private lemma chart_zero (t : ℝ) : chart t (trefoilCurve t) = 0 := by
  have h : phase t ≠ 0 := circleMap_ne_center one_ne_zero
  simp [chart_curve, h]

private lemma chart_tangent (t : ℝ) :
    chartDeriv t (deriv trefoilCurve t) = (3, 0) := by
  have he : chart t ∘ trefoilCurve = fun s => (Real.sin (3 * (s - t)), 0) := by
    funext s
    rw [Function.comp_apply, chart_curve]
    simp [phase, div_eq_mul_inv, circleMap_zero_inv, circleMap_zero_mul, circleMap_zero_pow,
      circleMap_zero_im, sub_eq_add_neg]
  have h := (chart_hasDeriv t).comp_hasDerivAt t
    ((curve_smooth.differentiable (by simp) t).hasDerivAt)
  rw [he] at h
  have hd := (Real.hasDerivAt_sin (3 * (t - t))).comp t
    (((hasDerivAt_id' t).sub_const t).const_mul 3)
  simpa using h.unique (HasDerivAt.prodMk hd (hasDerivAt_const t (0 : ℂ)))

private lemma chart_det_sign (s t : ℝ) :
    0 < ((chartDeriv s).symm.trans (chartDeriv t)).toContinuousLinearMap.det := by
  let d := fun u => (((chartDeriv u).toContinuousLinearMap).comp
    (chartDeriv s).symm.toContinuousLinearMap).det
  have hc : Continuous d := by
    simp only [d, chartDeriv_coe]
    exact ContinuousLinearMap.continuous_det.comp
      ((Continuous.fderiv chart_smooth curve_smooth.continuous (by simp)).clm_comp continuous_const)
  have hstart : d s = 1 := by
    change ((chartDeriv s).symm.trans (chartDeriv s)).toLinearEquiv.toLinearMap.det = _
    rw [ContinuousLinearEquiv.symm_trans_self]
    exact LinearMap.det_id
  by_contra! hn
  obtain ⟨u, hu⟩ := intermediate_value_univ t s hc
    (show (0 : ℝ) ∈ Set.Icc (d t) (d s) from ⟨hn, hstart.symm ▸ zero_le_one⟩)
  exact ((chartDeriv s).symm.trans (chartDeriv u)).toLinearEquiv.isUnit_det'.ne_zero hu

private lemma positive_speed (σ : CircleReparam) (t : ℝ) : 0 < deriv σ.f t := by
  apply lt_of_le_of_ne σ.mono.monotone.deriv_nonneg
  intro hz
  have he : σ.finv ∘ σ.f = id := funext σ.left_inv
  have hd := deriv_comp t (σ.smooth_inv.differentiable (by simp) _) (σ.smooth.differentiable
    (by simp) t)
  simp [he, ← hz] at hd

private def transitionLinear (t s : ℝ) (D : R3 →L[ℝ] R3) : Model →L[ℝ] Model :=
  (chartDeriv s).toContinuousLinearMap.comp (D.comp (chartDeriv t).symm.toContinuousLinearMap)

private lemma transition_det {t s : ℝ} {D : R3 →L[ℝ] R3} (hD : D.det < 0) :
    (transitionLinear t s D).det < 0 := by
  let e := (chartDeriv t).toLinearEquiv
  let f := (chartDeriv s).toLinearEquiv
  let c := e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.symm.toLinearMap
  have hc : c.det = D.det := LinearMap.det_conj _ _
  have heq : (transitionLinear t s D).toLinearMap = (e.symm.trans f).toLinearMap ∘ₗ c := by
    apply LinearMap.ext
    intro v
    change f (D (e.symm v)) = f (e.symm (e (D (e.symm v))))
    rw [e.symm_apply_apply]
  change (transitionLinear t s D).toLinearMap.det < 0
  rw [heq, LinearMap.det_comp, hc]
  exact mul_neg_of_pos_of_neg (chart_det_sign t s) hD

private lemma transition_axis {F : R3 → R3} (σ : CircleReparam)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (he : ∀ t, F (trefoilCurve t) = trefoilCurve (σ.f t)) (t : ℝ) :
    transitionLinear t (σ.f t) (fderiv ℝ F (trefoilCurve t)) (1, 0) = (deriv σ.f t, 0) := by
  let L := transitionLinear t (σ.f t) (fderiv ℝ F (trefoilCurve t))
  have hc := curve_smooth.differentiable (by simp)
  have h1 := ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hc t).hasDerivAt
  have h2 := (hc (σ.f t)).hasDerivAt.scomp t ((σ.smooth.differentiable (by simp) t).hasDerivAt)
  rw [show F ∘ trefoilCurve = trefoilCurve ∘ σ.f from funext he] at h1
  have hv := h1.unique h2
  have h3 : L (3, 0) = deriv σ.f t • ((3, 0) : Model) := by
    change chartDeriv _ (fderiv ℝ F _ ((chartDeriv t).symm (3, 0))) = _
    rw [← chart_tangent t, ContinuousLinearEquiv.symm_apply_apply, hv, map_smul,
      chart_tangent, chart_tangent]
  have heq : ((3, 0) : Model) = (3 : ℝ) • ((1, 0) : Model) := by ext <;> norm_num
  rw [heq, map_smul, smul_comm (deriv σ.f t)] at h3
  have := (smul_right_injective Model (show (3 : ℝ) ≠ 0 by norm_num)) h3
  simpa [L] using this

open scoped ComplexConjugate in
private lemma normal_estimate {G : Model → Model} {L : Model →L[ℝ] Model}
    (hG : HasStrictFDerivAt G L 0) (haxis : ∀ᶠ x : Model in 𝓝 0, (G (x.1, 0)).2 = 0)
    {a b : ℂ} (hab : ‖a‖ < ‖b‖) (hL : ∀ z : ℂ, (L (0, z)).2 = a * z + b * conj z) :
    ∃ k < ‖b‖, 0 ≤ k ∧ ∀ᶠ x : Model in 𝓝 0, ‖(G x).2 - b * conj x.2‖ ≤ k * ‖x.2‖ := by
  let ε := (‖b‖ - ‖a‖) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε + ‖a‖, by dsimp [ε]; linarith, by positivity, ?_⟩
  have hcont : Tendsto (fun x : Model => (x, (x.1, (0 : ℂ)))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds (continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hcont.eventually (hG.isLittleO.bound hε), haxis] with x hx h0
  have he : x - (x.1, 0) = (0, x.2) := by ext <;> simp
  change ‖G x - G (x.1, 0) - L (x - (x.1, 0))‖ ≤ ε * ‖x - (x.1, 0)‖ at hx
  rw [he, show ‖((0, x.2) : Model)‖ = ‖x.2‖ by simp [Prod.norm_def]] at hx
  have e := (norm_snd_le (G x - G (x.1, 0) - L (0, x.2))).trans hx
  change ‖(G x).2 - (G (x.1, 0)).2 - (L (0, x.2)).2‖ ≤ _ at e
  rw [h0, sub_zero, hL] at e
  calc
    ‖(G x).2 - b * conj x.2‖ = ‖((G x).2 - (a * x.2 + b * conj x.2)) + a * x.2‖ := by ring_nf
    _ ≤ ε * ‖x.2‖ + ‖a * x.2‖ := (norm_add_le _ _).trans (add_le_add_left e _)
    _ = _ := by rw [norm_mul, add_mul]

private lemma chart_strict (t : ℝ) :
    HasStrictFDerivAt (chart t) (chartDeriv t).toContinuousLinearMap (trefoilCurve t) :=
  (chart_slice t).contDiffAt.hasStrictFDerivAt (chart_hasDeriv t) (by simp)

open scoped ComplexConjugate in
private lemma symmetry_estimate {F : R3 → R3} (σ : CircleReparam)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hdet : ∀ p, (fderiv ℝ F p).det < 0)
    (he : ∀ t, F (trefoilCurve t) = trefoilCurve (σ.f t)) (t : ℝ) :
    ∃ b : ℂ, ∃ k < ‖b‖, 0 ≤ k ∧ ∀ᶠ p in 𝓝 (trefoilCurve t),
      ‖discr (F p) - b * conj (discr p)‖ ≤ k * ‖discr p‖ := by
  let s := σ.f t
  let p := trefoilCurve t
  let inv := (chart_strict t).localInverse (chart t) (chartDeriv t) p
  let G := chart s ∘ F ∘ inv
  let L := transitionLinear t s (fderiv ℝ F p)
  have h0 : (chart t) p = 0 := chart_zero t
  have hi : inv 0 = p := h0 ▸ (chart_strict t).localInverse_apply_image
  have hG : HasStrictFDerivAt G L 0 := by
    have h := (chart_strict s)
    rw [← he t] at h
    change HasStrictFDerivAt (chart s) _ (F p) at h
    rw [← hi] at h
    have hf := hF.contDiffAt.hasStrictFDerivAt
      ((hF.differentiable (by simp) (inv 0)).hasFDerivAt) (by simp)
    have hin : HasStrictFDerivAt inv (chartDeriv t).symm.toContinuousLinearMap 0 :=
      h0 ▸ (chart_strict t).to_localInverse
    have hcomp := h.comp (0 : Model) (hf.comp (0 : Model) hin)
    rw [hi] at hcomp
    exact hcomp
  obtain ⟨a, b, hab, hL⟩ := normal_decomposition L (transition_det (hdet p))
    (positive_speed σ t) (transition_axis σ hF he t)
  have hax : ∀ᶠ x : Model in 𝓝 0, (G (x.1, 0)).2 = 0 := by
    have hr : ∀ᶠ x in 𝓝 (0 : Model), chart t (inv x) = x :=
      h0 ▸ (chart_strict t).eventually_right_inverse
    have ht : Tendsto (fun x : Model => (x.1, (0 : ℂ))) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hr] with x hx
    have hd := congrArg Prod.snd hx
    rw [chart_second] at hd
    have hn : phase t ≠ 0 := circleMap_ne_center one_ne_zero
    obtain ⟨u, hu⟩ := (discr_zero _).mp ((div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero _ hn))
    change (chart s (F (inv (x.1, 0)))).2 = 0
    rw [← hu, show F (trefoil.curve u) = trefoilCurve (σ.f u) from he u, chart_curve]
  obtain ⟨k, hk, hk0, hest⟩ := normal_estimate hG hax hab hL
  let A := phase s ^ 6
  let B := phase t ^ 6
  have hA : ‖A‖ = 1 := by simp [A, phase_unit]
  have hB : ‖B‖ = 1 := by simp [B, phase_unit]
  have hnA : A ≠ 0 := fun z => by simp [z] at hA
  refine ⟨A * b / conj B, k, by simpa [norm_div, norm_mul, hA, hB] using hk, hk0, ?_⟩
  have ht : Tendsto (chart t) (𝓝 p) (𝓝 0) := h0 ▸ (chart_hasDeriv t).continuousAt.tendsto
  filter_upwards [ht.eventually hest, (chart_strict t).eventually_left_inverse] with x hx hi'
  change ‖(chart s (F (inv (chart t x)))).2 - b * conj (chart t x).2‖ ≤ _ at hx
  change inv (chart t x) = x at hi'
  rw [hi', chart_second, chart_second] at hx
  change ‖discr (F x) / A - b * conj (discr x / B)‖ ≤ k * ‖discr x / B‖ at hx
  rw [norm_div, hB, div_one] at hx
  calc
    _ = ‖A * (discr (F x) / A - b * conj (discr x / B))‖ := by
      congr 1
      rw [map_div₀, mul_sub, mul_div_cancel₀ _ hnA]
      ring
    _ ≤ _ := by simpa [norm_mul, hA] using hx

-- A uniform angular margin keeps nonzero values in one open half-plane near a zero.
private def Directed {X : Type*} [TopologicalSpace X] (f : X → ℂ) (x : X) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, ε * ‖f y‖ ≤ (f y * c).re

private lemma Directed.congr {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {x : X}
    (h : Directed f x) (he : f =ᶠ[𝓝 x] g) : Directed g x := by
  obtain ⟨c, hc, ε, hε, hh⟩ := h
  refine ⟨c, hc, ε, hε, ?_⟩
  filter_upwards [he, hh] with y hy h using hy ▸ h

private lemma Directed.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → ℂ} {g : X → Y} {x : X} (h : Directed f (g x)) (hc : ContinuousAt g x) :
    Directed (f ∘ g) x := by
  obtain ⟨c, hn, ε, hε, hh⟩ := h
  exact ⟨c, hn, ε, hε, hc.tendsto.eventually hh⟩

private lemma Directed.mul {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {x : X}
    (h : Directed f x) (hc : ContinuousAt g x) (hn : g x ≠ 0) :
    Directed (fun y => f y * g y) x := by
  obtain ⟨c, hc0, ε, hε, hh⟩ := h
  let d := c / g x
  have he : g x * d = c := by dsimp [d]; field_simp
  have hd : ContinuousAt (fun y => g y * d - c) x := (hc.mul continuousAt_const).sub
    continuousAt_const
  have hsmall : ∀ᶠ y in 𝓝 x, ‖g y * d - c‖ < ε / 2 := hd.norm.eventually_lt
    continuousAt_const (by rw [he, sub_self, norm_zero]; positivity)
  have hbig : ∀ᶠ y in 𝓝 x, ‖g y‖ < ‖g x‖ + 1 :=
    hc.norm.eventually_lt continuousAt_const (by linarith)
  refine ⟨d, div_ne_zero hc0 hn, (ε / 2) / (‖g x‖ + 1), by positivity, ?_⟩
  filter_upwards [hh, hsmall, hbig] with y hy hs hb
  have hb' := mul_le_mul_of_nonneg_left hb.le (show 0 ≤ ε / 2 / (‖g x‖ + 1) by positivity)
  have he' : ε / 2 / (‖g x‖ + 1) * (‖g x‖ + 1) = ε / 2 :=
    div_mul_cancel₀ _ (by positivity)
  rw [he'] at hb'
  have herr : |(f y * (g y * d - c)).re| ≤ ‖f y‖ * (ε / 2) :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; gcongr)
  have hl := (abs_le.mp herr).1
  rw [mul_sub, Complex.sub_re, ← mul_assoc] at hl
  rw [norm_mul]
  nlinarith only [hl, hy, mul_le_mul_of_nonneg_right hb' (norm_nonneg (f y))]

open scoped ComplexConjugate in
private lemma directed_of_estimate {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {x : X}
    {b : ℂ} {k : ℝ} (hk : k < ‖b‖) (hk0 : 0 ≤ k)
    (he : ∀ᶠ y in 𝓝 x, ‖f y - b * conj (g y)‖ ≤ k * ‖g y‖) :
    Directed (fun y => f y * g y) x := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (hk0.trans_lt hk).ne'
  let C := ‖b‖ + k
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨conj b, by simpa using hb, (‖b‖ - k) * ‖b‖ / C, by positivity, ?_⟩
  filter_upwards [he] with y hy
  let z := g y
  let w := f y
  have h1 : ‖w‖ ≤ C * ‖z‖ := by
    calc
      ‖w‖ ≤ ‖w - b * conj z‖ + ‖b * conj z‖ := by
        simpa only [add_comm] using norm_le_norm_add_norm_sub' w (b * conj z)
      _ ≤ _ := by rw [norm_mul, Complex.norm_conj]; dsimp [C]; linarith
  have h2 := (Complex.abs_re_le_norm ((w - b * conj z) * z * conj b)).trans <|
    show ‖(w - b * conj z) * z * conj b‖ ≤ k * ‖z‖ * ‖z‖ * ‖b‖ by
      simp only [norm_mul, Complex.norm_conj]
      gcongr
  have heq : (w - b * conj z) * z * conj b =
      w * z * conj b - (‖z‖ ^ 2 * ‖b‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, ← Complex.mul_conj]
    ring
  have h3 := (abs_le.mp h2).1
  rw [heq, Complex.sub_re, Complex.ofReal_re] at h3
  change (‖b‖ - k) * ‖b‖ / C * ‖w * z‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (‖b‖ - k) * ‖b‖ / C * (C * ‖z‖ * ‖z‖) := by gcongr
    _ = (‖b‖ - k) * ‖b‖ * ‖z‖ ^ 2 := by field_simp
    _ ≤ _ := by nlinarith only [h3]

-- Patch the local choices of half-plane by convexity, prescribing the inverse on B.
private lemma direction_selection {X : Type*} [MetricSpace X] {g : X → ℂ} {B : Set X}
    (hg : Continuous g) (hB : IsClosed B) (hfree : ∀ x ∈ B, g x ≠ 0)
    (hfin : {x | g x = 0}.Finite) (hdir : ∀ x, g x = 0 → Directed g x) :
    ∃ h : X → ℂ, Continuous h ∧ (∀ x, h x ≠ 0) ∧
      (∀ x, g x ≠ 0 → 0 < (g x * h x).re) ∧ ∀ x ∈ B, h x = (g x)⁻¹ := by
  classical
  choose c hc0 ε hε hc using fun x : {x // g x = 0} => hdir x x.prop
  let phaseAt := fun x => if hx : g x = 0 then (c ⟨x, hx⟩)⁻¹ else g x
  let H := fun x => {a : ℂ | 0 < (phaseAt x * a).re} ∩
    {a | x ∈ B → a = (g x)⁻¹}
  have hconv (x) : Convex ℝ (H x) := by
    apply Convex.inter
    · intro a ha b hb s t hs ht he
      change 0 < (phaseAt x * (s • a + t • b)).re
      change 0 < (phaseAt x * a).re at ha
      change 0 < (phaseAt x * b).re at hb
      rw [mul_add, mul_smul_comm, mul_smul_comm, Complex.add_re]
      simp only [Complex.real_smul, Complex.re_ofReal_mul]
      rcases hs.eq_or_lt with h | h
      · subst s; simp_all
      · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg ht hb.le)
    · by_cases hx : x ∈ B <;> simp [hx, convex_singleton, convex_univ]
  obtain ⟨h, hh⟩ := exists_continuous_forall_mem_convex_of_local hconv (fun x => by
    by_cases hx : g x = 0
    · let p : {x // g x = 0} := ⟨x, hx⟩
      have ho : ∀ᶠ y in 𝓝 x, y ∈ ({x | g x = 0} \ {x})ᶜ :=
        (hfin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
      have hne : ∀ᶠ y in 𝓝 x, y ≠ x → g y ≠ 0 := ho.mono fun y hy hxy hgy => hy ⟨hgy, hxy⟩
      have hb := hB.isOpen_compl.mem_nhds (show x ∈ Bᶜ from fun h => hfree x h hx)
      refine ⟨_, (hc p).and (hne.and hb), fun _ => c p, continuousOn_const, ?_⟩
      rintro y ⟨hy, hn, hby⟩
      refine ⟨?_, fun h => (hby h).elim⟩
      by_cases hxy : y = x
      · subst y
        change 0 < (phaseAt x * c p).re
        rw [show phaseAt x = (c p)⁻¹ by simp only [phaseAt, dite_eq_left hx, p],
          inv_mul_cancel₀ (hc0 p)]
        norm_num
      · have hn' := hn hxy
        simpa [phaseAt, hn'] using (mul_pos (hε p) (norm_pos_iff.mpr hn')).trans_le hy
    · let U := {y | g y ≠ 0}
      have hU : IsOpen U := isOpen_ne_fun hg continuous_const
      refine ⟨U, hU.mem_nhds hx, fun y => (g y)⁻¹, hg.continuousOn.inv₀ (fun _ h => h), ?_⟩
      intro y hy
      change g y ≠ 0 at hy
      refine ⟨?_, fun _ => rfl⟩
      change 0 < (phaseAt y * (g y)⁻¹).re
      rw [show phaseAt y = g y from dite_eq_right hy, mul_inv_cancel₀ hy]
      norm_num)
  refine ⟨h, h.continuous, fun x hz => ?_, fun x hx => ?_, fun x hx => (hh x).2 hx⟩
  · have hh' := (hh x).1
    change 0 < (phaseAt x * h x).re at hh'
    simp [hz] at hh'
  · simpa [phaseAt, hx] using (hh x).1

private lemma square_root_disk (D q : ℂ → ℂ) (hD : Continuous D) (hq : Continuous q)
    (hout : ∀ z, 2 ≤ ‖z‖ → D z = 0) (hzero : ∀ z, ‖z‖ < 2 → (D z = 0 ↔ q z = 0))
    (hfin : {z | q z = 0}.Finite)
    (hdir : ∀ z, q z = 0 → Directed (fun y => D y * q y ^ 2) z) :
    ∃ d : ℂ → ℂ, Continuous d ∧ ∀ z, d z ^ 2 = D z := by
  classical
  let U := Metric.ball (0 : ℂ) 2
  have hU : IsOpen U := Metric.isOpen_ball
  have hmem (z : ℂ) : z ∈ U ↔ ‖z‖ < 2 := by simp [U]
  let g := fun z => D z * q z ^ 2
  have hg : Continuous g := hD.mul (hq.pow 2)
  have hz (z : U) : g z = 0 ↔ q z = 0 := by
    simp [g, hzero z ((hmem _).mp z.prop)]
  have hf : {z : U | g z = 0}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun z h => (hz z).mp h
  obtain ⟨h, hc, hne, hpos, _⟩ := direction_selection (B := ∅)
    (hg.comp (continuous_subtype_val (p := fun z => z ∈ U))) isClosed_empty
    (by simp) hf (fun z he => (hdir z ((hz z).mp he)).comp continuous_subtype_val.continuousAt)
  let H := fun z => if h' : z ∈ U then h ⟨z, h'⟩ else 1
  have hh (z : U) : H z = h z := dite_eq_left z.prop
  have hH : ContinuousOn H U := by
    rw [continuousOn_iff_continuous_domRestrict]
    rwa [show U.domRestrict H = h from funext hh]
  let instDiskContractible : ContractibleSpace U :=
    (convex_ball (0 : ℂ) 2).contractibleSpace ⟨0, (hmem _).mpr (by norm_num)⟩
  obtain ⟨v, hv, hv2⟩ := Complex.exists_continuousOn_pow_eq (U := U)
    (inferInstanceAs (SimplyConnectedSpace U)) hU hH
    (by rintro ⟨z, hz, he⟩; exact hne ⟨z, hz⟩ ((hh ⟨z, hz⟩).symm.trans he)) two_ne_zero
  let d := fun z => (g z * H z).sqrt / (q z * v z)
  have hd (z) : d z ^ 2 = D z := by
    by_cases hDz : D z = 0
    · simp [d, g, hDz]
    have hu : z ∈ U := (hmem _).mpr (lt_of_not_ge fun hh => hDz (hout _ hh))
    have hn : H z ≠ 0 := (hh ⟨z, hu⟩).trans_ne (hne _)
    have hqz : q z ≠ 0 := (hzero z ((hmem _).mp hu)).not.mp hDz
    have hs (a : ℂ) : a.sqrt ^ 2 = a := Complex.cpow_nat_inv_pow _ two_ne_zero
    dsimp only [d]
    rw [div_pow, hs, mul_pow, hv2]
    dsimp [g]
    field_simp
  refine ⟨d, continuous_iff_continuousAt.mpr (fun z => ?_), hd⟩
  by_cases he : D z = 0
  · have hn (w : ℂ) : √‖D w‖ = ‖d w‖ := by rw [← hd, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    have hd0 : d z = 0 := by simpa [he] using hd z
    rw [ContinuousAt, hd0, tendsto_zero_iff_norm_tendsto_zero]
    have ht := (Real.continuous_sqrt.comp hD.norm).tendsto z
    change Tendsto (fun w => √‖D w‖) (𝓝 z) (𝓝 (√‖D z‖)) at ht
    rw [he, norm_zero, Real.sqrt_zero] at ht
    simpa only [hn] using ht
  have hu : z ∈ U := (hmem _).mpr (lt_of_not_ge fun hh => he (hout _ hh))
  have hqz : q z ≠ 0 := (hzero z ((hmem _).mp hu)).not.mp he
  have hvz : v z ≠ 0 := by
    intro h0
    have : H z = 0 := by rw [← hv2, h0]; norm_num
    exact hne ⟨z, hu⟩ ((hh ⟨z, hu⟩).symm.trans this)
  have hp := hpos ⟨z, hu⟩ (mul_ne_zero he (pow_ne_zero _ hqz))
  apply ContinuousAt.div _ (hq.continuousAt.mul (hv.continuousAt (hU.mem_nhds hu)))
    (mul_ne_zero hqz hvz)
  apply (Complex.continuousAt_sqrt (Or.inl (le_of_lt ?_))).comp
    (hg.continuousAt.mul (hH.continuousAt (hU.mem_nhds hu)))
  change 0 < (g z * H z).re
  rw [show H z = h ⟨z, hu⟩ from hh ⟨z, hu⟩]
  exact hp

private def rootPoint : ℂ := (Real.sqrt (1 / 3) : ℝ)

private def rootPoly (z : ℂ) := (z - rootPoint) * (z + rootPoint)

private lemma rootPoint_sq : rootPoint ^ 2 = 1 / 3 := by
  unfold rootPoint
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma rootPoint_small : ‖rootPoint‖ < 1 := by
  simp only [rootPoint, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)

private lemma rootPoly_id (z) : 3 * z ^ 2 - 1 = 3 * rootPoly z := by
  unfold rootPoly
  linear_combination 3 * rootPoint_sq

private lemma rootPoly_finite : {z | rootPoly z = 0}.Finite := by
  apply ((Set.finite_singleton (-rootPoint)).insert rootPoint).subset
  intro z hz
  simpa [rootPoly, sub_eq_zero, ← eq_neg_iff_add_eq_zero] using hz

private lemma rootPoly_small {z : ℂ} (hz : rootPoly z = 0) : ‖z‖ < 1 := by
  rcases mul_eq_zero.mp hz with h | h
  · simpa [sub_eq_zero.mp h] using rootPoint_small
  · rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    exact rootPoint_small

private lemma cutoff_one {z : ℂ} (hz : ‖z‖ < 1) : cutoff z = 1 := by
  simp [cutoff, min_eq_left (by linarith : 1 ≤ 2 - ‖z‖)]

private lemma diskDelta_interior {z : ℂ} (hz : ‖z‖ < 2) : diskDelta z = 0 ↔ rootPoly z = 0 := by
  have hc : 0 < cutoff z := lt_max_of_lt_right (lt_min zero_lt_one (sub_pos.mpr hz))
  have hcn : (cutoff z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  constructor
  · intro he
    have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (mul_ne_zero Complex.I_ne_zero hcn))
    have h := congrArg norm he'
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      Complex.norm_ofNat] at h
    have hle : cutoff z ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hsmall : ‖z‖ < 1 := by
      nlinarith [sq_nonneg (‖z‖ - 1), mul_nonneg hc.le (sub_nonneg.mpr hle)]
    rw [cutoff_one hsmall] at he'
    have hroot := rootPoly_id z
    rw [he'] at hroot
    simpa using hroot.symm
  · intro hr
    have hi := rootPoly_id z
    simp [diskDelta, cutoff_one (rootPoly_small hr), hi, hr]

private lemma diskDelta_exterior {z : ℂ} (hz : 2 ≤ ‖z‖) : diskDelta z = 0 := by
  have hc : cutoff z = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hz))
  simp [diskDelta, hc]

private def boundary (t : ℝ) := 2 * phase t

private lemma boundary_norm (t : ℝ) : ‖boundary t‖ = 2 := by simp [boundary, phase_unit]

private lemma boundary_continuous : Continuous boundary :=
  continuous_const.mul phase_smooth.continuous

private lemma cube_ratio {u w : ℝ → ℂ} (hu : Continuous u) (hw : Continuous w)
    (hn : ∀ t, w t ≠ 0) (he : ∀ t, u t ^ 3 = w t ^ 3) :
    ∃ c : ℂ, c ^ 3 = 1 ∧ ∀ t, u t = c * w t := by
  have hq (t) : (u t / w t) ^ 3 = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ (hn t))]
  let f : ℝ → {z : ℂ // z ≠ 0} := fun t => ⟨u t / w t, fun hz => by simpa [hz] using hq t⟩
  have hc : Continuous f := (hu.div hw hn).subtype_mk _
  have hconst : f = fun _ => f 0 :=
    (isCoveringMap_npow (𝕜 := ℂ) 3 (by norm_num)).eq_of_comp_eq hc continuous_const
      (funext fun t => Subtype.ext ((hq t).trans (hq 0).symm)) 0 rfl
  exact ⟨_, hq 0, fun t => (div_eq_iff (hn t)).mp (congrArg Subtype.val (congrFun hconst t))⟩

-- Normalize the lifts u and v to coincide along the rim. The factors u - v and
-- u² + uv + v² then separate the boundary sheet from the other two sheets.
private lemma branched_disk (F : R3 ≃ₜ R3) (σ : CircleReparam) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hdet : ∀ p, (fderiv ℝ F p).det < 0) (he : ∀ t, F (trefoil.curve t) = trefoil.curve (σ.f t)) :
    ∃ g m D : ℂ → ℂ, Continuous g ∧ Continuous m ∧
      (∀ z, (g z * m z) ^ 2 = 4 * D z) ∧ (∀ z, g z = 0 → m z ≠ 0) ∧
      (∀ z, ‖z‖ < 2 → (D z = 0 ↔ rootPoly z = 0)) ∧
      (∀ z, rootPoly z = 0 → Directed (fun y => D y * rootPoly y ^ 2) z) ∧
      ∀ t, g (boundary t) = 3 * phase (σ.f t) ^ 2 := by
  obtain ⟨P, r, hP, hr, hcoords, hboundary⟩ := disk_family
  let A := cubicCoord ∘ F ∘ P
  let B := squareCoord ∘ F ∘ P
  let D := fun z => A z ^ 2 - B z ^ 3
  have hA : Continuous A := coords_smooth.1.continuous.comp (F.continuous.comp hP)
  have hB : Continuous B := coords_smooth.2.continuous.comp (F.continuous.comp hP)
  have hD : Continuous D := (hA.pow 2).sub (hB.pow 3)
  have hpre (z) : discr (P z) = (r z : ℂ) ^ 6 * diskDelta z ^ 2 := by
    rw [discr, (hcoords z).2.1, (hcoords z).2.2, ← disk_identity]
    ring
  have hn (z) : (r z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcoords z).1.ne'
  have hz (z) : D z = 0 ↔ diskDelta z = 0 := by
    change discr (F (P z)) = 0 ↔ _
    have hset : F (P z) ∈ Set.range trefoil.curve ↔ P z ∈ Set.range trefoil.curve := by
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨σ.finv t, F.injective <| (he _).trans ((congrArg _ (σ.right_inv t)).trans ht)⟩
      · rintro ⟨t, ht⟩
        exact ⟨σ.f t, (he t).symm.trans (congrArg F ht)⟩
    rw [discr_zero, hset, ← discr_zero, hpre]
    simp [hn z]
  have hdz z (h : ‖z‖ < 2) := (hz z).trans (diskDelta_interior h)
  have hdirection (z) (hz' : rootPoly z = 0) : Directed (fun y => D y * rootPoly y ^ 2) z := by
    obtain ⟨t, ht⟩ := (discr_zero _).mp (show discr (P z) = 0 by
      rw [hpre, (diskDelta_interior ((rootPoly_small hz').trans (by norm_num))).mpr hz']; ring)
    obtain ⟨b, k, hk, hk0, hb⟩ := symmetry_estimate σ hF hdet he t
    rw [show trefoilCurve t = P z from ht] at hb
    have hh := directed_of_estimate (f := D) (g := discr ∘ P) hk hk0
      (hP.continuousAt.tendsto.eventually hb)
    let v := fun w => (-9 * (r w : ℂ) ^ 6)⁻¹
    have hv : ContinuousAt v z := by dsimp [v]; fun_prop (disch := simp [hn])
    apply (hh.mul hv (by simp [v, hn])).congr
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (rootPoly_small hz')] with w hw
    change D w * discr (P w) * v w = _
    rw [hpre, diskDelta, cutoff_one hw]
    simp only [Complex.ofReal_one, mul_one, one_pow, rootPoly_id]
    dsimp [v]
    rw [mul_pow, Complex.I_sq]
    field_simp [hn w]
    ring
  obtain ⟨d, hd, hd2⟩ := square_root_disk D rootPoly hD (by unfold rootPoly; fun_prop)
    (fun z hh => (hz z).mpr (diskDelta_exterior hh)) hdz rootPoly_finite hdirection
  have hab (z) : A z + d z ≠ 0 ∨ A z - d z ≠ 0 := by
    by_contra! hh
    have ha : A z = 0 := by linear_combination (hh.1 + hh.2) / 2
    have hd' : d z = 0 := by simpa [ha] using hh.1
    have hb : B z = 0 := by simpa [D, ha, hd'] using (hd2 z).symm
    have hs := coords_sphere (F (P z))
    change 9 * ‖A z‖ ^ 2 + 16 * ‖B z‖ ^ 2 = 25 at hs
    norm_num [ha, hb] at hs
  obtain ⟨u, v, hu, hv, huv⟩ := lift_cubes _ _ B (hA.add hd) (hA.sub hd) hB
    (fun z => by change (A z + d z) * (A z - d z) = _; linear_combination -(hd2 z)) hab
  let w := phase ∘ σ.f
  have hw (t) : w t ≠ 0 := circleMap_ne_center one_ne_zero
  have coords (t) : A (boundary t) = w t ^ 3 ∧ B (boundary t) = w t ^ 2 := by
    change cubicCoord (F (P (2 * phase t))) = _ ∧ squareCoord (F (P (2 * phase t))) = _
    rw [hboundary, he]
    exact curve_coords _
  have hd0 (t) : d (boundary t) = 0 := by
    have hh := hd2 (boundary t)
    rw [(hz _).mpr (diskDelta_exterior (boundary_norm t).ge)] at hh
    simpa using hh
  obtain ⟨c, hc, hcu⟩ := cube_ratio (u := u ∘ boundary) (w := w) (hu.comp boundary_continuous)
    (phase_smooth.continuous.comp σ.smooth.continuous) hw
    (fun t => by simpa [hd0, (coords t).1] using (huv (boundary t)).1)
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  let U := fun z => u z / c
  let V := fun z => v z * c
  have hU : Continuous U := hu.div_const _
  have hV : Continuous V := hv.mul_const _
  have hUV (z) : U z ^ 3 = A z + d z ∧ V z ^ 3 = A z - d z := by
    simp [U, V, div_pow, mul_pow, hc, (huv z).1, (huv z).2.1]
  let g := fun z => U z ^ 2 + U z * V z + V z ^ 2
  let m := fun z => U z - V z
  refine ⟨g, m, D, (hU.pow 2 |>.add (hU.mul hV)).add (hV.pow 2), hU.sub hV, fun z => ?_,
    fun z hg hm => ?_, hdz, hdirection, fun t => ?_⟩
  · have hgm : g z * m z = 2 * d z := by
      dsimp only [g, m]
      linear_combination (hUV z).1 - (hUV z).2
    rw [hgm, mul_pow, hd2]
    norm_num
  · have h := sub_eq_zero.mp hm
    have hU0 : V z = 0 := by
      change U z ^ 2 + U z * V z + V z ^ 2 = 0 at hg
      rw [h, ← sq] at hg
      have hh : 3 * V z ^ 2 = 0 := by linear_combination hg
      simpa using hh
    rcases hab z with hn | hn <;> apply hn
    · rw [← (hUV z).1, h, hU0]; norm_num
    · rw [← (hUV z).2, hU0]; norm_num
  · have hu' : U (boundary t) = w t := by
      dsimp only [U]
      rw [show u (boundary t) = c * w t from hcu t]
      field_simp
    have hv' : V (boundary t) = w t := by
      apply mul_left_cancel₀ (hw t)
      calc
        _ = u (boundary t) * v (boundary t) := by
          rw [show u (boundary t) = c * w t from hcu t]
          dsimp only [V]
          ring
        _ = _ := ((huv _).2.2.trans (coords t).2).trans (sq _)
    dsimp only [g]
    rw [hu', hv']
    change w t ^ 2 + w t * w t + w t ^ 2 = 3 * w t ^ 2
    ring

private abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 2)

private def rim (t : ℝ) : Disk := ⟨boundary t, by simpa using (boundary_norm t).le⟩

private lemma rim_continuous : Continuous rim := boundary_continuous.subtype_mk _

private lemma boundary_arg {z : ℂ} (hz : ‖z‖ = 2) : boundary z.arg = z := by
  simpa [boundary, phase, circleMap_zero, hz] using circleMap_zero_norm_arg z

private lemma winding_obstruction (σ : CircleReparam) (n : ℕ) (f : Disk → ℂ)
    (hf : Continuous f) (hn : ∀ z, f z ≠ 0)
    (he : ∀ t, f (rim t) = phase (σ.f t) ^ 4 * phase t ^ n) : False := by
  let instDiskContractible : ContractibleSpace Disk :=
    (convex_closedBall (0 : ℂ) 2).contractibleSpace ⟨0, by simp⟩
  let instDiskLocallyPathConnected : LocallyPathConnectedSpace Disk :=
    (convex_closedBall (0 : ℂ) 2).locallyPathConnectedSpace
  let A := fun t : ℝ => ((4 * σ.f t + n * t : ℝ) : ℂ) * Complex.I
  have hA : Continuous A := by
    have hc := σ.smooth.continuous
    dsimp [A]
    fun_prop
  have ha (t) : Complex.exp (A t) = f (rim t) := by
    rw [he, phase, phase, circleMap_zero_pow, circleMap_zero_pow, circleMap_zero_mul]
    simp [circleMap_zero, A]
  let F : C(Disk, ℂ) := ⟨f, hf⟩
  obtain ⟨l, ⟨hl0, hl⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (a₀ := rim 0) (e₀ := A 0) (ha 0) hn
  have hsame : (fun t => l (rim t)) = A := Complex.isCoveringMap_exp.eq_of_comp_eq
    (l.continuous.comp rim_continuous) hA
    (funext fun t => Subtype.ext ((congrFun hl (rim t)).trans (ha t).symm)) 0 hl0
  have hp : rim (0 + 2 * Real.pi) = rim 0 := Subtype.ext
    (congrArg (fun z : ℂ => 2 * z) (periodic_circleMap 0 1 0))
  have hadd := congrArg Complex.im (show A (0 + 2 * Real.pi) = A 0 by
    exact (congrFun hsame _).symm.trans ((congrArg l hp).trans (congrFun hsame 0)))
  simp only [A, Complex.mul_I_im, Complex.ofReal_re, σ.periodic] at hadd
  nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) Real.pi_pos.le]

open scoped ComplexConjugate in
private lemma boundary_obstruction (σ : CircleReparam) (g m D : ℂ → ℂ)
    (hg : Continuous g) (hm : Continuous m) (he : ∀ z, (g z * m z) ^ 2 = 4 * D z)
    (hne : ∀ z, g z = 0 → m z ≠ 0) (hz : ∀ z, ‖z‖ < 2 → (D z = 0 ↔ rootPoly z = 0))
    (hdir : ∀ z, rootPoly z = 0 → Directed (fun y => D y * rootPoly y ^ 2) z)
    (hb : ∀ t, g (boundary t) = 3 * phase (σ.f t) ^ 2) : False := by
  classical
  let R : Finset ℂ := {rootPoint, -rootPoint}
  -- Multiplication by the simple factors at the zeros of g cancels their negative winding.
  let S := R.filter fun z => g z = 0
  let T := R.filter fun z => g z ≠ 0
  let poly := fun (s : Finset ℂ) (z : ℂ) => ∏ w ∈ s, (z - w)
  have hpoly (s) : Continuous (poly s) := by dsimp [poly]; fun_prop
  have hroot : rootPoint ≠ -rootPoint := by
    intro h
    have h0 : rootPoint = 0 := by linear_combination h / 2
    have hsq := rootPoint_sq
    norm_num [h0] at hsq
  have hprod (z) : poly S z * poly T z = rootPoly z := by
    unfold poly S T
    rw [Finset.prod_filter_mul_prod_filter_not]
    simp [R, hroot, rootPoly]
  have hr (z : ℂ) : z ∈ R ↔ rootPoly z = 0 := by
    simp [R, rootPoly, sub_eq_zero, ← eq_neg_iff_add_eq_zero]
  have hsmall (w) (hw : w ∈ S) : ‖w‖ < 1 :=
    rootPoly_small ((hr w).mp (Finset.mem_filter.mp hw).1)
  have hbd z (hnorm : ‖z‖ = 2) : g z ≠ 0 := by
    rw [← boundary_arg hnorm, hb]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (circleMap_ne_center one_ne_zero))
  let G := fun z => g z ^ 2 * poly S z ^ 2
  have hG : Continuous G := (hg.pow 2).mul ((hpoly S).pow 2)
  have hG0 {z : ℂ} : G z = 0 ↔ g z = 0 := by
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · simpa using h
      · obtain ⟨a, ha, hh⟩ := Finset.prod_eq_zero_iff.mp (show poly S z = 0 by simpa using h)
        exact sub_eq_zero.mp hh ▸ (Finset.mem_filter.mp ha).2
    · intro h; simp [G, h]
  have hzero (z : Disk) (hh : G z = 0) : rootPoly z = 0 := by
    have gz := hG0.mp hh
    have hzle : ‖(z : ℂ)‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.prop
    have hzlt := hzle.lt_of_ne fun heq => hbd _ heq gz
    apply (hz z hzlt).mp
    simpa [gz] using (he z).symm
  let X := fun z : Disk => G z
  have hfind : {z : Disk | X z = 0}.Finite :=
    (rootPoly_finite.preimage Subtype.val_injective.injOn).subset (fun z h => hzero z h)
  have hD (z : Disk) (hh : X z = 0) : Directed X z := by
    have gz := hG0.mp hh
    have hT : poly T z ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro a ha h
      exact (Finset.mem_filter.mp ha).2 (sub_eq_zero.mp h ▸ gz)
    let v := fun y => 4 / (m y * poly T y) ^ 2
    have hmn := hne z gz
    have hv : ContinuousAt v (z : ℂ) := continuousAt_const.div
      ((hm.continuousAt.mul (hpoly T).continuousAt).pow 2) (by positivity)
    have hpn : v z ≠ 0 := div_ne_zero (by norm_num) (by positivity)
    apply Directed.comp (f := G) (g := (Subtype.val : Disk → ℂ)) (x := z) _
      continuous_subtype_val.continuousAt
    apply ((hdir z (hzero z hh)).mul hv hpn).congr
    filter_upwards [hm.continuousAt.eventually_ne hmn,
      (hpoly T).continuousAt.eventually_ne hT] with y hmy hty
    dsimp only [v, G]
    rw [← hprod, show D y = (g y * m y) ^ 2 / 4 by linear_combination -(he y) / 4]
    field_simp [hmy, hty]
  let B := {z : Disk | ‖(z : ℂ)‖ = 2}
  have hB : IsClosed B := isClosed_eq continuous_subtype_val.norm continuous_const
  obtain ⟨h, hc, hn, _, hval⟩ := direction_selection (hG.comp continuous_subtype_val) hB
    (fun z hz' hh => hbd _ hz' (hG0.mp hh)) hfind hD
  let corr := fun z : Disk => ∏ a ∈ S, (2 - a * conj (z : ℂ) / 2)
  have hcorr : Continuous corr := by dsimp [corr]; fun_prop
  have hcn (z : Disk) : corr z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha hh
    have hh' := congrArg norm (sub_eq_zero.mp hh)
    have hz' : ‖(z : ℂ)‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.prop
    have hsmall' := hsmall a ha
    norm_num [norm_mul, norm_div] at hh'
    nlinarith [mul_le_mul_of_nonneg_left hz' (norm_nonneg a)]
  have hw (t) : poly S (boundary t) = phase t ^ S.card * corr (rim t) := by
    rw [show phase t ^ S.card = ∏ _a ∈ S, phase t by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    have hφ : phase t * conj (phase t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_unit]; norm_num
    change 2 * phase t - a = phase t * (2 - a * conj (2 * phase t) / 2)
    rw [map_mul, map_ofNat]
    linear_combination a * hφ
  have hden (z : Disk) : 9 * corr z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (hcn z))
  let f := fun z : Disk => (h z)⁻¹ / (9 * corr z ^ 2)
  apply winding_obstruction σ (S.card * 2) f ((hc.inv₀ hn).div
    (continuous_const.mul (hcorr.pow 2)) hden)
    (fun z => div_ne_zero (inv_ne_zero (hn z)) (hden z))
  intro t
  have hval' := hval (rim t) (boundary_norm t)
  change h (rim t) = (G (boundary t))⁻¹ at hval'
  simp only [f, hval', inv_inv, G, hb, hw, pow_mul]
  field_simp [hcn (rim t)]
  ring

/-- **Existence of a chiral knot.** There exists an oriented smooth knot $K$ in $\mathbb{R}^3$
that is chiral: it is not ambient-isotopic, as an oriented knot, to its mirror image $r \circ K$,
where $r(x, y, z) = (x, y, -z)$ is the reflection through the $xy$-plane.

Source: Classical; see https://en.wikipedia.org/wiki/Chirality_(mathematics) and
https://en.wikipedia.org/wiki/Trefoil_knot. Via leanprover/lean-eval@38361be, problem
`exists_chiral_knot`. -/
public theorem exists_chiral_knot : ∃ K : Knot, K.Chiral
    := by
  refine ⟨trefoil, ?_⟩
  by_contra h
  obtain ⟨F, σ, hF, hdet, he⟩ := negative_symmetry_of_not_chiral h
  obtain ⟨g, m, D, hg, hm, hgm, hn, hz, hd, hb⟩ := branched_disk F σ hF hdet he
  exact boundary_obstruction σ g m D hg hm hgm hn hz hd hb

end

end MathlibExt.Topology.ChiralWanted.KnotTheory
