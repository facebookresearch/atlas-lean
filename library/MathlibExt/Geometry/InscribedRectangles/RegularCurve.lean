/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Normalizing a regular plane curve

Start at a point of greatest imaginary part. Translate it to the origin and choose the
orientation so that the initial tangent is a negative real number. This gives a horizontal
support line and fixes a chart for the deformation of the boundary data.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles

open Manifold Real Complex Filter Topology Set
open scoped ContDiff

/-- A continuously differentiable embedding of the circle in the plane with
nonzero angular derivative. The point at `1` is zero, the whole curve lies on or below the
real axis, and the angular derivative at `1` is the negative of `speed > 0`. -/
structure Curve where
  point : Circle → ℂ
  continuous : Continuous point
  inj : Function.Injective point
  smooth : ContDiff ℝ 1 (point ∘ Circle.exp)
  regular : ∀ t, deriv (point ∘ Circle.exp) t ≠ 0
  start : point 1 = 0
  below : ∀ z, (point z).im ≤ 0
  speed : ℝ
  pos : 0 < speed
  tangent : deriv (point ∘ Circle.exp) 0 = -(speed : ℂ)

/-- `hasDerivAt_circleMap` at center zero and radius one, in the coercion from `Circle`. -/
theorem circle_derivative (t : ℝ) :
    HasDerivAt (fun s ↦ (Circle.exp s : ℂ)) ((Circle.exp t : ℂ) * I) t := by
  have h := hasDerivAt_circleMap 0 1 t
  unfold circleMap at h
  simpa only [ofReal_one, one_mul, zero_add, Circle.coe_exp] using h

private lemma parameter_ne (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) ≠ 0 := by
  intro h
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := contMDiff_coe_sphere
  have e := mfderiv_comp t (hs.mdifferentiable (by simp) (Circle.exp t))
    ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) t)
  have he := DFunLike.congr_fun e (1 : ℝ)
  change _ = mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (Circle.exp t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)) at he
  rw [h, map_zero, mfderiv_eq_fderiv] at he
  change fderiv ℝ (fun s ↦ (Circle.exp s : ℂ)) t 1 = 0 at he
  rw [fderiv_apply_one_eq_deriv, (circle_derivative t).deriv] at he
  exact mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero he

private lemma immersed {γ : Circle → ℝ × ℝ}
    (hγ : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ × ℝ) ∞ γ) (t : ℝ) :
    deriv (γ ∘ Circle.exp) t ≠ 0 := by
  intro h
  have e := mfderiv_comp t (hγ.contMDiff.mdifferentiable (by simp) (Circle.exp t))
    ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) t)
  have he := DFunLike.congr_fun e (1 : ℝ)
  change _ = mfderiv (𝓡 1) 𝓘(ℝ, ℝ × ℝ) γ (Circle.exp t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)) at he
  rw [mfderiv_eq_fderiv] at he
  apply parameter_ne t
  apply hγ.isImmersion.mfderiv_injective (by simp) (Circle.exp t)
  rw [← he, map_zero]
  change fderiv ℝ (γ ∘ Circle.exp) t 1 = 0
  rwa [fderiv_apply_one_eq_deriv]

private lemma normalize (g : Circle → ℂ) (hg : Continuous g) (hi : Function.Injective g)
    (hc : ContDiff ℝ 1 (g ∘ Circle.exp)) (hr : ∀ t, deriv (g ∘ Circle.exp) t ≠ 0) :
    ∃ (C : Curve) (v : ℂ), ∀ w, C.point w + v ∈ range g := by
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Circle))
    (Complex.continuous_im.comp hg).continuousOn
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  let u := g ∘ Circle.exp
  have hu : ∀ z, (g z).im ≤ (u t).im := fun z ↦ ha (mem_univ z)
  have hm : IsLocalMax (Complex.imCLM ∘ u) t := Eventually.of_forall fun s ↦ hu (Circle.exp s)
  have hd (s : ℝ) : HasDerivAt u (deriv u s) s := (hc.differentiable one_ne_zero s).hasDerivAt
  have hv : (deriv u t).im = 0 := hm.hasDerivAt_eq_zero
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t))
  have he : deriv u t = ((deriv u t).re : ℂ) := Complex.ext rfl hv
  have hn : (deriv u t).re ≠ 0 := by
    intro h
    exact hr t (he.trans (by rw [h, ofReal_zero]))
  have aux (σ : Circle → Circle) (s : ℝ) (hσ : Continuous σ) (hin : Function.Injective σ)
      (hσe : ∀ r, σ (Circle.exp r) = Circle.exp (t + s*r)) (hs : s ≠ 0)
      (hneg : s * (deriv u t).re < 0) :
      ∃ (C : Curve) (v : ℂ), ∀ w, C.point w + v ∈ range g := by
    let f := fun w ↦ g (σ w) - u t
    have eq : f ∘ Circle.exp = fun r ↦ u (t + s*r) - u t := by
      funext r
      simp only [Function.comp_apply, f, hσe, u]
    have deriv_eq (r : ℝ) : deriv (f ∘ Circle.exp) r = (s : ℂ) * deriv u (t + s*r) := by
      have e : HasDerivAt (fun r ↦ t + s*r) s r := by
        simpa using ((hasDerivAt_id' r).const_mul s).const_add t
      rw [eq, ← Complex.real_smul]
      exact ((hd _).scomp r e |>.sub_const (u t)).deriv
    refine ⟨⟨f, (hg.comp hσ).sub continuous_const, fun _ _ h ↦ hin (hi (sub_left_inj.mp h)),
      ?_, ?_, ?_, ?_, -(s * (deriv u t).re), neg_pos.mpr hneg, ?_⟩, u t, ?_⟩
    · rw [eq]
      exact (hc.comp (show ContDiff ℝ 1 (fun r : ℝ ↦ t + s*r) by fun_prop)).sub contDiff_const
    · intro r
      rw [deriv_eq]
      exact mul_ne_zero (ofReal_ne_zero.mpr hs) (hr _)
    · have e := hσe 0
      simp only [Circle.exp_zero, mul_zero, add_zero] at e
      exact sub_eq_zero.mpr (congrArg g e)
    · intro z
      exact sub_nonpos.mpr (hu (σ z))
    · rw [deriv_eq, mul_zero, add_zero, ofReal_neg, neg_neg, ofReal_mul, ← he]
    · intro w
      exact ⟨σ w, (sub_add_cancel (g (σ w)) (u t)).symm⟩
  rcases hn.lt_or_gt with h | h
  · exact aux (fun w ↦ Circle.exp t * w) 1 (by fun_prop) (mul_right_injective _)
      (by intro r; rw [one_mul, Circle.exp_add]) one_ne_zero (by simpa)
  · exact aux (fun w ↦ Circle.exp t * w⁻¹) (-1) (by fun_prop)
      ((mul_right_injective _).comp inv_injective)
      (by intro r; rw [neg_one_mul, Circle.exp_add, Circle.exp_neg])
      (by norm_num) (by simpa)

/-- A smooth embedding of the unit circle in the real plane contains a translate of a
normalized regular curve in its range, after identifying `ℂ` with `ℝ × ℝ`. -/
theorem normalized_curve {γ : Circle → ℝ × ℝ}
    (hγ : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ × ℝ) ∞ γ) :
    ∃ (C : Curve) (v : ℂ), ∀ w, Complex.equivRealProdCLM (C.point w + v) ∈ range γ := by
  let e := Complex.equivRealProdCLM.symm
  let g := e ∘ γ
  have h : ContDiff ℝ 1 (γ ∘ Circle.exp) :=
    (hγ.contMDiff.comp contMDiff_circleExp).contDiff.of_le (by simp)
  have hc : ContDiff ℝ 1 (g ∘ Circle.exp) := e.contDiff.comp h
  have hr (t : ℝ) : deriv (g ∘ Circle.exp) t ≠ 0 := by
    have hd := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (h.differentiable one_ne_zero t).hasDerivAt
    have he : deriv (g ∘ Circle.exp) t = e (deriv (γ ∘ Circle.exp) t) := hd.deriv
    rw [he, ne_eq, map_eq_zero_iff e e.injective]
    exact immersed hγ t
  obtain ⟨C, v, hv⟩ := normalize g (e.continuous.comp hγ.contMDiff.continuous)
    (e.injective.comp hγ.isEmbedding.injective) hc hr
  refine ⟨C, v, fun w ↦ ?_⟩
  obtain ⟨z, hz⟩ := hv w
  exact ⟨z, by rw [← hz]; exact (e.symm_apply_apply (γ z)).symm⟩

end MathlibExt.Geometry.InscribedRectangles
