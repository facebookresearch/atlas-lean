/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.Sheaf.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A torus with connected shadows

A thin tube around a closed space curve with pairwise nonparallel tangents gives a smooth
immersion of the torus in three-space. Each shadow projects onto the whole base circle or
the complement of one point, with an open semicircle over each point of its projection.
A supporting linear functional rules out a convex embedding. This proves
`MathlibExt.Geometry.WenteShadowProblemAMR69Problem0011Wanted.connectedShadowsImplyConvex_refuted`.

The problem statement is adapted from UnsolvedMath v1.8.0 (record `AMR-069-0011`, CC BY 4.0),
which cites M. Ghomi, Open Problems in Geometry of Curves and Surfaces (2019), Problem 2.2.


## Attribution
Source: M. Ghomi, Open Problems in Geometry of Curves and Surfaces (2019), Problem 2.2 (Wente's
shadow problem). UnsolvedMath record UM-07000011 (`AMR-069-0011`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Geometry.WenteShadowProblemAMR69Problem0011Wanted

open scoped ContDiff Manifold

/-- `f` is a convex embedding: it is injective and maps `M` onto the boundary of a convex body
(a compact convex set with nonempty interior). -/
def IsConvexEmbedding {M : Type*} (f : M → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective f ∧ ∃ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K ∧ IsCompact K ∧
    (interior K).Nonempty ∧ Set.range f = frontier K

/-- Wente's shadow problem (Ghomi, Open Problems in Geometry of Curves and Surfaces, Problem 2.2),
in `3`-space: let `M` be a closed (compact, connected, Hausdorff) smooth surface, `f : M → ℝ³` a
smooth immersion and `n : M → S²` a continuous unit normal field (Gauss map; its existence is the
orientation of `M`). If every shadow `S_u = {p | ⟨n p, u⟩ > 0}`, `u ∈ S²`, is connected, then `f`
is a convex embedding. -/
def connectedShadowsImplyConvex : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (f n : M → EuclideanSpace ℝ (Fin 3)), ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f →
    (∀ p, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f p)) →
    Continuous n → (∀ p, ‖n p‖ = 1) →
    (∀ p v, inner ℝ (n p) (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f p v) = 0) →
    (∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → IsConnected {p | 0 < inner ℝ (n p) u}) →
    IsConvexEmbedding f

noncomputable section

open Function Set
open scoped RealInnerProductSpace Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev P := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
private abbrev H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
private abbrev Torus := Circle × Circle
private abbrev productModel : ModelWithCorners ℝ P H := (𝓡 1).prod (𝓡 1)
private abbrev spaceModel : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)

private def flatten : P ≃L[ℝ] E2 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

private abbrev flattenChart : OpenPartialHomeomorph H E2 :=
  flatten.toHomeomorph.toOpenPartialHomeomorph

private instance instTorusCharts : ChartedSpace E2 Torus where
  atlas := (fun e : OpenPartialHomeomorph Torus H ↦ e.trans flattenChart) '' atlas H Torus
  chartAt p := (chartAt H p).trans flattenChart
  mem_chart_source p := by simp [flattenChart]
  chart_mem_atlas p := mem_image_of_mem _ (chart_mem_atlas H p)

private instance instTorusManifold : IsManifold (𝓡 2) ∞ Torus := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have h := ((contDiffGroupoid ∞ (productModel.transContinuousLinearEquiv flatten)).compatible
    (M := Torus) he he').1
  simpa [contDiffPregroupoid, flattenChart, Function.comp_assoc, preimage_inter, preimage_comp,
    ModelWithCorners.transContinuousLinearEquiv_range] using h

private lemma torus_extChart (x : Torus) :
    extChartAt (𝓡 2) x = extChartAt (productModel.transContinuousLinearEquiv flatten) x := by
  apply PartialEquiv.ext
  · intro y
    rfl
  · intro y
    rfl
  · rw [extChartAt_source, extChartAt_source]
    change ((chartAt H x).trans flattenChart).source = (chartAt H x).source
    simp [flattenChart]

private lemma smooth_from_product {f : Torus → E3}
    (hf : ContMDiff productModel spaceModel ∞ f) : ContMDiff (𝓡 2) spaceModel ∞ f := by
  have hf' := (flatten.contMDiff_transContinuousLinearEquiv_left).2 hf
  rw [contMDiff_iff] at hf' ⊢
  simpa only [torus_extChart] using hf'

private def angles (p : ℝ × ℝ) : Torus := (Circle.exp p.1, Circle.exp p.2)

private lemma smooth_angles : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ angles := by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) productModel ∞ angles :=
    (contMDiff_circleExp.comp (contDiff_fst.contMDiff)).prodMk
      (contMDiff_circleExp.comp (contDiff_snd.contMDiff))
  have h' := (flatten.contMDiff_transContinuousLinearEquiv_right).2 h
  rw [contMDiff_iff] at h' ⊢
  simpa only [torus_extChart] using h'

private def vec (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

private lemma inner_vec (a b c x y z : ℝ) :
    ⟪vec a b c, vec x y z⟫ = a * x + b * y + c * z := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private lemma circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using z.normSq_coe

private def slope (z : ℂ) : ℝ := 1 + 4 * (z ^ 3).re

private def scale (z : ℂ) : ℝ := Real.sqrt (1 + slope z ^ 2)

private lemma scale_pos (z : ℂ) : 0 < scale z := by
  unfold scale
  positivity

private lemma scale_sq (z : ℂ) : scale z ^ 2 = 1 + slope z ^ 2 :=
  Real.sq_sqrt (by positivity)

private def radial (z : ℂ) : E3 := vec z.re z.im 0

private def tangent (z : ℂ) : E3 := vec (-z.im) z.re (slope z)

private def binormal (z : ℂ) : E3 :=
  vec (slope z * z.im / scale z) (-slope z * z.re / scale z) (1 / scale z)

private def normal (p : ℂ × ℂ) : E3 :=
  p.2.re • radial p.1 + p.2.im • binormal p.1

private def core (z : ℂ) : E3 :=
  (2 + (z ^ 3).re / 8) • radial z +
    (-3 * (z ^ 3).im / 8) • vec (-z.im) z.re 0 +
    vec 0 0 (7 * (z ^ 3).im / 3 - (z ^ 6).im / 3)

private def ambientTube (ε : ℝ) (p : ℂ × ℂ) : E3 := core p.1 + ε • normal p

private def torusCoe (p : Torus) : ℂ × ℂ := ((p.1 : ℂ), (p.2 : ℂ))

private def tube (ε : ℝ) : Torus → E3 := ambientTube ε ∘ torusCoe

private lemma smooth_vec {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a b c : D → ℝ} {n : ℕ∞ω} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b)
    (hc : ContDiff ℝ n c) : ContDiff ℝ n (fun p ↦ vec (a p) (b p) (c p)) := by
  apply contDiff_piLp'
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

@[local fun_prop] private lemma smooth_re {n : ℕ∞ω} :
    ContDiff ℝ n Complex.re := Complex.reCLM.contDiff

@[local fun_prop] private lemma smooth_im {n : ℕ∞ω} :
    ContDiff ℝ n Complex.im := Complex.imCLM.contDiff

private lemma smooth_radial : ContDiff ℝ ∞ radial :=
  smooth_vec (by fun_prop) (by fun_prop) contDiff_const

private lemma smooth_slope : ContDiff ℝ ∞ slope := by
  unfold slope
  fun_prop

private lemma smooth_scale : ContDiff ℝ ∞ scale := by
  exact ((contDiff_const.add (smooth_slope.pow 2)).sqrt fun z ↦ by positivity)

private lemma smooth_binormal : ContDiff ℝ ∞ binormal := by
  unfold binormal
  apply smooth_vec
  · exact (smooth_slope.mul (by fun_prop)).div smooth_scale fun z ↦ (scale_pos z).ne'
  · exact ((smooth_slope.neg).mul (by fun_prop)).div smooth_scale fun z ↦ (scale_pos z).ne'
  · exact contDiff_const.div smooth_scale fun z ↦ (scale_pos z).ne'

private lemma smooth_normal : ContDiff ℝ ∞ normal := by
  unfold normal
  exact ((by fun_prop : ContDiff ℝ ∞ fun p : ℂ × ℂ ↦ p.2.re).smul
    (smooth_radial.comp contDiff_fst)).add
      ((by fun_prop : ContDiff ℝ ∞ fun p : ℂ × ℂ ↦ p.2.im).smul
        (smooth_binormal.comp contDiff_fst))

private lemma smooth_core : ContDiff ℝ ∞ core := by
  unfold core
  exact (((by fun_prop : ContDiff ℝ ∞ fun z : ℂ ↦ 2 + (z ^ 3).re / 8).smul
    smooth_radial).add ((by fun_prop : ContDiff ℝ ∞ fun z : ℂ ↦ -3 * (z ^ 3).im / 8).smul
      (smooth_vec (by fun_prop) (by fun_prop) contDiff_const))).add
        (smooth_vec contDiff_const contDiff_const (by fun_prop))

private lemma smooth_circle_coe :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := by
  let instFinrankComplex : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  exact contMDiff_coe_sphere (n := 1) (E := ℂ)

private lemma smooth_torus_coe : ContMDiff productModel 𝓘(ℝ, ℂ × ℂ) ∞ torusCoe :=
  (smooth_circle_coe.comp contMDiff_fst).prodMk_space (smooth_circle_coe.comp contMDiff_snd)

private lemma smooth_ambient_tube (ε : ℝ) : ContDiff ℝ ∞ (ambientTube ε) := by
  have hε : ContDiff ℝ ∞ (fun _ : ℂ × ℂ ↦ ε) := contDiff_const
  unfold ambientTube
  exact (smooth_core.comp contDiff_fst).add (hε.smul smooth_normal)

private lemma smooth_tube (ε : ℝ) : ContMDiff (𝓡 2) spaceModel ∞ (tube ε) :=
  smooth_from_product (f := ambientTube ε ∘ torusCoe)
    ((smooth_ambient_tube ε).contMDiff.comp smooth_torus_coe)

private lemma inner_vec_left (a b c : ℝ) (u : E3) :
    ⟪vec a b c, u⟫ = a * u 0 + b * u 1 + c * u 2 := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private lemma radial_self (z : Circle) : ⟪radial z, radial z⟫ = 1 := by
  rw [radial, inner_vec]
  nlinarith [circle_sq z]

private lemma binormal_self (z : Circle) : ⟪binormal z, binormal z⟫ = 1 := by
  rw [binormal, inner_vec]
  field_simp [(scale_pos z).ne']
  linear_combination slope (z : ℂ) ^ 2 * circle_sq z - scale_sq (z : ℂ)

private lemma radial_binormal (z : ℂ) : ⟪radial z, binormal z⟫ = 0 := by
  rw [radial, binormal, inner_vec]
  ring

private lemma radial_tangent (z : ℂ) : ⟪radial z, tangent z⟫ = 0 := by
  rw [radial, tangent, inner_vec]
  ring

private lemma binormal_tangent (z : Circle) : ⟪binormal z, tangent z⟫ = 0 := by
  rw [binormal, tangent, inner_vec]
  field_simp [(scale_pos z).ne']
  linear_combination -slope (z : ℂ) * circle_sq z

private lemma tangent_self (z : Circle) :
    ⟪tangent z, tangent z⟫ = 1 + slope z ^ 2 := by
  rw [tangent, inner_vec]
  nlinarith [circle_sq z]

private lemma normal_inner (z w : Circle) (u : E3) :
    ⟪normal (z, w), u⟫ = (w : ℂ).re * ⟪radial z, u⟫ +
      (w : ℂ).im * ⟪binormal z, u⟫ := by
  simp [normal, inner_add_left, real_inner_smul_left]

private lemma normal_tangent (z w : Circle) : ⟪normal (z, w), tangent z⟫ = 0 := by
  simp [normal_inner, radial_tangent, binormal_tangent]

private lemma normal_normal (z v w : Circle) :
    ⟪normal (z, v), normal (z, w)⟫ = (v : ℂ).re * (w : ℂ).re +
      (v : ℂ).im * (w : ℂ).im := by
  rw [normal_inner]
  have h₁ : ⟪radial z, normal (z, w)⟫ = (w : ℂ).re := by
    rw [real_inner_comm (normal (z, w)) (radial z), normal_inner,
      real_inner_comm (radial z) (binormal z), radial_self z, radial_binormal]
    ring
  have h₂ : ⟪binormal z, normal (z, w)⟫ = (w : ℂ).im := by
    rw [real_inner_comm (normal (z, w)) (binormal z), normal_inner,
      radial_binormal, binormal_self z]
    ring
  rw [h₁, h₂]

private lemma normal_norm (z w : Circle) : ‖normal (z, w)‖ = 1 := by
  have h := normal_normal z w w
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [circle_sq w, norm_nonneg (normal (z, w))]

private lemma parallel_of_orthogonal (z : Circle) (u : E3)
    (hr : ⟪radial z, u⟫ = 0) (hb : ⟪binormal z, u⟫ = 0) :
    ∃ a : ℝ, u = a • tangent z := by
  rw [radial, inner_vec_left] at hr
  rw [binormal, inner_vec_left] at hb
  field_simp [(scale_pos z).ne'] at hb
  refine ⟨-(z : ℂ).im * u 0 + (z : ℂ).re * u 1, ?_⟩
  ext i
  fin_cases i
  · change u 0 = (-(z : ℂ).im * u 0 + (z : ℂ).re * u 1) * -(z : ℂ).im
    linear_combination (z : ℂ).re * hr - u 0 * circle_sq z
  · change u 1 = (-(z : ℂ).im * u 0 + (z : ℂ).re * u 1) * (z : ℂ).re
    linear_combination (z : ℂ).im * hr - u 1 * circle_sq z
  · change u 2 = (-(z : ℂ).im * u 0 + (z : ℂ).re * u 1) * slope z
    linear_combination hb

private lemma tangent_skew {z w : Circle} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a • tangent z = b • tangent w) : z = w := by
  have h₀ : a * -(z : ℂ).im = b * -(w : ℂ).im := congrArg (fun v : E3 ↦ v 0) h
  have h₁ : a * (z : ℂ).re = b * (w : ℂ).re := congrArg (fun v : E3 ↦ v 1) h
  have h₂ : a * slope z = b * slope w := congrArg (fun v : E3 ↦ v 2) h
  have hsq : a ^ 2 = b ^ 2 := by
    have hi := congrArg (· ^ (2 : ℕ)) h₀
    have hr := congrArg (· ^ (2 : ℕ)) h₁
    linear_combination hi + hr - a ^ 2 * circle_sq z + b ^ 2 * circle_sq w
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hab | hab
  · subst b
    apply Circle.ext
    apply Complex.ext
    · exact mul_left_cancel₀ ha h₁
    · exact neg_injective (mul_left_cancel₀ ha h₀)
  · subst a
    have hz : z = -w := by
      apply Circle.ext
      apply Complex.ext
      · simpa using (mul_left_cancel₀ hb (by linarith only [h₁])).symm
      · have hi : b * (z : ℂ).im = b * -(w : ℂ).im := by simpa [neg_mul, mul_neg] using h₀
        simpa using mul_left_cancel₀ hb hi
    have hk : slope z + slope w = 2 := by
      rw [hz, slope, slope, Circle.coe_neg]
      rw [show (-(w : ℂ)) ^ 3 = -((w : ℂ) ^ 3) by ring, Complex.neg_re]
      ring
    have hzero : slope z + slope w = 0 := by
      have hm : b * (-slope z) = b * slope w := by simpa [neg_mul, mul_neg] using h₂
      linarith [mul_left_cancel₀ hb hm]
    linarith

private def fibre (a b : ℝ) : Set Circle := {w | 0 < a * (w : ℂ).re + b * (w : ℂ).im}

private lemma fibre_connected {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    IsConnected (fibre a b) := by
  let s : Set ℂ := {w | 0 < a * w.re + b * w.im}
  let g (w : ℂ) : ℂ := ‖w‖⁻¹ • w
  have hs : IsConnected s := by
    refine ⟨⟨⟨a, b⟩, ?_⟩, ?_⟩
    · change 0 < a * a + b * b
      rcases h with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg a, sq_nonneg b]
    · apply Convex.isPreconnected
      intro x hx y hy r t hr ht hrt
      change 0 < a * (r • x + t • y).re + b * (r • x + t • y).im
      change 0 < a * x.re + b * x.im at hx
      change 0 < a * y.re + b * y.im at hy
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases lt_or_eq_of_le hr with hr' | hr'
      · nlinarith only [mul_pos hr' hx, mul_nonneg ht hy.le]
      · have ht' : 0 < t := by linarith
        nlinarith only [mul_nonneg hr hx.le, mul_pos ht' hy]
  have hn {w : ℂ} (hw : w ∈ s) : w ≠ 0 := by
    rintro rfl
    simp [s] at hw
  have hg : ContinuousOn g s :=
    (continuous_norm.continuousOn.inv₀ fun w hw ↦ norm_ne_zero_iff.mpr (hn hw)).smul
      continuousOn_id
  let G (w : s) : Circle := ⟨g w, mem_sphere_zero_iff_norm.mpr (by
    simp [g, norm_ne_zero_iff.mpr (hn w.2)])⟩
  have hG : Continuous G :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hg) _
  let instConnectedHalfPlane : ConnectedSpace s := isConnected_iff_connectedSpace.mp hs
  convert isConnected_range hG using 1
  ext w
  constructor
  · intro hw
    refine ⟨⟨(w : ℂ), hw⟩, ?_⟩
    apply Circle.ext
    simp [G, g]
  · rintro ⟨v, rfl⟩
    have hv : 0 < a * (v : ℂ).re + b * (v : ℂ).im := v.2
    change 0 < a * (g v).re + b * (g v).im
    convert mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hn v.2))) hv using 1
    simp only [g, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

private lemma projection_connected {S : Set Torus} (hS : IsOpen S)
    (hbase : IsConnected (Prod.fst '' S))
    (hfibre : ∀ z : Circle, IsPreconnected {w : Circle | (z, w) ∈ S}) : IsConnected S := by
  refine ⟨hbase.nonempty.of_image, ?_⟩
  intro U V hU hV hcover hSU hSV
  obtain ⟨z, _hz, hzU, hzV⟩ := hbase.isPreconnected (Prod.fst '' (S ∩ U)) (Prod.fst '' (S ∩ V))
    (isOpenMap_fst _ (hS.inter hU)) (isOpenMap_fst _ (hS.inter hV)) (by
      rintro _ ⟨p, hp, rfl⟩
      rcases hcover hp with hpU | hpV
      · exact Or.inl ⟨p, ⟨hp, hpU⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp, hpV⟩, rfl⟩)
    (by obtain ⟨p, hp⟩ := hSU; exact ⟨p.1, ⟨p, hp.1, rfl⟩, ⟨p, hp, rfl⟩⟩)
    (by obtain ⟨p, hp⟩ := hSV; exact ⟨p.1, ⟨p, hp.1, rfl⟩, ⟨p, hp, rfl⟩⟩)
  rcases hzU with ⟨⟨z₁, w⟩, hw, h₁⟩
  rcases hzV with ⟨⟨z₂, w'⟩, hw', h₂⟩
  change z₁ = z at h₁
  change z₂ = z at h₂
  subst z₁
  subst z₂
  let i : Circle → Torus := fun v ↦ (z, v)
  have hi : Continuous i := continuous_const.prodMk continuous_id
  obtain ⟨v, hv, hvU, hvV⟩ := hfibre z (i ⁻¹' U) (i ⁻¹' V) (hU.preimage hi)
    (hV.preimage hi) (fun v hv ↦ hcover hv) ⟨w, hw⟩ ⟨w', hw'⟩
  exact ⟨(z, v), hv, hvU, hvV⟩

private lemma shadows_connected (u : E3) (hu : ‖u‖ = 1) :
    IsConnected {p : Torus | 0 < ⟪normal (p.1, p.2), u⟫} := by
  let S : Set Torus := {p | 0 < ⟪normal (p.1, p.2), u⟫}
  let A := fun z : Circle ↦ ⟪radial z, u⟫
  let B := fun z : Circle ↦ ⟪binormal z, u⟫
  have hf (z : Circle) : {w : Circle | (z, w) ∈ S} = fibre (A z) (B z) := by
    ext w
    simp [S, fibre, A, B, normal_inner, mul_comm]
  have hbase : (Prod.fst '' S)ᶜ.Subsingleton := by
    have hz (z : Circle) (h : z ∉ Prod.fst '' S) : ∃ a : ℝ, u = a • tangent z := by
      apply parallel_of_orthogonal z u
      · by_contra hn
        obtain ⟨w, hw⟩ := (fibre_connected (Or.inl hn : A z ≠ 0 ∨ B z ≠ 0)).nonempty
        exact h ⟨(z, w), (congrArg (w ∈ ·) (hf z)).mpr hw, rfl⟩
      · by_contra hn
        obtain ⟨w, hw⟩ := (fibre_connected (Or.inr hn : A z ≠ 0 ∨ B z ≠ 0)).nonempty
        exact h ⟨(z, w), (congrArg (w ∈ ·) (hf z)).mpr hw, rfl⟩
    intro z hz' w hw'
    obtain ⟨a, ha⟩ := hz z hz'
    obtain ⟨b, hb⟩ := hz w hw'
    have hn : u ≠ 0 := by rintro rfl; simp at hu
    exact tangent_skew (fun h ↦ hn (by simp [ha, h])) (fun h ↦ hn (by simp [hb, h]))
      (ha.symm.trans hb)
  apply projection_connected
  · exact isOpen_lt continuous_const
      ((smooth_normal.continuous.comp (continuous_subtype_val.prodMap
        continuous_subtype_val)).inner continuous_const)
  · by_cases h : (Prod.fst '' S)ᶜ.Nonempty
    · obtain ⟨z, hz⟩ := h
      have he := hbase.eq_singleton_of_mem hz
      rw [← compl_compl (Prod.fst '' S), he]
      exact (Circle.isPathConnected_compl_singleton z).isConnected
    · have he : (Prod.fst '' S)ᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      rw [← compl_compl (Prod.fst '' S), he, compl_empty]
      exact isConnected_univ
  · intro z
    rw [hf]
    by_cases h : A z ≠ 0 ∨ B z ≠ 0
    · exact (fibre_connected h).isPreconnected
    · push Not at h
      simpa [fibre, h.1, h.2] using (isPreconnected_empty : IsPreconnected (∅ : Set Circle))

private def expC (t : ℝ) : ℂ := Circle.exp t

private lemma expC_re (t : ℝ) : (expC t).re = Real.cos t := by
  simp [expC, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private lemma expC_im (t : ℝ) : (expC t).im = Real.sin t := by
  simp [expC, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private lemma expC_pow (n : ℕ) (t : ℝ) : expC t ^ n = expC (n * t) := by
  simp [expC]

private lemma smooth_expC : ContDiff ℝ ∞ expC :=
  (smooth_circle_coe.comp contMDiff_circleExp).contDiff

private lemma hasDerivAt_vec {a b c : ℝ → ℝ} {a' b' c' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun x ↦ vec (a x) (b x) (c x)) (vec a' b' c') t := by
  have h : HasDerivAt (fun x ↦ ![a x, b x, c x]) ![a', b', c'] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

private lemma core_derivative (t : ℝ) :
    HasDerivAt (fun x ↦ core (expC x))
      ((2 - Real.cos (3 * t)) • tangent (expC t)) t := by
  have hc (x : ℝ) : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hs (x : ℝ) : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have hc₃ := (hc (3 * t)).comp t (hasDerivAt_const_mul 3)
  have hs₃ := (hs (3 * t)).comp t (hasDerivAt_const_mul 3)
  have hs₆ := (hs (6 * t)).comp t (hasDerivAt_const_mul 6)
  have hR := hasDerivAt_vec (hc t) (hs t) (hasDerivAt_const t (0 : ℝ))
  have hT := hasDerivAt_vec (hs t).neg (hc t) (hasDerivAt_const t (0 : ℝ))
  have hZ := hasDerivAt_vec (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ))
    (((hs₃.const_mul 7).div_const 3).sub (hs₆.div_const 3))
  have h := (((hc₃.div_const 8).const_add 2).smul hR).add
    (((hs₃.const_mul (-3)).div_const 8).smul hT) |>.add hZ
  convert h using 1
  · ext x i
    simp [core, radial, expC_pow, expC_re, expC_im]
  · ext i
    have hc₆ : Real.cos (6 * t) = 2 * Real.cos (3 * t) ^ 2 - 1 := by
      rw [show 6 * t = 2 * (3 * t) by ring, Real.cos_two_mul]
    fin_cases i <;>
      simp [tangent, slope, vec, expC_pow, expC_re, expC_im, hc₆] <;> ring

private def angleNormal (p : ℝ × ℝ) : E3 := normal (expC p.1, expC p.2)

private lemma smooth_angleNormal : ContDiff ℝ ∞ angleNormal :=
  smooth_normal.comp ((smooth_expC.comp contDiff_fst).prodMk (smooth_expC.comp contDiff_snd))

private def baseDerivative (p : ℝ × ℝ) : E3 := fderiv ℝ angleNormal p (1, 0)

private def fibreDerivative (p : ℝ × ℝ) : E3 :=
  -Real.sin p.2 • radial (expC p.1) + Real.cos p.2 • binormal (expC p.1)

private lemma hasDerivAt_baseNormal (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ angleNormal (t, p.2)) (baseDerivative p) p.1 := by
  exact (smooth_angleNormal.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
    p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma hasDerivAt_fibreNormal (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ angleNormal (p.1, t)) (fibreDerivative p) p.2 := by
  simp only [angleNormal, normal, expC_re, expC_im, fibreDerivative]
  exact ((Real.hasDerivAt_cos p.2).smul_const (radial (expC p.1))).add
    ((Real.hasDerivAt_sin p.2).smul_const (binormal (expC p.1)))

private lemma normal_baseDerivative (p : ℝ × ℝ) :
    ⟪angleNormal p, baseDerivative p⟫ = 0 := by
  have h := HasDerivAt.inner ℝ (hasDerivAt_baseNormal p) (hasDerivAt_baseNormal p)
  have h' : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ))
      (⟪angleNormal p, baseDerivative p⟫ + ⟪baseDerivative p, angleNormal p⟫) p.1 := by
    convert h using 1
    funext t
    change 1 = ⟪normal (Circle.exp t, Circle.exp p.2), normal (Circle.exp t, Circle.exp p.2)⟫
    rw [real_inner_self_eq_norm_sq, normal_norm, one_pow]
  have he := h'.unique (hasDerivAt_const p.1 (1 : ℝ))
  rw [real_inner_comm (angleNormal p) (baseDerivative p)] at he
  linarith

private def quarterTurn : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma fibreDerivative_eq (p : ℝ × ℝ) :
    fibreDerivative p = normal (Circle.exp p.1, quarterTurn * Circle.exp p.2) := by
  change fibreDerivative p = normal (expC p.1, (quarterTurn : ℂ) * expC p.2)
  simp [fibreDerivative, normal, show (quarterTurn : ℂ) = Complex.I from rfl,
    Complex.mul_re, Complex.mul_im, expC_re, expC_im]

private lemma normal_fibreDerivative (p : ℝ × ℝ) :
    ⟪angleNormal p, fibreDerivative p⟫ = 0 := by
  rw [fibreDerivative_eq]
  change ⟪normal (Circle.exp p.1, Circle.exp p.2),
    normal (Circle.exp p.1, quarterTurn * Circle.exp p.2)⟫ = 0
  have h := normal_normal (Circle.exp p.1) (Circle.exp p.2) (quarterTurn * Circle.exp p.2)
  change ⟪normal (expC p.1, expC p.2), normal (expC p.1, (quarterTurn : ℂ) * expC p.2)⟫ =
    (expC p.2).re * ((quarterTurn : ℂ) * expC p.2).re +
      (expC p.2).im * ((quarterTurn : ℂ) * expC p.2).im at h
  refine h.trans ?_
  simp [show (quarterTurn : ℂ) = Complex.I from rfl, Complex.mul_re, Complex.mul_im]
  ring

private lemma tube_partials (ε : ℝ) (p : ℝ × ℝ) :
    let L : E2 →L[ℝ] E3 := mfderiv (𝓡 2) spaceModel (tube ε) (angles p)
    let J : (ℝ × ℝ) →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) angles p
    (L.comp J) (1, 0) = (2 - Real.cos (3 * p.1)) • tangent (expC p.1) +
      ε • baseDerivative p ∧ (L.comp J) (0, 1) = ε • fibreDerivative p := by
  have hmd (x : ℝ × ℝ) :=
    (smooth_tube ε).mdifferentiable (by simp) (angles x)
  have hma (x : ℝ × ℝ) := smooth_angles.mdifferentiable (by simp) x
  dsimp only
  let L : E2 →L[ℝ] E3 := mfderiv (𝓡 2) spaceModel (tube ε) (angles p)
  let J : (ℝ × ℝ) →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) angles p
  have hcomp : fderiv ℝ (tube ε ∘ angles) p = L.comp J := by
    have h := mfderiv_comp p (hmd p) (hma p)
    rw [mfderiv_eq_fderiv] at h
    exact h
  change (L.comp J) (1, 0) = _ ∧ (L.comp J) (0, 1) = _
  rw [← hcomp]
  have hf : Differentiable ℝ (tube ε ∘ angles) :=
    ((smooth_tube ε).comp smooth_angles).contDiff.differentiable (by simp)
  have hD := (hf p).hasFDerivAt
  constructor
  · apply HasDerivAt.unique
      (hD.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)))
    exact (core_derivative p.1).add ((hasDerivAt_baseNormal p).const_smul ε)
  · apply HasDerivAt.unique
      (hD.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)))
    change HasDerivAt (fun t : ℝ ↦ core (expC p.1) + ε • angleNormal (p.1, t))
      (ε • fibreDerivative p) p.2
    have h := (hasDerivAt_const p.2 (core (expC p.1))).add
      ((hasDerivAt_fibreNormal p).const_smul ε)
    rw [zero_add] at h
    exact h

private def angleBox : Set (ℝ × ℝ) :=
  Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi

private lemma exists_radius : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ p ∈ angleBox, 0 < ⟪tangent (expC p.1),
      (2 - Real.cos (3 * p.1)) • tangent (expC p.1) + ε • baseDerivative p⟫ := by
  let g (p : ℝ × ℝ) := ⟪tangent (expC p.1), baseDerivative p⟫
  have ht : Continuous tangent := (smooth_vec (smooth_im.neg) smooth_re smooth_slope).continuous
  have hd : Continuous baseDerivative :=
    (smooth_angleNormal.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg : Continuous g := (ht.comp (smooth_expC.continuous.comp continuous_fst)).inner hd
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact angleBox)
    |>.exists_bound_of_continuousOn hg.continuousOn
  let ε := (2 * (|B| + 1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by
    dsimp [ε]
    rw [inv_lt_one₀ (by positivity)]
    linarith [abs_nonneg B]
  refine ⟨ε, hε, hε1, fun p hp ↦ ?_⟩
  have hgB : -|B| ≤ g p := (neg_le_neg ((hB p hp).trans (le_abs_self B))).trans
    (neg_abs_le (g p))
  have hεB : ε * |B| < 1 := by
    dsimp [ε]
    rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    linarith [abs_nonneg B]
  have hpos : 1 ≤ 2 - Real.cos (3 * p.1) := by linarith [Real.cos_le_one (3 * p.1)]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change 0 < (2 - Real.cos (3 * p.1)) * ⟪tangent (Circle.exp p.1),
    tangent (Circle.exp p.1)⟫ + ε * g p
  rw [tangent_self]
  nlinarith only [mul_le_mul_of_nonneg_left hgB hε.le, hεB, hpos,
    mul_nonneg (sub_nonneg.mpr hpos) (sq_nonneg (slope (Circle.exp p.1))),
    sq_nonneg (slope (Circle.exp p.1))]

private lemma tube_differential (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ p ∈ angleBox, 0 < ⟪tangent (expC p.1),
      (2 - Real.cos (3 * p.1)) • tangent (expC p.1) + ε • baseDerivative p⟫)
    (p : ℝ × ℝ) (hp : p ∈ angleBox) :
    Function.Injective (mfderiv (𝓡 2) spaceModel (tube ε) (angles p)) ∧
      ∀ v, ⟪angleNormal p, mfderiv (𝓡 2) spaceModel (tube ε) (angles p) v⟫ = 0 := by
  let L : E2 →L[ℝ] E3 := mfderiv (𝓡 2) spaceModel (tube ε) (angles p)
  let J : (ℝ × ℝ) →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) angles p
  let D := L.comp J
  obtain ⟨hx, hy⟩ := tube_partials ε p
  change D (1, 0) = _ at hx
  change D (0, 1) = _ at hy
  have hsplit (v : ℝ × ℝ) : D v = v.1 • D (1, 0) + v.2 • D (0, 1) := by
    conv_lhs => rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) by
      ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have ht : ⟪tangent (expC p.1), D (0, 1)⟫ = 0 := by
    rw [hy, real_inner_smul_right, fibreDerivative_eq, real_inner_comm]
    exact mul_eq_zero.mpr (Or.inr (normal_tangent (Circle.exp p.1) (quarterTurn * Circle.exp p.2)))
  have hD : Function.Injective D := by
    apply (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change D v = 0 at hv
    have h := congrArg (fun z ↦ ⟪tangent (expC p.1), z⟫) hv
    rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_smul_right, ht,
      mul_zero, add_zero, inner_zero_right, hx] at h
    have h₁ := (mul_eq_zero.mp h).resolve_right (hsmall p hp).ne'
    rw [hsplit, h₁, zero_smul, zero_add, hy, smul_smul] at hv
    have hne : fibreDerivative p ≠ 0 := by
      rw [fibreDerivative_eq]
      intro hzero
      have hnorm := normal_norm (Circle.exp p.1) (quarterTurn * Circle.exp p.2)
      change ‖normal (expC p.1, (quarterTurn : ℂ) * expC p.2)‖ = 1 at hnorm
      change normal (expC p.1, (quarterTurn : ℂ) * expC p.2) = 0 at hzero
      simp [hzero] at hnorm
    have h₂ := (mul_eq_zero.mp ((smul_eq_zero.mp hv).resolve_right hne)).resolve_right hε.ne'
    exact Prod.ext h₁ h₂
  have hJ : Function.Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := J.toLinearMap) (by simp [Module.finrank_prod])).mp
      (Function.Injective.of_comp hD)
  refine ⟨?_, ?_⟩
  · intro v w he
    obtain ⟨v', rfl⟩ := hJ v
    obtain ⟨w', rfl⟩ := hJ w
    exact congrArg J (hD he)
  · intro v
    obtain ⟨v', rfl⟩ := hJ v
    change ⟪angleNormal p, D v'⟫ = 0
    rw [hsplit, hx, hy]
    have hz : ⟪angleNormal p, tangent (expC p.1)⟫ = 0 :=
      normal_tangent (Circle.exp p.1) (Circle.exp p.2)
    simp [inner_add_right, real_inner_smul_right, normal_baseDerivative, normal_fibreDerivative, hz]

private lemma normal_one (z : Circle) : normal (z, (1 : Circle)) = radial z := by
  simp [normal]

private lemma normal_neg (z w : Circle) : normal (z, -w) = -normal (z, w) := by
  simp [normal, neg_smul, add_comm]

private lemma normal_quarterTurn (z : Circle) : normal (z, quarterTurn) = binormal z := by
  simp [normal, quarterTurn]

private lemma core_one : core (1 : Circle) = vec (17 / 8) 0 0 := by
  ext i
  fin_cases i <;> norm_num [core, radial, vec]

private lemma core_neg_one : core (-1 : Circle) = vec (-(15 / 8)) 0 0 := by
  ext i
  fin_cases i <;> norm_num [core, radial, vec]

private lemma radial_one : radial (1 : Circle) = vec 1 0 0 := by
  simp [radial]

private lemma scaled_binormal_one :
    scale (1 : Circle) • binormal (1 : Circle) = vec 0 (-5) 1 := by
  ext i
  fin_cases i <;> norm_num [binormal, vec, slope, mul_div_cancel₀, (scale_pos (1 : ℂ)).ne']

private lemma scaled_binormal_neg_one :
    scale (-1 : Circle) • binormal (-1 : Circle) = vec 0 (-3) 1 := by
  ext i
  fin_cases i <;> norm_num [binormal, vec, slope, mul_div_cancel₀, (scale_pos (-1 : ℂ)).ne']

private lemma tube_not_convex (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ¬ IsConvexEmbedding (tube ε) := by
  rintro ⟨_, K, hK, hcompact, hint, hfront⟩
  let x := tube ε (1, -1)
  have hx : x ∈ frontier K := hfront ▸ mem_range_self ((1, -1) : Torus)
  have hmem (p : Torus) : tube ε p ∈ K := by
    have hm : tube ε p ∈ frontier K := hfront ▸ mem_range_self p
    exact hcompact.isClosed.closure_eq ▸ frontier_subset_closure hm
  have hcore (z : Circle) : core z ∈ K := by
    have hm := hK (hmem (z, 1)) (hmem (z, -1)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have he : (1 / 2 : ℝ) • tube ε (z, 1) + (1 / 2 : ℝ) • tube ε (z, -1) = core z := by
      change (1 / 2 : ℝ) • (core z + ε • normal (z, (1 : Circle))) +
        (1 / 2 : ℝ) • (core z + ε • normal (z, -(1 : Circle))) = core z
      rw [normal_neg z 1]
      module
    rwa [he] at hm
  have hxni : x ∉ interior K := hx.2
  obtain ⟨ℓ, hℓ, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hK hxni hint
  have hx' : x = (1 - ε / 4) • core (1 : Circle) + (ε / 4) • core (-1 : Circle) := by
    change core (1 : Circle) + ε • normal ((1 : Circle), -(1 : Circle)) = _
    rw [normal_neg, normal_one, radial_one, core_one, core_neg_one]
    ext i
    fin_cases i
    · simp [vec]
      ring
    · simp [vec]
    · simp [vec]
  have hc₁ := hmax _ (hcore 1)
  have hc₂ := hmax _ (hcore (-1))
  have he : ℓ x = (1 - ε / 4) * ℓ (core (1 : Circle)) + (ε / 4) * ℓ (core (-1 : Circle)) := by
    conv_lhs => rw [hx']
    simp
  have hc : ℓ (core (1 : Circle)) = ℓ x ∧ ℓ (core (-1 : Circle)) = ℓ x := by
    have h₁ : 0 < 1 - ε / 4 := by linarith
    have h₂ : 0 < ε / 4 := by positivity
    constructor
    · by_contra! hh
      nlinarith only [he, mul_pos h₁ (sub_pos.mpr (lt_of_le_of_ne hc₁ hh)),
        mul_nonneg h₂.le (sub_nonneg.mpr hc₂)]
    · by_contra! hh
      nlinarith only [he, mul_pos h₂ (sub_pos.mpr (lt_of_le_of_ne hc₂ hh)),
        mul_nonneg h₁.le (sub_nonneg.mpr hc₁)]
  have hnormal (z w : Circle) (hz : ℓ (core z) = ℓ x) : ℓ (normal (z, w)) = 0 := by
    have h₁ := hmax _ (hmem (z, w))
    have h₂ := hmax _ (hmem (z, -w))
    change ℓ (core z + ε • normal (z, w)) ≤ ℓ x at h₁
    change ℓ (core z + ε • normal (z, -w)) ≤ ℓ x at h₂
    rw [normal_neg z w] at h₂
    simp only [smul_neg, map_add, map_neg, map_smul, smul_eq_mul, hz] at h₁ h₂
    have he : ε * ℓ (normal (z, w)) = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left hε.ne'
  have h₀ : ℓ (vec 1 0 0) = 0 := by
    rw [← radial_one, ← normal_one (1 : Circle)]
    exact hnormal 1 1 hc.1
  have h₁ : ℓ (vec 0 (-5) 1) = 0 := by
    rw [← scaled_binormal_one, map_smul, ← normal_quarterTurn (1 : Circle),
      hnormal 1 quarterTurn hc.1, smul_zero]
  have h₂ : ℓ (vec 0 (-3) 1) = 0 := by
    rw [← scaled_binormal_neg_one, map_smul, ← normal_quarterTurn (-1 : Circle),
      hnormal (-1) quarterTurn hc.2, smul_zero]
  apply hℓ
  ext v
  have hv : v = v 0 • vec 1 0 0 + (-(v 1 + 3 * v 2) / 2) • vec 0 (-5) 1 +
      ((v 1 + 5 * v 2) / 2) • vec 0 (-3) 1 := by
    ext i
    fin_cases i
    · simp [vec]
    · simp [vec]
      ring
    · simp [vec]
      ring
  conv_lhs => rw [hv]
  simp [h₀, h₁, h₂]

/--
Resolved false: Ghomi constructed a smooth embedded torus in `ℝ³` all of whose shadows are
connected; a torus is not the boundary of a convex body, so connected shadows do not imply convexity
(they do for spheres and when shadows are simply connected). Source: M. Ghomi, Open Problems in
Geometry of Curves and Surfaces (2019), Problem 2.2 (Wente's shadow problem); resolution: M. Ghomi,
Shadows and convexity of surfaces, Ann. of Math. (2) 155 (2002), 281-293, arXiv:math/0409366;
recorded in Ghomi's list after Problem 2.2, Theorem 2 of the introduction: there is a smooth
embedding f : S¹ × S¹ → ℝ³ such that S_u is connected for all u ∈ S²; Theorems 1 and 3: f is a
convex embedding iff every S_u is simply connected, or if M is a sphere with connected shadows;
Ghomi's list: "the answer to Problem 2.2 is yes provided that each shadow is simply connected, or
that M is topologically a sphere; otherwise, the answer is no", https://arxiv.org/abs/math/0409366.
-/
public theorem connectedShadowsImplyConvex_refuted : ¬ connectedShadowsImplyConvex := by
  intro h
  obtain ⟨ε, hε, hε1, hsmall⟩ := exists_radius
  let n : Torus → E3 := fun p ↦ normal (p.1, p.2)
  have hn : Continuous n :=
    smooth_normal.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  have hd (q : Torus) :
      Function.Injective (mfderiv (𝓡 2) spaceModel (tube ε) q) ∧
        ∀ v, ⟪n q, mfderiv (𝓡 2) spaceModel (tube ε) q v⟫ = 0 := by
    let p : ℝ × ℝ := (Complex.arg q.1, Complex.arg q.2)
    have hp : p ∈ angleBox :=
      ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
        ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
    have hq : angles p = q := Prod.ext (Circle.exp_arg q.1) (Circle.exp_arg q.2)
    rw [← hq]
    exact tube_differential ε hε hsmall p hp
  exact tube_not_convex ε hε hε1 (h Torus (tube ε) n (smooth_tube ε)
    (fun p ↦ (hd p).1) hn (fun p ↦ normal_norm p.1 p.2) (fun p ↦ (hd p).2) shadows_connected)

end

end MathlibExt.Geometry.WenteShadowProblemAMR69Problem0011Wanted
