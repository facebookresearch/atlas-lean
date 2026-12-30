/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.SmoothProjection
import Mathlib.Tactic.Module

/-!
# Derivatives of a split filtration

Differentiate the identities that the projection fixes a holomorphic level section
and kills a conjugate section. Griffiths transversality puts the surviving terms
one step away in the grading.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

section Calculus

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {z : ℂ}

/-- Evaluation of a varying complex-linear map on a varying vector obeys the product
rule for real differentiable inputs by `HasFDerivAt.clm_apply`. -/
theorem wirtinger_apply (a : ℂ) {A : ℂ → F →L[ℂ] G} {s : ℂ → F}
    (dA : DifferentiableAt ℝ A z) (ds : DifferentiableAt ℝ s z) :
    wirtinger a (fun t => A t (s t)) z =
      wirtinger a A z (s z) + A z (wirtinger a s z) := by
  have h := (((ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ).hasFDerivAt.comp z
    dA.hasFDerivAt).clm_apply ds.hasFDerivAt).fderiv
  have he (v : ℂ) : fderiv ℝ (fun t => A t (s t)) z v =
      A z (fderiv ℝ s z v) + fderiv ℝ A z v (s z) := by
    change fderiv ℝ (fun t => A t (s t)) z = _ at h
    rw [h]
    rfl
  simp only [wirtinger, he, map_smul, map_add, smul_add, smul_apply, add_apply]
  abel

/-- At a complex differentiability point the two Wirtinger derivatives are the complex
derivative and zero, by restriction of scalars. -/
theorem wirtinger_of_complex {s : ℂ → F} (ds : DifferentiableAt ℂ s z) :
    dz s z = deriv s z ∧ db s z = 0 := by
  have d (v : ℂ) : fderiv ℝ s z v = v • deriv s z := by
    rw [(ds.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  simp [wirtinger, d, smul_smul, ← two_smul ℂ]

/-- The Wirtinger derivatives of a real C³ map are real C² at the same point. -/
theorem wirtinger_smooth (a : ℂ) {s : ℂ → F} (ds : ContDiffAt ℝ 3 s z) :
    ContDiffAt ℝ 2 (wirtinger a s) z := by
  have d := ds.fderiv_right (m := 2) le_rfl
  exact ((d.clm_apply (contDiffAt_const (c := 1))).add
    ((d.clm_apply (contDiffAt_const (c := Complex.I))).const_smul a)).const_smul (2 : ℂ)⁻¹

/-- A fixed complex scalar factors out of either derivative of a real differentiable map. -/
theorem wirtinger_smul (a b : ℂ) {s : ℂ → F} (d : DifferentiableAt ℝ s z) :
    wirtinger a (fun t => b • s t) z = b • wirtinger a s z := by
  simp only [wirtinger, fderiv_fun_const_smul d, smul_apply]
  module

/-- The Wirtinger derivative of a real differentiable family of operators commutes with
evaluation at a fixed vector. -/
theorem wirtinger_eval (a : ℂ) {A : ℂ → F →L[ℂ] G} (d : DifferentiableAt ℝ A z) (x : F) :
    wirtinger a (fun t => A t x) z = wirtinger a A z x := by
  rw [wirtinger_apply a d (differentiableAt_const x)]
  simp [wirtinger]

end Calculus

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} {p q : ℤ} {x y : EuclideanSpace ℂ (Fin r)}

/-- On a filtration level in the upper half-plane the antiholomorphic projection
derivative vanishes. The holomorphic derivative takes values in the piece one step below. -/
theorem project_on_level (hz : 0 < z.im) (hx : x ∈ level H p z) :
    db (project H p) z x = 0 ∧ dz (project H p) z x ∈ piece H (p - 1) z := by
  obtain ⟨s, h, d, m, hd⟩ := level_section H hz hx
  have he : Filter.EventuallyEq (nhds z) (fun t => project H p t (s t)) s := by
    filter_upwards [m, Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds hz)] with t ht hpos using project_fix H hpos ht
  have de (a : ℂ) := wirtinger_congr a he
  have dP := (project_smooth H hz p).differentiableAt (by decide)
  have ds := d.differentiableAt.restrictScalars ℝ
  obtain ⟨d₁, d₂⟩ := wirtinger_of_complex d.differentiableAt
  have l := de Complex.I
  have r := de (-Complex.I)
  rw [wirtinger_apply _ dP ds, h, d₂, map_zero, add_zero] at l
  rw [wirtinger_apply _ dP ds, h, d₁] at r
  rw [eq_sub_of_add_eq r, piece, sub_add_cancel]
  exact ⟨l, (level H (p - 1) z).sub_mem hd
    (level_anti H hz (by omega : p - 1 ≤ p) (project_mem H hz _ _)), residual_mem H hz _ _⟩

/-- On the opposite space in the upper half-plane the holomorphic projection derivative
vanishes. The antiholomorphic derivative takes values in the piece of index `p`. -/
theorem project_on_opposite (hz : 0 < z.im) (hx : x ∈ opposite H p z) :
    dz (project H p) z x = 0 ∧ db (project H p) z x ∈ piece H p z := by
  obtain ⟨s, h, ds, m, d₁, hd⟩ := opposite_section H hz hx
  have he : Filter.EventuallyEq (nhds z) (fun t => project H p t (s t)) (fun _ => 0) := by
    filter_upwards [m, Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds hz)] with t ht hpos using project_kill H hpos ht
  have dP := (project_smooth H hz p).differentiableAt (by decide)
  have de (a : ℂ) : wirtinger a (project H p) z x + project H p z (wirtinger a s z) = 0 := by
    have ht := wirtinger_congr a he
    rw [wirtinger_apply _ dP (ds.differentiableAt (by decide)), h] at ht
    exact ht.trans (by simp [wirtinger])
  have l := de (-Complex.I)
  rw [d₁, map_zero, add_zero] at l
  refine ⟨l, ?_⟩
  rw [eq_neg_of_add_eq_zero_left (de Complex.I)]
  apply (piece H p z).neg_mem
  refine ⟨project_mem H hz _ _, ?_⟩
  have hres := opposite_mono H hz (show p ≤ p + 1 by omega) (residual_mem H hz p (db s z))
  simpa using (opposite H (p + 1) z).sub_mem hd hres

/-- On a piece of index `p`, the two derivatives of its own component projection
take values in the pieces of indices `p-1` and `p+1` on the upper half-plane. -/
theorem component_derivatives (hz : 0 < z.im) (hx : x ∈ piece H p z) :
    dz (component H p) z x ∈ piece H (p - 1) z ∧
      db (component H p) z x ∈ piece H (p + 1) z := by
  have d (i : ℤ) := (project_smooth H hz i).differentiableAt (by decide)
  have eq (a : ℂ) : wirtinger a (component H p) z x =
      wirtinger a (project H p) z x - wirtinger a (project H (p + 1)) z x := by
    unfold component
    rw [wirtinger_sub _ (d _) (d _)]
    rfl
  obtain ⟨h₁, h₂⟩ := project_on_level H hz hx.1
  obtain ⟨h₃, h₄⟩ := project_on_opposite H hz hx.2
  rw [eq, eq Complex.I, h₃, sub_zero, h₁, zero_sub]
  exact ⟨h₂, Submodule.neg_mem _ h₄⟩

/-- At positive height suppose the indicated derivative of the component projection
on a vector of grade `p` has grade `q`. For any fixed diagonal coefficients the same
derivative of the diagonal operator on that vector differs by the factor `c p - c q`. -/
theorem differentiated_action (hz : 0 < z.im) (hx : x ∈ piece H p z)
    (a : ℂ) (h : wirtinger a (component H p) z x ∈ piece H q z) (c : ℤ → ℂ) :
    wirtinger a (diagonal H c) z x = (c p - c q) • wirtinger a (component H p) z x := by
  let s := fun t => component H p t x
  have ds := (component_smooth H hz p).differentiableAt (by decide)
  let ev := ContinuousLinearMap.apply ℂ E x
  have d : DifferentiableAt ℝ s z :=
    (ev.restrictScalars ℝ).differentiableAt.comp z ds
  have hv : wirtinger a s z = wirtinger a (component H p) z x := wirtinger_eval a ds x
  have hs : s z = x := by
    change project H p z x - project H (p + 1) z x = x
    rw [project_fix H hz hx.1, project_kill H hz hx.2, sub_zero]
  have he : Filter.EventuallyEq (nhds z) (fun t => diagonal H c t (s t))
      (fun t => c p • s t) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds hz)] with t ht using diagonal_action H ht (component_mem H ht _ _) _
  have eq := wirtinger_congr a he
  have hmul : wirtinger a (fun t => c p • s t) z = c p • wirtinger a s z :=
    wirtinger_smul a (c p) d
  rw [wirtinger_apply _ ((diagonal_smooth H hz c).differentiableAt (by decide)) d,
    hmul, hs, hv, diagonal_action H hz h] at eq
  rw [eq_sub_of_add_eq eq, sub_smul]

/-- The grading operator, acting by the integer index on each piece. -/
def grading : ℂ → E →L[ℂ] E := diagonal H (fun p => (p : ℂ))

/-- On each piece in the upper half-plane, the holomorphic grading derivative agrees
with that of its component projection. The antiholomorphic derivatives have opposite signs. -/
theorem grading_derivatives (hz : 0 < z.im) (hx : x ∈ piece H p z) :
    dz (grading H) z x = dz (component H p) z x ∧
      db (grading H) z x = -db (component H p) z x := by
  obtain ⟨hl, hr⟩ := component_derivatives H hz hx
  constructor
  · simpa [grading] using differentiated_action H hz hx _ hl (fun i => (i : ℂ))
  · simpa [grading] using differentiated_action H hz hx _ hr (fun i => (i : ℂ))

/-- In the upper half-plane, the grading derivatives lower and raise the index by one. -/
theorem grading_shift (hz : 0 < z.im) (hx : x ∈ piece H p z) :
    dz (grading H) z x ∈ piece H (p - 1) z ∧ db (grading H) z x ∈ piece H (p + 1) z := by
  obtain ⟨hl, hr⟩ := component_derivatives H hz hx
  obtain ⟨hl', hr'⟩ := grading_derivatives H hz hx
  rw [hl', hr']
  exact ⟨hl, Submodule.neg_mem _ hr⟩

/-- Complex-linear endomorphisms agreeing on all Hodge pieces at a point of the upper
half-plane agree everywhere. -/
theorem ext_pieces (hz : 0 < z.im) {A B : E →L[ℂ] E}
    (h : ∀ p : ℤ, ∀ x ∈ piece H p z, A x = B x) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← sum_components H hz x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ => h p _ (component_mem H hz p x)

/-- The grading of a polarized period variation is horizontal in flat coordinates
throughout the upper half-plane. -/
theorem grading_horizontal (hz : 0 < z.im) :
    HorizontalAt (grading H) (dz (grading H)) (db (grading H)) z := by
  have d : ContDiffAt ℝ 3 (grading H) z := diagonal_smooth H hz _
  have act {p : ℤ} {x : E} (hx : x ∈ piece H p z) : grading H z x = (p : ℂ) • x :=
    diagonal_action H hz hx _
  refine ⟨d.of_le (by decide), wirtinger_smooth _ d, wirtinger_smooth _ d, rfl, rfl, ?_, ?_⟩
  · apply ext_pieces H hz
    intro p x hx
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      act hx, map_smul, act (grading_shift H hz hx).1, ← sub_smul]
    simp
  · apply ext_pieces H hz
    intro p x hx
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      act hx, map_smul, act (grading_shift H hz hx).2, ← sub_smul]
    simp

/-- The sign endomorphism, acting by `(-1)^p` on grade `p`. -/
def parity : ℂ → E →L[ℂ] E := diagonal H (fun p => (-1 : ℂ) ^ p)

/-- The holomorphic and antiholomorphic derivatives of the sign endomorphism on the
upper half-plane, expressed using the corresponding grading derivatives. -/
theorem parity_derivatives (hz : 0 < z.im) :
    dz (parity H) z = (2 : ℂ) • (dz (grading H) z * parity H z) ∧
    db (parity H) z = (-2 : ℂ) • (db (grading H) z * parity H z) := by
  have act {p : ℤ} {x : E} (hx : x ∈ piece H p z) :
      parity H z x = (-1 : ℂ) ^ p • x := diagonal_action H hz hx _
  constructor
  · apply ext_pieces H hz
    intro p x hx
    have he := differentiated_action H hz hx _ (component_derivatives H hz hx).1
      (fun i => (-1 : ℂ) ^ i)
    rw [smul_apply, mul_apply_eq_comp, act hx, map_smul, (grading_derivatives H hz hx).1]
    unfold parity
    rw [he, zpow_sub₀ (by simp : (-1 : ℂ) ≠ 0), zpow_one, div_neg, div_one]
    module
  · apply ext_pieces H hz
    intro p x hx
    have he := differentiated_action H hz hx _ (component_derivatives H hz hx).2
      (fun i => (-1 : ℂ) ^ i)
    rw [smul_apply, mul_apply_eq_comp, act hx, map_smul, (grading_derivatives H hz hx).2]
    unfold parity
    rw [he, zpow_add₀ (by simp : (-1 : ℂ) ≠ 0), zpow_one]
    module

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
