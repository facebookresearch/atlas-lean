/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.SpaceAndTime.ClassicalSpacetime
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Geometry.Manifold.Riemannian.LeviCivita
import MathlibExt.Geometry.Manifold.Riemannian.LeviCivitaVectorSpace

/-!
# A model of classical spacetime

Use Euclidean four-space as an affine chart. Raising a covector is Riesz duality followed by
orthogonal projection off the time axis. The Euclidean Levi-Civita connection differentiates
components, including on the clock and the cometric.
-/

open Bundle FiberBundle ContinuousLinearMap InnerProductSpace
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace ClassicalSpacetimeTest

private abbrev F := EuclideanSpace ℝ (Fin 4)
private abbrev D := F →L[ℝ] ℝ
local notation "I" => 𝓘(ℝ, F)
local notation "T" => TangentSpace I

private def e : F := EuclideanSpace.single 0 1
private def t : D := toDual ℝ F e
private def h : D →L[ℝ] F :=
  let dualInv : D →L[ℝ] F := (toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  dualInv - (ContinuousLinearMap.apply ℝ ℝ e).smulRight e

private lemma unit_time : t e = 1 := by simp [t, e, toDual_apply_apply]

private lemma time_ne : t ≠ 0 := fun ht ↦ by
  have := unit_time
  rw [ht, zero_apply] at this
  exact zero_ne_one this

private lemma h_apply (α : D) : h α = (toDual ℝ F).symm α - α e • e := rfl

private lemma h_symm (α β : D) : α (h β) = β (h α) := by
  rw [h_apply, h_apply, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← toDual_symm_apply (x := (toDual ℝ F).symm β),
    ← toDual_symm_apply (x := (toDual ℝ F).symm α), real_inner_comm, mul_comm]

private lemma h_time : h t = 0 := by
  rw [h_apply, unit_time, one_smul, t, LinearIsometryEquiv.symm_apply_apply, sub_self]

private lemma time_h (α : D) : t (h α) = 0 := by rw [h_symm, h_time, map_zero]

private lemma h_nonneg (α : D) : 0 ≤ α (h α) := by
  have hsq : ⟪h α, h α⟫ = α (h α) := by
    conv_lhs => lhs; rw [h_apply]
    rw [inner_sub_left, toDual_symm_apply, real_inner_smul_left,
      ← toDual_apply_apply, show (toDual ℝ F) e (h α) = 0 from time_h α, mul_zero, sub_zero]
  rw [← hsq, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private lemma h_rank : Module.finrank ℝ (LinearMap.range h.toLinearMap) = 3 := by
  have hr : LinearMap.range h.toLinearMap = LinearMap.ker t.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨α, rfl⟩
      exact time_h α
    · intro v hv
      refine ⟨toDual ℝ F v, ?_⟩
      change h (toDual ℝ F v) = v
      have hz : toDual ℝ F v e = 0 := by rw [toDual_apply_apply, real_inner_comm]; exact hv
      rw [h_apply, LinearIsometryEquiv.symm_apply_apply, hz, zero_smul, sub_zero]
  have ht : t.toLinearMap ≠ 0 := fun h0 ↦
    time_ne (ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun h0 v)
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero ht
  rw [hr]
  have : Module.finrank ℝ F = 4 := by simp [F]
  omega

private lemma covector_coordinates (x y : F) (α : T y →L[ℝ] ℝ) :
    (trivializationAt D (fun z : F ↦ T z →L[ℝ] ℝ) x ⟨y, α⟩).2 = (α : D) := by
  simp only [hom_trivializationAt_apply, inCoordinates, TangentBundle.symmL_model_space]
  ext v
  simp
  rfl

private def coefficients (α : Π y : F, T y →L[ℝ] ℝ) : F → D := α

private lemma covector_diff (α : Π y : F, T y →L[ℝ] ℝ) (x : F)
    (hα : MDifferentiableAt I ((I).prod 𝓘(ℝ, D))
      (fun y ↦ (⟨y, α y⟩ : TotalSpace D (fun z : F ↦ T z →L[ℝ] ℝ))) x) :
    DifferentiableAt ℝ (coefficients α) x := by
  rw [(trivializationAt D (fun z : F ↦ T z →L[ℝ] ℝ) x).mdifferentiableAt_section_iff I α
    (by simp [hom_trivializationAt_baseSet])] at hα
  apply mdifferentiableAt_iff_differentiableAt.mp
  convert! hα using 1
  exact funext fun y ↦ (covector_coordinates x y (α y)).symm

private lemma vector_diff (V : F → F) (x : F) (hV : DifferentiableAt ℝ V x) :
    MDifferentiableAt I ((I).prod I) (fun y : F ↦ (⟨y, V y⟩ : TangentBundle I F)) x := by
  erw [(trivializationAt F (T : F → Type) x).mdifferentiableAt_section_iff I
    (fun y ↦ (V y : T y)) (by simp)]
  simp only [trivializationAt_model_space_apply]
  exact mdifferentiableAt_iff_differentiableAt.mpr hV

private def clock (x : F) : T x →L[ℝ] ℝ := t
private def sharp (x : F) : (T x →L[ℝ] ℝ) →L[ℝ] T x := h
private def rest (x : F) : T x := e

private def model : AristotelianSpacetime F F where
  dim := by simp [F]
  clock := clock
  clock_smooth := by
    intro x
    rw [contMDiffAt_section_iff]
    convert! contMDiffAt_const (c := t) using 1
    exact funext fun y ↦ covector_coordinates x y (clock y)
  clock_ne_zero _ := time_ne
  sharp := sharp
  sharp_smooth := by
    intro x
    rw [contMDiffAt_section_iff]
    convert! contMDiffAt_const (c := h) using 1
    funext y
    refine ContinuousLinearMap.ext fun α ↦ ?_
    simp only [hom_trivializationAt_apply, inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space]
    have he := (trivializationAt D (fun z : F ↦ T z →L[ℝ] ℝ) x).symmL_continuousLinearMapAt
      (R := ℝ) (b := y) (by simp [hom_trivializationAt_baseSet]) α
    erw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
      (by simp [hom_trivializationAt_baseSet]), covector_coordinates] at he
    exact congrArg h he
  sharp_symm _ := h_symm
  sharp_nonneg _ := h_nonneg
  rank_sharp _ := h_rank
  sharp_clock _ := h_time
  connection := CovariantDerivative.leviCivitaConnection I F
  connection_smooth := by
    open MathlibExt.Geometry.LeviCivitaWanted.Geometry.LeviCivita in
    exact contMDiffCovariantDerivative_leviCivitaConnection
  torsion_eq_zero := CovariantDerivative.torsion_leviCivitaConnection_eq_zero I
  clock_parallel Y x hY v := by
    have hd : DifferentiableAt ℝ (fun y ↦ (Y y : F)) x := by
      apply mdifferentiableAt_iff_differentiableAt.mp
      exact (contMDiff_snd_tangentBundle_modelSpace F I).contMDiffAt.mdifferentiableAt
        (n := ∞) (by simp) |>.comp x hY
    rw [CovariantDerivative.leviCivitaConnection_vectorSpace_apply hY, mvfderiv_eq_fderiv]
    exact DFunLike.congr_fun (t.hasFDerivAt.comp x hd.hasFDerivAt).fderiv (v : F)
  sharp_parallel α β x hα hβ v := by
    have da := (covector_diff α x hα).hasFDerivAt
    have db := (covector_diff β x hβ).hasFDerivAt
    have dha := h.hasFDerivAt.comp x da
    have dhb := h.hasFDerivAt.comp x db
    erw [CovariantDerivative.leviCivitaConnection_vectorSpace_apply
        (vector_diff _ x dhb.differentiableAt),
      CovariantDerivative.leviCivitaConnection_vectorSpace_apply
        (vector_diff _ x dha.differentiableAt), mvfderiv_eq_fderiv,
      (da.clm_apply dhb).fderiv, dha.fderiv, dhb.fderiv]
    exact congrArg (coefficients α x (h (fderiv ℝ (coefficients β) x v)) + ·)
      (h_symm (fderiv ℝ (coefficients α) x v) (β x))
  vsub_smooth o := (show ContDiff ℝ ∞ (fun y : F ↦ y - o) by fun_prop).contMDiff
  vadd_smooth o := (show ContDiff ℝ ∞ (fun v : F ↦ v + o) by fun_prop).contMDiff
  canonical o Y x hY v := by
    have d (y : F) (w : T y) : mvfderiv I (fun z : F ↦ z -ᵥ o) y w = (w : F) := by
      rw [mvfderiv_eq_fderiv]
      exact DFunLike.congr_fun ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const o).fderiv (w : F)
    dsimp only
    simp only [d]
    erw [CovariantDerivative.leviCivitaConnection_vectorSpace_apply hY, mvfderiv_eq_fderiv]
    rfl
  rest := rest
  rest_smooth := by
    intro x
    rw [contMDiffAt_section_iff]
    simp only [trivializationAt_model_space_apply, rest]
    exact contMDiffAt_const
  clock_rest _ := unit_time
  rest_parallel := by
    ext x v
    erw [CovariantDerivative.leviCivitaConnection_vectorSpace_apply
      (vector_diff (fun _ ↦ e) x (differentiableAt_const e)), fderiv_const]
    rfl

example (x : F) : model.IsFutureDirected x (model.rest x) := by
  unfold ClassicalSpacetime.IsFutureDirected
  rw [model.clock_rest]
  exact zero_lt_one

example (x : F) : model.IsSpacelike x 0 ∧ ¬model.IsTimelike x 0 := by
  simp [ClassicalSpacetime.IsSpacelike, ClassicalSpacetime.IsTimelike]

example (x : F) : model.IsTimelike x (-model.rest x) ∧ ¬model.IsFutureDirected x (-model.rest x) := by
  simp [ClassicalSpacetime.IsTimelike, ClassicalSpacetime.IsFutureDirected, model.clock_rest]

example (x : F) : model.temporalMetric x (model.rest x) (model.rest x) = 1 := by
  simp [ClassicalSpacetime.temporalMetric, model.clock_rest]

-- Changing a lift by a clock covector does not change the spatial pairing.
example (x : F) (v : LinearMap.ker (model.clock x).toLinearMap) (α : T x →L[ℝ] ℝ)
    (hv : model.sharp x α = v.val) : model.spatialPairing x v v = (α + model.clock x) v.val := by
  have hv' : model.sharp x (α + model.clock x) = v.val := by
    rw [map_add, model.sharp_clock, add_zero, hv]
  rw [model.spatialPairing_eq x v v _ _ hv' hv, hv]

end ClassicalSpacetimeTest
