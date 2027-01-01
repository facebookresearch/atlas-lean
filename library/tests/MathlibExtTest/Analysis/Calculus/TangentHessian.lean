/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.TangentHessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Tangent coordinates on a translated line -/

open Set MetaMathlibExt

namespace MetaMathlibExt.TangentHessianTests

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Param := Fin 1 → ℝ

private def line : Set Plane := {p | p 1 = 3}

private noncomputable def axis : Param →L[ℝ] Plane :=
  (ContinuousLinearMap.proj 0 : Param →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

private theorem first (m : Plane) (x : Param) : (m + axis x) 0 = m 0 + x 0 := by
  simp [axis, EuclideanSpace.single]

private theorem second (m : Plane) (x : Param) : (m + axis x) 1 = m 1 := by
  simp [axis, EuclideanSpace.single]

-- Only the part of the line within one unit of the center is in the chart.
private noncomputable def chart (m : Plane) (hm : m ∈ line) : TangentGraph line m 1 where
  frame := axis
  orthonormal := by
    simp [axis, Subsingleton.elim (α := Fin 1) _ 0]
  domain := {x | x 0 ∈ Ioo (-1) 1}
  isOpen_domain := isOpen_Ioo.preimage (continuous_apply _)
  zero_mem := by simp
  patch := {p | p 0 - m 0 ∈ Ioo (-1) 1}
  isOpen_patch := isOpen_Ioo.preimage (by fun_prop)
  height := fun _ => 0
  smooth := contDiffOn_const
  height_zero := rfl
  flat := hasFDerivAt_const _ _
  normal _ _ := Submodule.zero_mem _
  image_eq := by
    change m 1 = 3 at hm
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [mem_inter_iff, mem_ofPred_eq, line, add_zero, first, second, add_sub_cancel_left]
      exact ⟨hx, hm⟩
    · rintro ⟨hx, hp⟩
      change p 1 = 3 at hp
      refine ⟨fun _ => p 0 - m 0, hx, ?_⟩
      simp only [add_zero]
      apply PiLp.ext
      rw [Fin.forall_fin_two, first, second]
      exact ⟨add_sub_cancel _ _, hm.trans hp.symm⟩

private theorem embedded : IsEmbeddedManifold line 1 := fun m hm => ⟨chart m hm⟩

private noncomputable def center : Plane := !₂[5, 3]
private noncomputable def localGraph := chart center (by change center 1 = 3; simp [center])

example : localGraph.coordinates center = 0 := localGraph.coordinates_self

example : localGraph.coordinates (localGraph.inv (fun _ => 1 / 2)) = fun _ => 1 / 2 :=
  localGraph.coordinates_inv (by norm_num [localGraph, chart])

private noncomputable def quadratic (p : Plane) : ℝ := (p 0 - 5) ^ 2

private theorem pullback (x : Param) : quadratic (localGraph.inv x) = x 0 ^ 2 := by
  simp only [quadratic, TangentGraph.inv, localGraph, chart, add_zero, first]
  simp [center]

private theorem smooth : ContDiffAt ℝ 2 (quadratic ∘ localGraph.inv) 0 := by
  simp only [Function.comp_def, pullback]
  fun_prop

example : tangentHessian localGraph quadratic embedded smooth 0 0 = 2 := by
  rw [tangentHessian_apply]
  simp only [pullback, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have inner (s : ℝ) : deriv (fun t => (s + t) ^ 2) 0 = 2 * s := by
    simpa using! (((hasDerivAt_id (0 : ℝ)).const_add s).pow 2).deriv
  simp_rw [inner]
  simp

-- A discontinuous change off the line leaves the matrix unchanged.
private noncomputable def altered (p : Plane) : ℝ := by
  classical
  exact if p ∈ line then quadratic p else 42

private theorem same : EqOn altered quadratic line := fun _ hp => ite_eq_left hp

private theorem alteredSmooth : ContDiffAt ℝ 2 (altered ∘ localGraph.inv) 0 := by
  apply smooth.congr_of_eventuallyEq
  filter_upwards [localGraph.isOpen_domain.mem_nhds localGraph.zero_mem] with x hx
  exact same (localGraph.inv_mem hx).2

example : tangentHessian localGraph altered embedded alteredSmooth =
    tangentHessian localGraph quadratic embedded smooth :=
  tangentHessian_congr localGraph embedded alteredSmooth smooth same

end MetaMathlibExt.TangentHessianTests
