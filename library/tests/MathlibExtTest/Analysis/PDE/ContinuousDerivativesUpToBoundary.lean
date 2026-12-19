/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.ContinuousDerivativesUpToBoundary
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.UniformSpace.HeineCantor

open Set Metric Filter MetaMathlibExt
open scoped Topology

private abbrev E := Fin 2 → ℝ
private def U : Set E := ball 0 1
private theorem openU : IsOpen U := isOpen_ball
private noncomputable def coord : E →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private theorem coordinate_upToBoundary : ContDiffUpToBoundary 1 coord U := by
  have hd : ContDiff ℝ 1 coord := coord.contDiff
  refine ⟨openU, isBounded_ball, hd.continuous.continuousOn, hd.contDiffOn, ?_⟩
  intro j hj axes
  let h (x : E) := iteratedFDeriv ℝ j coord x (fun i ↦ Pi.single (axes i) 1)
  have hCd : Continuous (fun x : E ↦ iteratedFDeriv ℝ j coord x) :=
    hd.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hC : Continuous h := by dsimp only [h]; fun_prop
  have hu : UniformContinuousOn h U :=
    (isBounded_ball (x := (0 : E)) (r := 1)).isCompact_closure
      |>.uniformContinuousOn_of_continuous hC.continuousOn |>.mono subset_closure
  refine hu.congr (fun x hx ↦ ?_)
  dsimp only [h]
  simp only [(iteratedFDerivWithin_of_isOpen (f := coord) j openU) hx]

private noncomputable def patched (x : E) : ℝ := by
  classical
  exact if x ∈ closure U then coord x else 17

-- Altering the representative outside the closure cannot change the class.
example : ContDiffUpToBoundary 1 patched U :=
  coordinate_upToBoundary.congr (fun x hx ↦ by simp [patched, hx])

-- Order zero requires only continuity on the closure, including for an absolute value.
example : ContDiffUpToBoundary 0 (fun x : E ↦ |coord x|) U := by
  have hc : Continuous (fun x : E ↦ |coord x|) := coord.continuous.abs
  have hb : Bornology.IsBounded U := isBounded_ball
  refine ⟨isOpen_ball, hb, hc.continuousOn, contDiffOn_zero.2 hc.continuousOn, ?_⟩
  intro j hj axes
  have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
  subst j
  simpa only [iteratedFDerivWithin_zero_apply] using
    (hb.isCompact_closure.uniformContinuousOn_of_continuous hc.continuousOn).mono subset_closure

-- The first coordinate derivative is one at an actual boundary point, not the default zero.
example :
    let p := fun x : E ↦ iteratedFDerivWithin ℝ 1 coord U x (fun _ ↦ Pi.single 0 1)
    ContinuousOn (extendFrom U p) (closure U) ∧ extendFrom U p (Pi.single 0 1) = 1 := by
  intro p
  refine ⟨(coordinate_upToBoundary.continuousOn_extendFrom_partial (j := 1) le_rfl
    (fun _ ↦ 0)).1, ?_⟩
  have hboundary : (Pi.single 0 1 : E) ∈ closure U := by
    rw [U, closure_ball (0 : E) one_ne_zero, mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    by_cases hi : i = 0 <;> simp [hi]
  apply extendFrom_eq hboundary
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change (1 : ℝ) = iteratedFDerivWithin ℝ 1 coord U x (fun _ ↦ Pi.single 0 1)
  rw [(iteratedFDerivWithin_of_isOpen (f := coord) 1 openU) hx,
    iteratedFDeriv_one_apply, coord.hasFDerivAt.fderiv]
  simp [coord]
