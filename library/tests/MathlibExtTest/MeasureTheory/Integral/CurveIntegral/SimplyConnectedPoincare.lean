/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.LinearMap
public import MathlibExt.MeasureTheory.Integral.CurveIntegral.SimplyConnectedPoincare

@[expose] public section

open Set Metric

namespace MathlibExtTest.MeasureTheory.Integral.CurveIntegral.SimplyConnectedPoincare

/-- A nonempty convex set is simply connected, being contractible. -/
private theorem isSimplyConnected_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) : IsSimplyConnected s :=
  have := hs.contractibleSpace hne
  inferInstanceAs (SimplyConnectedSpace s)

-- A real-differentiable closed `1`-form on an open ball, with values in a complete space, has a
-- potential.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {ω : E → E →L[ℝ] F} (x : E) {r : ℝ} (hr : 0 < r)
    (hω : DifferentiableOn ℝ ω (ball x r))
    (hdω : ∀ a ∈ ball x r, ∀ u w, fderiv ℝ ω a u w = fderiv ℝ ω a w u) :
    ∃ f : E → F, ∀ a ∈ ball x r, HasFDerivAt f (ω a) a :=
  (isSimplyConnected_of_convex (convex_ball x r)
    (nonempty_ball.mpr hr)).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball hω hdω

-- A closed complex `1`-form on the upper half-plane has a potential.
example {ω : ℂ → ℂ →L[ℂ] ℂ} (hω : DifferentiableOn ℝ ω {z | 0 < z.im})
    (hdω : ∀ a ∈ {z : ℂ | 0 < z.im}, ∀ u w, fderiv ℝ ω a u w = fderiv ℝ ω a w u) :
    ∃ f : ℂ → ℂ, ∀ a ∈ {z : ℂ | 0 < z.im}, HasFDerivAt f (ω a) a := by
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt Complex.imLm.isLinear 0
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact (isSimplyConnected_of_convex hconv
    ⟨Complex.I, by simp⟩).exists_forall_hasFDerivAt_of_fderiv_symmetric hopen hω hdω

-- The gradient field `x ↦ ⟪x, ·⟫` of `‖x‖² / 2` has a smooth potential on any open simply
-- connected set.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Set E} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) :
    ∃ f : E → ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) + 1) f U ∧ ∀ a ∈ U, HasFDerivAt f (innerSL ℝ a) a := by
  refine hUs.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric hU le_top
    (innerSL ℝ).contDiff.contDiffOn fun a _ u w => ?_
  rw [(innerSL ℝ).fderiv]
  exact real_inner_comm _ _

-- Local potentials glue on a simply connected open set: here, a constant form with the local
-- potential `L` near every point.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {U : Set E} (hU : IsOpen U) (hUs : IsSimplyConnected U) :
    ∃ f : E → F, ∀ a ∈ U, HasFDerivAt f L a :=
  hUs.exists_forall_hasFDerivAt_of_forall_exists_nhds (ω := fun _ => L) hU
    fun _ _ => ⟨univ, Filter.univ_mem, L, fun _ _ => L.hasFDerivAt⟩

end MathlibExtTest.MeasureTheory.Integral.CurveIntegral.SimplyConnectedPoincare
