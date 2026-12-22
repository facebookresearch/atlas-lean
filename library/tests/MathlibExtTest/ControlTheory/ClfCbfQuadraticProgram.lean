/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.ClfCbfQuadraticProgram
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Test of the CLF–CBF program at a safety boundary

For the scalar integrator with safe set $x\ge 1$, at $x=1$ the unique optimum for zero
reference and unit weights is $(0,2)$ for $V(x)=x^2$ with decay rate $2$.
-/

open ControlTheory Set

namespace MathlibExtTest.ControlTheory.ClfCbfQuadraticProgram

local notation "X" => EuclideanSpace ℝ (Fin 1)
local notation "coord" => (EuclideanSpace.proj (0 : Fin 1) : X →L[ℝ] ℝ)
local notation "e" => (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma integratorCLF : IsExpStabilizingCLF univ (fun _ : X ↦ 0)
    (fun _ ↦ ContinuousLinearMap.id ℝ X) 1 1 2 (fun x ↦ ‖x‖ ^ 2) := by
  refine ⟨isOpen_univ, mem_univ _, contDiffOn_const, contDiffOn_const, rfl,
    (contDiff_norm_sq ℝ).contDiffOn, fun x _ ↦ sq_nonneg _, one_pos, one_pos, two_pos,
    fun x _ ↦ ⟨by simp, by simp, le_trans (iInf_le _ (-x)) ?_⟩⟩
  simp [fderiv_norm_sq_apply]

private lemma barrierDerivative (x : X) : fderiv ℝ (fun y ↦ coord y - 1) x = coord :=
  ((coord).hasFDerivAt.sub_const (1 : ℝ)).fderiv

private lemma integratorCBF : ∀ x ∈ (univ : Set X), ∃ u : X,
    -(coord x - 1) ≤ fderiv ℝ (fun y ↦ coord y - 1) x (0 + ContinuousLinearMap.id ℝ X u) := by
  intro x _
  refine ⟨e - x, ?_⟩
  rw [barrierDerivative, zero_add, ContinuousLinearMap.id_apply, map_sub, neg_sub]
  simp

example :
    let qp := clfCbfQuadraticProgram (α := id) (H := 1) (p := 1) (h := fun y : X ↦ coord y - 1)
      (LocallyLipschitz.const _).locallyLipschitzOn (LocallyLipschitz.const _).locallyLipschitzOn
      integratorCLF ((coord).contDiff.sub contDiff_const).contDiffOn strictMono_id rfl
      integratorCBF Matrix.PosDef.one (fun _ ↦ 0) one_pos e (mem_univ _)
    qp.val = {(0, 2)} := by
  intro qp
  rw [qp.property.1]
  apply Set.eq_singleton_iff_unique_mem.mpr
  have hopt : (0, 2) ∈ qp.val := by
    rw [qp.property.1]
    simp only [barrierDerivative]
    simp [isMinOn_iff, fderiv_norm_sq_apply, EuclideanSpace.inner_single_left, dotProduct]
    intro v t ht hv
    nlinarith [sq_nonneg (v 0)]
  rw [qp.property.1] at hopt
  refine ⟨hopt, fun z hz ↦ ?_⟩
  exact (qp.property.2.1.subset (subset_univ _) qp.property.2.2.1).eq_of_isMinOn
    hz.2 hopt.2 hz.1 hopt.1

end MathlibExtTest.ControlTheory.ClfCbfQuadraticProgram
