/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ScalingInvariantOnOpen
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

namespace MathlibExt.Analysis.ComplexLines.ScalingInvariantTest

private def patch : Set (Fin 2 → ℂ) := {z | z 0 ≠ 0}
private noncomputable def ratio (z : Fin 2 → ℂ) : ℂ := z 1 / z 0

-- Dropping the line-coverage condition gives a false statement: the ratio on this open patch
-- is holomorphic and invariant, but not constant. The patch misses the line through (0, 1).
example : IsOpen patch ∧ DifferentiableOn ℂ ratio patch ∧
    (∀ z (a : ℂ), z ∈ patch → a • z ∈ patch → ratio (a • z) = ratio z) ∧
    (∀ a : ℂ, a • (![0, 1] : Fin 2 → ℂ) ∉ patch) ∧
    ¬ (∃ c : ℂ, ∀ z ∈ patch, ratio z = c) := by
  have h0 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 0) := differentiable_apply 0
  have h1 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 1) := differentiable_apply 1
  have hinv : DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ (z 0)⁻¹) patch :=
    h0.differentiableOn.inv (fun _ hz ↦ hz)
  have hratio : DifferentiableOn ℂ ratio patch := by
    change DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ z 1 / z 0) patch
    simpa only [div_eq_mul_inv, Pi.mul_def] using h1.differentiableOn.mul hinv
  refine ⟨isClosed_singleton.isOpen_compl.preimage (continuous_apply 0), hratio, ?_, ?_, ?_⟩
  · intro z a _ ha
    have ha0 : a ≠ 0 := by
      intro h
      simp [patch, h] at ha
    change (a * z 1) / (a * z 0) = z 1 / z 0
    exact mul_div_mul_left _ _ ha0
  · intro a
    simp [patch]
  · rintro ⟨c, hc⟩
    have hzero := hc ![1, 0] (by simp [patch])
    have hone := hc ![1, 1] (by simp [patch])
    have h : (0 : ℂ) = 1 := by simpa [ratio] using hzero.trans hone.symm
    exact zero_ne_one h

private def reNonzero : Set (Fin 1 → ℂ) := {z | (z 0).re ≠ 0}

-- This open set meets every complex line through zero but is not invariant under scaling.
example : (1 : Fin 1 → ℂ) ∈ reNonzero ∧ Complex.I • (1 : Fin 1 → ℂ) ∉ reNonzero := by
  simp [reNonzero, Pi.smul_apply]

example {f : (Fin 1 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f reNonzero)
    (hscale : ∀ z (a : ℂ), z ∈ reNonzero → a • z ∈ reNonzero → f (a • z) = f z) :
    ∃ c : ℂ, ∀ z ∈ reNonzero, f z = c := by
  have hopen : IsOpen reNonzero :=
    isClosed_singleton.isOpen_compl.preimage (Complex.continuous_re.comp (continuous_apply 0))
  refine exists_const_on_of_holomorphic_scaling_invariant (by decide) hopen hf ?_ hscale
  intro z hz
  have hz0 : z 0 ≠ 0 := by
    intro h
    apply hz
    funext i
    simpa only [Subsingleton.elim i (0 : Fin 1), Pi.zero_apply] using h
  refine ⟨(z 0)⁻¹, ?_⟩
  simp [reNonzero, Pi.smul_apply, inv_mul_cancel₀ hz0]

end MathlibExt.Analysis.ComplexLines.ScalingInvariantTest
