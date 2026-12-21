/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GenericBlockAvoidance
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Two identical unshifted diagonal blocks acquire distinct zeroes almost surely -/

open MeasureTheory Matrix MetaMathlibExt.Matrix

example : ∀ᵐ p : Fin 1 ⊕ Fin 2 → ℝ, p (.inr 0) ≠ p (.inr 1) := by
  let G (y : ℝ × (Fin 1 → ℝ)) := diagonal (fun _ : Fin 2 ↦ y.1)
  let d (z : (ℝ × (Fin 1 → ℝ)) × (Fin 2 → ℝ)) := z.1.2
  have hG (i j) : Differentiable ℝ (fun y ↦ G y i j) := by
    by_cases h : i = j <;> simp [G, h]
  have hd : Differentiable ℝ d := by unfold d; fun_prop
  filter_upwards [ae_pairwise_nonsingular_blocks G hG d hd id] with p hp
  intro he
  let y := (-p (.inr 0), fun i : Fin 1 ↦ p (.inl i))
  apply zero_ne_one (α := Fin 2)
  apply hp y rfl
  · rw [det_toSquareBlock_id]
    simp [G, y]
  · rw [det_toSquareBlock_id]
    simp [G, y, he]
