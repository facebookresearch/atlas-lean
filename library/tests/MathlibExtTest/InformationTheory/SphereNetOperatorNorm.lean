/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SphereNetOperatorNorm
import Mathlib.Tactic.Linarith

open InformationTheory
open scoped RealInnerProductSpace

private def axis (b : Bool) : ℝ := if b then 1 else -1

private theorem unit_axis (b : Bool) : ‖axis b‖ = 1 := by
  cases b <;> norm_num [axis, Real.norm_eq_abs]

private theorem exact_axis (x : ℝ) (hx : ‖x‖ = 1) : ∃ b, ‖x - axis b‖ ≤ 0 := by
  rw [Real.norm_eq_abs] at hx
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx
    exact ⟨true, by simp [axis, hx]⟩
  · rw [abs_of_neg (lt_of_not_ge h)] at hx
    have hx' : x = -1 := by linarith
    exact ⟨false, by simp [axis, hx']⟩

-- At radius zero the signed maximum, not the maximum absolute entry,
-- already recovers |t|, including for a negative scalar operator.
example (t : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun ij : Bool × Bool =>
      ⟪axis ij.1, (t • ContinuousLinearMap.id ℝ ℝ) (axis ij.2)⟫) = |t| := by
  let A : ℝ →L[ℝ] ℝ := t • ContinuousLinearMap.id ℝ ℝ
  let B := Finset.univ.sup' Finset.univ_nonempty (fun ij : Bool × Bool =>
    ⟪axis ij.1, A (axis ij.2)⟫)
  have h := sphere_net_operator_norm A axis axis (ε := 0) le_rfl (by norm_num)
    unit_axis unit_axis exact_axis exact_axis
  have hlo : B ≤ ‖A‖ := h.1
  have hhi : ‖A‖ ≤ B := by simpa [B] using h.2.1
  change B = |t|
  calc
    B = ‖A‖ := le_antisymm hlo hhi
    _ = |t| := by simp [A, norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs]

-- With half-radius nets, measurements bounded by 49/64 certify norm at most 1.
-- The weaker (1 - ε)² denominator alone would not certify this.
example {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (A : E →L[ℝ] F) (U : ι → F) (V : κ → E)
    (hU : ∀ i, ‖U i‖ = 1) (hV : ∀ j, ‖V j‖ = 1)
    (hu : ∀ y : F, ‖y‖ = 1 → ∃ i, ‖y - U i‖ ≤ 1 / 2)
    (hv : ∀ x : E, ‖x‖ = 1 → ∃ j, ‖x - V j‖ ≤ 1 / 2)
    (hc : ∀ i j, ⟪U i, A (V j)⟫ ≤ 49 / 64) : ‖A‖ ≤ 1 := by
  let B := Finset.univ.sup' Finset.univ_nonempty (fun ij : ι × κ =>
    ⟪U ij.1, A (V ij.2)⟫)
  have hB : B ≤ 49 / 64 := Finset.sup'_le _ _ fun ij _ => hc ij.1 ij.2
  have h : ‖A‖ ≤ B / (1 - (1 / 2 : ℝ) ^ 2 / 2) ^ 2 :=
    (sphere_net_operator_norm A U V (by norm_num) (by norm_num) hU hV hu hv).2.1
  norm_num at h
  linarith
