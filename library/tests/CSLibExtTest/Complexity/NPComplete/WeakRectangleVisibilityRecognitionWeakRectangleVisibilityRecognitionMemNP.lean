/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognitionWeakRectangleVisibilityRecognitionMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weak rectangle visibility recognition tests

The verifier accepts a two-edge path with a horizontal band, a vertical band, and an isolated
vertex. It rejects the same instance with a repeated edge.
-/

namespace CSLibExtTest.Complexity.NPComplete

namespace WeakRectangleVisibilityRecognitionWeakRectangleVisibilityRecognitionMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

private def pathInstance : WeakRectangleVisibilityInstance := (4, [(0, 1), (0, 2)])

private def repeatedEdge : WeakRectangleVisibilityInstance := (4, [(0, 1), (0, 2), (0, 1)])

private noncomputable def layout : Fin 4 → Rect :=
  ![(0, 1, 0, 1), (2, 3, 0, 1), (0, 1, 2, 3), (-3, -2, 0, 1)]

private noncomputable def hBand : Rect := (1, 2, 0, 1)

private noncomputable def vBand : Rect := (0, 1, 1, 2)

private theorem hBand_clear (w : Fin 4) :
    Disjoint hBand.region (layout w).interiorRegion := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨⟨hl, hh⟩, ⟨bl, bh⟩⟩ ⟨⟨xl, xh⟩, ⟨yl, yh⟩⟩
  fin_cases w <;> norm_num [hBand, layout, Rect.region, Rect.interiorRegion] at * <;> linarith

private theorem vBand_clear (w : Fin 4) :
    Disjoint vBand.region (layout w).interiorRegion := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨⟨hl, hh⟩, ⟨bl, bh⟩⟩ ⟨⟨xl, xh⟩, ⟨yl, yh⟩⟩
  fin_cases w <;> norm_num [vBand, layout, Rect.region, Rect.interiorRegion] at * <;> linarith

private theorem layout_valid : IsRectangleLayout layout := by
  constructor
  · intro u
    fin_cases u <;>
      norm_num [Rect.NonDegenerate, layout, Matrix.cons_val_zero', Matrix.cons_val_succ']
  · intro u v hne
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨al, ah⟩, ⟨bl, bh⟩⟩ ⟨⟨cl, ch⟩, ⟨dl, dh⟩⟩
    fin_cases u <;> fin_cases v <;>
      first
      | exact hne rfl
      | norm_num [layout, Matrix.cons_val_zero', Matrix.cons_val_succ'] at *
        linarith

private theorem path_feasible : WeakRectangleVisibilityFeasible pathInstance := by
  have hdH : hBand.NonDegenerate := by norm_num [Rect.NonDegenerate, hBand]
  have hdV : vBand.NonDegenerate := by norm_num [Rect.NonDegenerate, vBand]
  have h₀₁ : IsBandOfVisibility layout 0 1 hBand :=
    ⟨hdH, ⟨0, ⟨1, fun _ h => h⟩, ⟨0, fun _ h => h⟩⟩, hBand_clear⟩
  have h₁₀ : IsBandOfVisibility layout 1 0 hBand :=
    ⟨hdH, ⟨1, ⟨0, fun _ h => h⟩, ⟨1, fun _ h => h⟩⟩, hBand_clear⟩
  have h₀₂ : IsBandOfVisibility layout 0 2 vBand :=
    ⟨hdV, ⟨2, ⟨3, fun _ h => h⟩, ⟨2, fun _ h => h⟩⟩, vBand_clear⟩
  have h₂₀ : IsBandOfVisibility layout 2 0 vBand :=
    ⟨hdV, ⟨3, ⟨2, fun _ h => h⟩, ⟨3, fun _ h => h⟩⟩, vBand_clear⟩
  refine ⟨layout, layout_valid, ?_⟩
  intro u v hadj
  change u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1), (0, 2)] ∨
    (v.val, u.val) ∈ [(0, 1), (0, 2)]) at hadj
  fin_cases u <;> fin_cases v <;>
    first
    | exact ⟨hBand, h₀₁⟩
    | exact ⟨hBand, h₁₀⟩
    | exact ⟨vBand, h₀₂⟩
    | exact ⟨vBand, h₂₀⟩
    | norm_num at hadj

example : ∃ (p : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    IsPolyTime verify ∧
      (∃ w, w.length ≤ p.eval (bitEncode pathInstance).length ∧
        verify (bitEncode pathInstance, w) = true) ∧
      ¬ (∃ w, w.length ≤ p.eval (bitEncode repeatedEdge).length ∧
        verify (bitEncode repeatedEdge, w) = true) := by
  obtain ⟨p, verify, hPoly, hCheck⟩ := weakRectangleVisibilityRecognition_mem_NP
  refine ⟨p, verify, hPoly, (hCheck _).mp ?_, fun h => ?_⟩
  · simp only [weakRectangleVisibilityRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨by norm_num [WellFormed, pathInstance], path_feasible⟩
  · have hn := (hCheck _).mpr h
    simp only [weakRectangleVisibilityRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq] at hn
    have hw := hn.1
    norm_num [WellFormed, repeatedEdge] at hw

end WeakRectangleVisibilityRecognitionWeakRectangleVisibilityRecognitionMemNP

end CSLibExtTest.Complexity.NPComplete
