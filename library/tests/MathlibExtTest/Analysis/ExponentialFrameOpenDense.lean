/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ExponentialFrameOpenDense
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Boundary tests for exponential frame inequalities

On the empty time set every frequency set works; on a unit interval the empty frequency
set fails the positive lower bound, as witnessed by the constant function one. The last example
applies the existence theorem with exactly its stated hypotheses.
-/

open MeasureTheory
open MathlibExt.Analysis.ExponentialFrameOpenDenseOWR720Problem012Wanted

example (Λ : Set ℝ) : IsExponentialFrame ∅ Λ := by
  exact ⟨1, 1, zero_lt_one, le_rfl, fun f _ ↦ by simp⟩

example : ¬ IsExponentialFrame (Set.Ioc (0 : ℝ) 1) ∅ := by
  rintro ⟨a, b, ha, _, h⟩
  have hl := (h (fun _ ↦ (1 : ℂ)) (memLp_const _)).1
  have hzero : ENNReal.ofReal a ≤ 0 := by simpa [Real.volume_Ioc] using hl
  exact (not_le.mpr (ENNReal.ofReal_pos.mpr ha)) hzero

example (A : Set ℝ) (ho : IsOpen A) (hd : Dense A) (hm : volume A < ⊤) :
    ∃ Λ : Set ℝ, IsExponentialFrame A Λ := openDenseExponentialFrame_holds A ho hd hm
