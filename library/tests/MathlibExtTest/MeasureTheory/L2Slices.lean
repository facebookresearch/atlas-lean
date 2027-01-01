/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.L2Slices
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Real square-integrable slices, including the zero fallback -/

open MeasureTheory MeasureTheory.L2Slices Set

example {f : ℝ → ℝ} (h : ¬ MemLp f 2 volume) : pack volume f = 0 := by
  simp [pack, h]

example (T : ℝ) {f : ℝ → ℝ → ℝ}
    (h : MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod volume)) :
    MemLp (fun t => pack volume (f t)) 2 (volume.restrict (Ioo 0 T)) := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  exact mem_pack h
