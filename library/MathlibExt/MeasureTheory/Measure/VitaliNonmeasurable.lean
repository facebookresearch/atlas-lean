/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.MeasureTheory.Measure.RationalSelectorSubsets

/-!
# Vitali non-measurable set

Vitali's existence of a subset of `ℝ` that is not Lebesgue measurable,
via choice of representatives in `[0, 1]` for translation by rationals.
-/

@[expose] public section

namespace MeasureTheory

/--
**Vitali's theorem.** There exists a subset of $\mathbb{R}$ that is not Lebesgue measurable.

Source: G. Vitali, Sul problema della misura dei gruppi di punti di una retta, Tipografia Gamberini
e Parmeggiani, Bologna (1905). Here `NullMeasurableSet` w.r.t. `volume` is the
Lebesgue-measurability notion, i.e. measurability for the completion of Lebesgue measure.
-/
theorem vitali_nonmeasurable :
    ∃ s : Set ℝ, ¬ NullMeasurableSet s (volume : Measure ℝ)
  := by
  obtain ⟨V, -, hV, -⟩ :=
    (volume_pos_iff_exists_nonmeasurable_rational_selector (Set.Icc (0 : ℝ) 1)).mp (by simp)
  exact ⟨V, hV⟩

end MeasureTheory
