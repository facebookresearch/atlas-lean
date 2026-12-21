/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.OuterMeasure.AE

/-!
# Distribution-free failure-probability bracket

If two variables satisfy `|g - L| ≤ delta` on an event `B`, then the
failure probability of `g` is bracketed by that of `L` shifted by
`delta`, up to the exceptional probability of `Bᶜ`:
`P (L ≤ -delta) - P (Bᶜ) ≤ P (g ≤ 0) ≤ P (L ≤ delta) + P (Bᶜ)`.
The theorems are stated as two inequalities for an arbitrary measure
(no measurability or distribution assumption); the corollary combines
them in subtracted (truncated) form. Equality counts as failure,
matching `MathlibExt.Probability.Reliability.LimitState`.

## Main results

* `Reliability.measure_failure_bracket_upper` and
  `Reliability.measure_failure_bracket_lower`: the two sides.
* `Reliability.measure_failure_bracket`: the subtracted bracket for an
  arbitrary measure.
-/

@[expose] public section

namespace Reliability

open MeasureTheory Set

/-- If `P ω` implies `Q ω` for every `ω ∈ B`, then
`μ {ω | P ω} ≤ μ {ω | Q ω} + μ Bᶜ`, for an arbitrary measure `μ`. -/
private theorem measure_le_add_compl_of_imp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {P Q : Ω → Prop} (B : Set Ω)
    (himp : ∀ ω : Ω, ω ∈ B → P ω → Q ω) :
    μ {ω : Ω | P ω} ≤ μ {ω : Ω | Q ω} + μ Bᶜ := by
  calc μ {ω : Ω | P ω}
      ≤ μ ({ω : Ω | P ω} ∩ B) + μ ({ω : Ω | P ω} \ B) :=
        measure_le_inter_add_sdiff μ {ω : Ω | P ω} B
    _ ≤ μ {ω : Ω | Q ω} + μ Bᶜ :=
        add_le_add (measure_mono fun ω hω => himp ω hω.2 hω.1)
          (measure_mono fun ω hω => hω.2)

/-- Distribution-free error bracket, upper side: if `|g - L| ≤ delta` on
an event `B`, then `P (g ≤ 0) ≤ P (L ≤ delta) + P (Bᶜ)`, with no
measurability or distribution assumption. -/
theorem measure_failure_bracket_upper {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g L : Ω → ℝ) (B : Set Ω) (delta : ℝ)
    (h : ∀ ω : Ω, ω ∈ B → |g ω - L ω| ≤ delta) :
    μ {ω : Ω | g ω ≤ 0} ≤ μ {ω : Ω | L ω ≤ delta} + μ Bᶜ := by
  refine measure_le_add_compl_of_imp μ B fun ω hB hg => ?_
  have habs := abs_le.mp (h ω hB)
  linarith [habs.1]

/-- Distribution-free error bracket, lower side: under the same premise,
`P (L ≤ -delta) ≤ P (g ≤ 0) + P (Bᶜ)`. -/
theorem measure_failure_bracket_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g L : Ω → ℝ) (B : Set Ω) (delta : ℝ)
    (h : ∀ ω : Ω, ω ∈ B → |g ω - L ω| ≤ delta) :
    μ {ω : Ω | L ω ≤ -delta} ≤ μ {ω : Ω | g ω ≤ 0} + μ Bᶜ := by
  refine measure_le_add_compl_of_imp μ B fun ω hB hL => ?_
  have habs := abs_le.mp (h ω hB)
  linarith [habs.2]
/-- The bracket in subtracted form, for an arbitrary measure:
`μ (L ≤ -delta) - μ Bᶜ ≤ μ (g ≤ 0) ≤ μ (L ≤ delta) + μ Bᶜ` in `ℝ≥0∞`
truncated subtraction. -/
theorem measure_failure_bracket {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g L : Ω → ℝ) (B : Set Ω)
    (delta : ℝ) (h : ∀ ω : Ω, ω ∈ B → |g ω - L ω| ≤ delta) :
    μ {ω : Ω | L ω ≤ -delta} - μ Bᶜ ≤ μ {ω : Ω | g ω ≤ 0}
      ∧ μ {ω : Ω | g ω ≤ 0} ≤ μ {ω : Ω | L ω ≤ delta} + μ Bᶜ :=
  ⟨tsub_le_iff_right.mpr (measure_failure_bracket_lower μ g L B delta h),
    measure_failure_bracket_upper μ g L B delta h⟩

end Reliability
