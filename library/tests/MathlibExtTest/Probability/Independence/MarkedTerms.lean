/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Independence.MarkedTerms

/-! Tests for the marked terms of a sequence: the index of a marked term when every index is marked,
when none is and when one is, and the pairing of two product measures at one coordinate. -/

namespace MathlibExtTest.Probability.Independence.MarkedTerms

open MeasureTheory ProbabilityTheory

/-- When every index is marked, the `(i + 1)`-th marked term has index `i`. -/
example (i : ℕ) : markIndex (fun _ ↦ true) i = i :=
  markIndex_eq rfl (by simp)

/-- When no index is marked, the index is `0`. -/
example (i : ℕ) : markIndex (fun _ ↦ false) i = 0 := by
  simp [markIndex]

/-- When only the index `3` is marked, the first marked term has index `3`. -/
example : markIndex (fun k ↦ decide (k = 3)) 0 = 3 :=
  markIndex_eq (by decide) (by decide)

/-- When only the index `3` is marked, there is no second marked term, and its index is `0`. -/
example : markIndex (fun k ↦ decide (k = 3)) 1 = 0 := by
  have h : {k | decide (k = 3) = true ∧
      Nat.count (fun j ↦ decide (j = 3) = true) k = 1} = ∅ := by
    ext k
    simp only [decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    decide
  simp only [markIndex, h, Nat.sInf_empty]

/-- Each coordinate of the paired product measure has the paired law. -/
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : ℕ) :
    (((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
      fun p j ↦ (p.1 j, p.2 j)).map (fun q ↦ q i) = μ.prod ν := by
  rw [Measure.map_prodMk_infinitePi_prod]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ.prod ν) i

end MathlibExtTest.Probability.Independence.MarkedTerms
