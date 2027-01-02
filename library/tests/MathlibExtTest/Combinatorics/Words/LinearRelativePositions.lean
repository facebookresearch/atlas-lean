/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.LinearRelativePositions
import MathlibExt.Combinatorics.Words.RelativePositionInjective
import Mathlib.Tactic.NormNum

/-! # Recognizing a periodic word and recovering the parameters of a Pisa word -/

open MetaMathlibExt

-- The constant displacement 2 characterizes aabb aabb ... among words with both letters.
example (w : ℕ → Bool) (hw : BothLettersInfinite w) :
    (∀ n, 1 ≤ n → relativePosition w n = 2) ↔ w = fun i ↦ decide (i % 4 < 2) := by
  let v (i : ℕ) := decide (i % 4 < 2)
  have hv : BothLettersInfinite v := by
    constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro N
    · exact ⟨4 * (N + 1), by simp [v], by omega⟩
    · exact ⟨2 + 4 * (N + 1), by simp [v], by omega⟩
  have formula := linear_relativePosition_examples.1 2 (by decide)
  change _ ↔ w = v
  rw [eq_iff_relativePosition_eq hw hv]
  exact forall_congr' fun n ↦ imp_congr_right fun hn ↦ by
    rw [show relativePosition v n = 2 from formula n hn]

-- The relative positions at ranks one and two determine both substitution parameters.
private abbrev pisa (k j : ℕ) := fun x : Bool ↦ if x then
  List.replicate (k - j) true ++ [false] ++ List.replicate j true else List.replicate 1 true

example {k j k' j' : ℕ} (hj : j < k) (hj' : j' < k') {w v : ℕ → Bool}
    (hw : IsSubstitutionImage (pisa k j) w w) (hv : IsSubstitutionImage (pisa k' j') v v)
    (hw₀ : w 0 = true) (hv₀ : v 0 = true)
    (h₁ : relativePosition w 1 = relativePosition v 1)
    (h₂ : relativePosition w 2 = relativePosition v 2) : k = k' ∧ j = j' := by
  have f := linear_relativePosition_examples.2.1 k j hj w hw hw₀
  have g := linear_relativePosition_examples.2.1 k' j' hj' v hv hv₀
  rw [f 1 (by decide), g 1 (by decide)] at h₁
  rw [f 2 (by decide), g 2 (by decide)] at h₂
  omega

-- With a ↦ abaa and b ↦ a, deleting the first a and b moves the gap at rank 10 from 28 to 31.
example {w : ℕ → Bool} (hw : IsSubstitutionImage (pisa 3 2) w w) (hw₀ : w 0 = true) :
    relativePosition w 10 = 28 ∧ relativePosition (deletion w) 10 = 31 := by
  constructor
  · exact linear_relativePosition_examples.2.1 3 2 (by decide) w hw hw₀ 10 (by decide)
  · exact linear_relativePosition_examples.2.2 3 (by decide) w hw hw₀ 10 (by decide)
