/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TotalDiscrepancyDefs
import CSLibExt.Complexity.NPComplete.TotalDiscrepancyHardness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Tests for `TotalDiscrepancyDefs` and `TotalDiscrepancyHardness`:
- Type check of `satDec_polyManyOneRed_totalDiscrepancy`.
- Malformed bitstrings (`[]`, `[true]`) are rejected by `totalDiscrepancyDec`.
- A well-formed feasible instance (`([(2, 1)], 1)`) is accepted by `totalDiscrepancyDec`.
- A well-formed infeasible instance (`([(2, 1), (2, 1)], 1)`) is rejected by `totalDiscrepancyDec`.
- An ill-formed instance with zero task length (`([(0, 1)], 1)`) is rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.TotalDiscrepancyHardness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.TotalDiscrepancy

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec totalDiscrepancyDec :=
  satDec_polyManyOneRed_totalDiscrepancy

example : totalDiscrepancyDec [] = false := by
  have h : bitDecode (α := TotalDiscrepancyInstance) [] = none := rfl
  simp [totalDiscrepancyDec, h]

example : totalDiscrepancyDec [true] = false := by
  have h : bitDecode (α := TotalDiscrepancyInstance) [true] = none := rfl
  simp [totalDiscrepancyDec, h]

example : totalDiscrepancyDec (bitEncode (([(2, 1)], 1) : TotalDiscrepancyInstance)) = true := by
  rw [totalDiscrepancyDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  refine ⟨⟨by decide, fun x hx => by simp at hx; rcases hx with rfl; omega, by omega⟩,
    fun _ => (0 : ℝ), ?_, ?_⟩
  · intro a b hab
    exact absurd (Fin.ext (by have ha : a.1 < 1 := a.2; have hb : b.1 < 1 := b.2; omega)) hab
  · simp [taskLength, preferredMidtime]

example :
    totalDiscrepancyDec (bitEncode (([(2, 1), (2, 1)], 1) : TotalDiscrepancyInstance)) = false := by
  rw [totalDiscrepancyDec, bitDecode_bitEncode]
  simp only [decide_eq_false_iff_not]
  rintro ⟨_, s, hs, hcost⟩
  have hne : (⟨0, by decide⟩ : Task ([(2, 1), (2, 1)], 1)) ≠ ⟨1, by decide⟩ := by decide
  have hno := hs ⟨0, by decide⟩ ⟨1, by decide⟩ hne
  have hsum :
      (∑ t : Task ([(2, 1), (2, 1)], 1),
        |s t + (taskLength ([(2, 1), (2, 1)], 1) t : ℝ) / 2 -
          (preferredMidtime ([(2, 1), (2, 1)], 1) t : ℝ)|) =
      |s ⟨0, by decide⟩ + (taskLength ([(2, 1), (2, 1)], 1) ⟨0, by decide⟩ : ℝ) / 2 -
          (preferredMidtime ([(2, 1), (2, 1)], 1) ⟨0, by decide⟩ : ℝ)| +
        |s ⟨1, by decide⟩ + (taskLength ([(2, 1), (2, 1)], 1) ⟨1, by decide⟩ : ℝ) / 2 -
          (preferredMidtime ([(2, 1), (2, 1)], 1) ⟨1, by decide⟩ : ℝ)| :=
    Fin.sum_univ_two (fun t : Fin 2 =>
      |s t + (taskLength ([(2, 1), (2, 1)], 1) t : ℝ) / 2 -
        (preferredMidtime ([(2, 1), (2, 1)], 1) t : ℝ)|)
  rw [hsum] at hcost
  have hl0 : taskLength ([(2, 1), (2, 1)], 1) ⟨0, by decide⟩ = 2 := rfl
  have hl1 : taskLength ([(2, 1), (2, 1)], 1) ⟨1, by decide⟩ = 2 := rfl
  have hp0 : preferredMidtime ([(2, 1), (2, 1)], 1) ⟨0, by decide⟩ = 1 := rfl
  have hp1 : preferredMidtime ([(2, 1), (2, 1)], 1) ⟨1, by decide⟩ = 1 := rfl
  rw [hl0, hl1] at hno
  rw [hl0, hl1, hp0, hp1] at hcost
  have h1 := neg_le_abs (s ⟨0, by decide⟩ + ((2 : ℕ) : ℝ) / 2 - ((1 : ℕ) : ℝ))
  have h2 := le_abs_self (s ⟨1, by decide⟩ + ((2 : ℕ) : ℝ) / 2 - ((1 : ℕ) : ℝ))
  have h3 := neg_le_abs (s ⟨1, by decide⟩ + ((2 : ℕ) : ℝ) / 2 - ((1 : ℕ) : ℝ))
  have h4 := le_abs_self (s ⟨0, by decide⟩ + ((2 : ℕ) : ℝ) / 2 - ((1 : ℕ) : ℝ))
  norm_num at hno hcost h1 h2 h3 h4
  rcases hno with h | h <;> linarith

example :
    totalDiscrepancyDec (bitEncode (([(0, 1)], 1) : TotalDiscrepancyInstance)) = false := by
  rw [totalDiscrepancyDec, bitDecode_bitEncode]
  simp only [decide_eq_false_iff_not]
  rintro ⟨⟨_, hpos, _⟩, _⟩
  have := hpos (0, 1) (by simp)
  omega

end CSLibExtTest.Complexity.NPComplete.TotalDiscrepancyHardness
