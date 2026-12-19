/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.AccessibleScore

/-! # Exact-score accessibility: witnesses, orientation and binary input boundaries -/

open Cslib.Bioinformatics.Motifs.PWM Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

-- Choosing just the first position must not select the second item.
example : score (itemMatrix [2, 5]) (fun i => decide (i.val = 0)) = 2 := by decide

-- The repeated threes are distinct positions. The zero is optional, not a delimiter.
example : natAccessibleDec (subsetSumToTable (encodeSS [3, 0, 3] 6)) = true := by
  rw [subsetSumToTable_encode]
  simp only [natAccessibleDec, decodeNatTable_encode, decide_eq_true_eq]
  exact ⟨fun _ => true, by decide⟩

-- Both rows are arbitrary in an input table: the witness reads 2 from the first and 7 from
-- the second. This does not hold for a model that treats every second coefficient as zero.
example : natAccessibleDec (encodeNatTable [(2, 8), (5, 7)] 9) = true := by
  simp only [natAccessibleDec, decodeNatTable_encode, decide_eq_true_eq]
  exact ⟨fun i => decide (i.val = 0), by decide⟩

example : natAccessibleDec (encodeNatTable [] 0) = true := by
  simp [natAccessibleDec, Accessible, score]

-- A genuine fixed no-instance: the target is decoded, but the only word has score zero.
example : decodeNatTable (subsetSumToTable noSS) = some ([], 1) ∧
    natAccessibleDec (subsetSumToTable noSS) = false := by
  simp [noSS, subsetSumToTable_encode, natAccessibleDec, Accessible, score]

-- Score 1 is in the range [0,2] but is not attained.
example : ¬ Accessible (itemMatrix [2]) 1 := by
  rintro ⟨w, h⟩
  rw [score_itemMatrix] at h
  cases hw : w 0 <;> simp [List.ofFn_succ, hw, SSVerify.pick] at h

-- Missing target, dangling marker, noncanonical binary zero, unequal widths.
example : decodeNatTable (subsetSumToTable []) = none ∧
    decodeNatTable (subsetSumToTable [true]) = none ∧
    decodeNatTable (subsetSumToTable [true, false, false]) = none ∧
    decodeNatTable (delimit (encodeSS [3] 0)) = none := by decide

example : natAccessibleDec [true] = false := by rfl

-- Negative target reached by selecting a negative entry, but not by any nonnegative column.
example : intAccessibleDec (encodeIntTable [(-2, 7)] (-2)) = true := by
  rw [intAccessibleDec_encode]
  exact ⟨fun _ => true, by decide⟩

example : intAccessibleDec (encodeIntTable [] (-1)) = false := by
  simp [Bool.eq_false_iff, intAccessibleDec_encode, Accessible, score]

-- A full-support law detects the negative score by comparing adjacent exact tails.
example (q : Bool → ℝ) (hq : ∀ b, 0 < q b) :
    pValue q (twoLetterMatrix [(-2, 7)]) (-1) < pValue q (twoLetterMatrix [(-2, 7)]) (-2) := by
  apply (accessible_iff_pValue_drop q hq (twoLetterMatrix [(-2, 7)]) (-2)).mp
  exact ⟨fun _ => true, by decide⟩
