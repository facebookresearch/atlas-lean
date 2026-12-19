/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Prod
import MathlibExt.Combinatorics.Enumerative.RascalAscentComputations
import MathlibExt.Combinatorics.Enumerative.RascalAscentCount
import MathlibExt.Combinatorics.Enumerative.RascalAscentEnumeration

namespace MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted

-- For length four and one ascent the words are 0100, 0110, and 0111.
example : apkCard (3 + 1) 1 = 3 := by
  rw [apkCard_succ_eq_card_image]
  decide

-- For length four and two ascents the words are 0120, 0121, and 0122.
example : apkCard (3 + 1) 2 = 3 := by
  rw [apkCard_succ_eq_card_image]
  decide

-- The two ends of the row consist of 0000 and 0123 respectively.
example : apkCard (3 + 1) 0 = 1 := by
  rw [apkCard_succ_eq_card_image]
  decide

example : apkCard (3 + 1) 3 = 1 := by
  rw [apkCard_succ_eq_card_image]
  decide

-- Four letters cannot have four ascents.
example : apkCard (3 + 1) 4 = 0 := by
  rw [apkCard_succ_eq_card_image]
  decide

example : (apkCard 4 2 : ℤ) = rascalZ 3 2 := apkCard_succ_eq_rascalZ 3 2

section

local instance : DecidablePred IsAscentSeq := fun w => by
  have h := isAscentSeq_iff_all w
  simp only [wordAscents_eq_countP_zip] at h
  exact decidable_of_iff _ h.symm

local instance : DecidablePred Avoids001210 := fun w =>
  decidable_of_iff _ (avoids001210_iff_sublistsLen_all w).symm

-- In a four-letter ascent sequence the letter at index i is at most i, counting from zero.
private def wordsWithAscents (k : ℕ) : Finset (List ℕ) :=
  ((Finset.univ : Finset (Fin 1 × Fin 2 × Fin 3 × Fin 4)).image
    fun (a, b, c, d) => [a.val, b.val, c.val, d.val]).filter
    (fun w => IsAscentSeq w ∧ Avoids001210 w ∧ wordAscents w = k)

-- Compute on the predicates, not the enumeration. In particular 0010 is excluded by 001.
example : wordsWithAscents 1 = { [0, 1, 0, 0], [0, 1, 1, 0], [0, 1, 1, 1] } := by
  simp only [wordsWithAscents, wordAscents_eq_countP_zip]
  decide

example : wordsWithAscents 2 = { [0, 1, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2] } := by
  simp only [wordsWithAscents, wordAscents_eq_countP_zip]
  decide

-- This ascent sequence has no 001, but its final three letters form 210.
example : IsAscentSeq [0, 1, 2, 1, 0] ∧ wordAscents [0, 1, 2, 1, 0] = 2 ∧
    (([0, 1, 2, 1, 0] : List ℕ).sublistsLen 3).all (fun
      | [x, y, z] => decide (¬ (x = y ∧ y < z))
      | _ => true) = true ∧ ¬ Avoids001210 [0, 1, 2, 1, 0] := by
  simp only [isAscentSeq_iff_all, wordAscents_eq_countP_zip, avoids001210_iff_sublistsLen_all]
  decide

end

end MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted
