/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.FinRange
import MathlibExt.Combinatorics.Additive.UnitSquareConsecutiveTwentyFive
import MathlibExt.Combinatorics.Additive.UnitSquareWeightsTwentyFive

open Finset MetaMathlibExt

-- The first pair lifts: 1 and 6 agree modulo 5 but their difference is not zero modulo 25.
example : HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 25)
    (![1, 6, 10, 2, 12, 18, 3, 9, 20] : Fin 9 → ZMod 25) := by
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨0, 1, by decide,
    (exists_unitSquareWeightedSum_zero_twentyFive_iff _ _).mpr ⟨fun i => i == 0, ?_⟩⟩
  decide

-- This block is detected on the quotients: 1 - 2 + 1 = 0 modulo 5.
example : HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 25)
    (![5, 10, 5, 1, 2, 3, 4, 6, 7] : Fin 9 → ZMod 25) := by
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨0, 2, by decide,
    (exists_unitSquareWeightedSum_zero_twentyFive_iff _ _).mpr ⟨fun i => i == 1, ?_⟩⟩
  decide

-- Client: minimality of the public constant excludes length eight.
example : 8 ∉ weightedConsecutiveDefiningSet 25 (unitSquareSet 25) := by
  intro h8
  have h := (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mp
    weightedConsecutiveConstant_unitSquares_twentyFive.2
  exact (by decide : ¬ (9 : ℕ) ≤ 8) (h.2 h8)

-- Client: the constant gives a forcing length of nine.
example : 9 ∈ weightedConsecutiveDefiningSet 25 (unitSquareSet 25) :=
  ((weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mp
    weightedConsecutiveConstant_unitSquares_twentyFive.2).1

-- Accumulate the signed sums, branching only on nonzero terms.
private def signedSums (xs : List (ZMod 5)) : List (ZMod 5) :=
  xs.foldr (fun x sums => if x = 0 then sums else sums.map (x + ·) ++ sums.map (-x + ·)) [0]

private theorem sum_mem_signedSums (l : List (Fin 8)) (f : Fin 8 → ZMod 5) (b : Fin 8 → Bool) :
    (l.map fun i => (if b i then (-1 : ZMod 5) else 1) * f i).sum ∈ signedSums (l.map f) := by
  induction l with
  | nil => simp [signedSums]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, signedSums, List.foldr_cons]
    by_cases h : f i = 0
    · rw [ite_eq_left h, h, mul_zero, zero_add]
      exact ih
    · simp only [ite_eq_right h, List.mem_append, List.mem_map]
      cases b i
      · exact Or.inl ⟨_, ih, by simp⟩
      · exact Or.inr ⟨_, ih, by simp⟩

-- Check the obstruction independently, with different lifts of the two unit residues.
example : ¬ HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 25)
    (![5, 10, 6, 5, 10, 7, 5, 10] : Fin 8 → ZMod 25) := by
  let S : Fin 8 → ZMod 25 := ![5, 10, 6, 5, 10, 7, 5, 10]
  let indices (s t : Fin 8) := (List.finRange 8).filter fun j => decide (s ≤ j ∧ j ≤ t)
  let allZero (s t : Fin 8) := (indices s t).all fun j => decide ((ZMod.cast (S j) : ZMod 5) = 0)
  let term (s t i : Fin 8) : ZMod 5 :=
    if allZero s t then ((S i).val / 5 : ℕ) else ZMod.cast (S i)
  have noZero : ∀ s t : Fin 8, s ≤ t → 0 ∉ signedSums ((indices s t).map (term s t)) := by
    decide
  rw [hasConsecutiveWeightedZeroSumSubseq_iff]
  rintro ⟨s, t, hst, hw⟩
  obtain ⟨b, hb⟩ := (exists_unitSquareWeightedSum_zero_twentyFive_iff _ S).mp hw
  have hmem (i : Fin 8) : i ∈ indices s t ↔ i ∈ Icc s t := by simp [indices, mem_Icc]
  have hI : (indices s t).toFinset = Icc s t := by ext i; simpa only [List.mem_toFinset] using hmem i
  have hn : (indices s t).Nodup := (List.nodup_finRange 8).filter _
  have hz : allZero s t = true ↔ ∀ j ∈ Icc s t, (ZMod.cast (S j) : ZMod 5) = 0 := by
    simp only [allZero, List.all_eq_true, decide_eq_true_eq, hmem]
  simp only [← hz] at hb
  change (∑ i ∈ Icc s t, (if b i then (-1 : ZMod 5) else 1) * term s t i) = 0 at hb
  have hm := sum_mem_signedSums (indices s t) (term s t) b
  rw [← List.sum_toFinset _ hn, hI, hb] at hm
  exact noZero s t hst hm
