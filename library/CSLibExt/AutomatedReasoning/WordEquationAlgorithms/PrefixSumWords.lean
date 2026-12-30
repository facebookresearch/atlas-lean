/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DivideAndConquer.MaximumSubarray
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Infix
import Batteries.Data.List.Scan
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin

/-!
# Prefix sum words over a numeric alphabet

An embedding assigns distinct real values to the letters. The prefix sum word records
one sum per letter, omitting the empty prefix. Concatenating blocks shifts the sums in
each block by the total value of the preceding blocks.
-/

@[expose] public section

namespace Cslib.AutomatedReasoning.NumericWord

noncomputable section

variable {α : Type*} (f : α ↪ ℝ)

/-- Every finite alphabet admits distinct real letter values, by `Fintype.equivFin`,
`Fin.valEmbedding` and `Nat.castOrderEmbedding`. -/
theorem exists_real_embedding (α : Type*) [Finite α] : Nonempty (α ↪ ℝ) := by
  let enumeration := Fintype.ofFinite α
  exact ⟨((Fintype.equivFin α).toEmbedding.trans Fin.valEmbedding).trans
    Nat.castOrderEmbedding.toEmbedding⟩

/-- The sum of the real values of the letters, with multiplicity. -/
def wordSum (w : List α) : ℝ := (w.map f).sum

/-- A zero-sum word has total letter value zero. -/
def IsZeroSum (w : List α) : Prop := wordSum f w = 0

/-- The sums of the nonempty prefixes of a word, in order of increasing length.

Source: Aleksi Saarela, *Studying word equations by a method of weighted frequencies*,
Fundamenta Informaticae 162(2–3) (2018), 223–235, https://doi.org/10.3233/FI-2018-1722,
author's copy https://amsaar.gitlab.io/articles/sa18fi.pdf (Section 3: sums, zero-sum words,
prefix sum words and their product formulas, and the notation max and min)
(not read; unverified). -/
def prefixSumWord (w : List α) : List ℝ := w.inits.tail.map (wordSum f)

/-- Add the same real offset to every letter of the prefix sum word. -/
def shiftedPrefixSumWord (r : ℝ) (w : List α) : List ℝ := (prefixSumWord f w).map (· + r)

/-- The empty word has sum zero by `List.sum_nil`. -/
@[simp] theorem wordSum_nil : wordSum f [] = 0 := rfl

/-- There is one prefix sum for each letter, by `List.length_inits` and `List.length_tail`. -/
@[simp] theorem length_prefixSumWord (w : List α) :
    (prefixSumWord f w).length = w.length := by
  simp [prefixSumWord]

/-- Position `i`, counted from zero, contains the sum of the first `i + 1` letters,
by `List.getElem_inits` and `List.getElem_tail`. -/
theorem getElem_prefixSumWord (w : List α) (i : ℕ) (hi : i < w.length) :
    (prefixSumWord f w)[i]'(by simpa using hi) = wordSum f (w.take (i + 1)) := by
  simp [prefixSumWord]

/-- Removing the initial zero of `List.partialSums` gives the prefix sum word, by
`getElem_prefixSumWord`, `List.length_partialSums` and `List.getElem_partialSums`. -/
theorem prefixSumWord_eq_tail_partialSums (w : List α) :
    prefixSumWord f w = (w.map f).partialSums.tail := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    rw [getElem_prefixSumWord f w i (by simpa using hi), List.getElem_tail,
      List.getElem_partialSums]
    simp [wordSum]

/-- For a nonempty word, the prefix sum word is nonempty by `length_prefixSumWord`
and `List.length_pos_iff`. -/
theorem prefixSumWord_ne_nil {w : List α} (h : w ≠ []) : prefixSumWord f w ≠ [] := by
  simpa [← List.length_pos_iff] using h

private theorem mem_tail_inits {u w : List α} : u ∈ w.inits.tail ↔ u <+: w ∧ u ≠ [] := by
  cases w with
  | nil => simp
  | cons a w =>
    rw [List.inits_cons, List.tail_cons]
    cases u <;> simp [List.mem_inits, List.prefix_cons_iff, and_comm, eq_comm]

/-- On a nonempty word, the greatest letter of the prefix sum word is exactly the
maximum prefix sum in the sense of `TimeM.IsMaxPrefixSum`. -/
theorem max_prefixSumWord_eq_iff {w : List α} (h : w ≠ []) (p : ℝ) :
    (prefixSumWord f w).max (prefixSumWord_ne_nil f h) = p ↔
      Cslib.Algorithms.Lean.TimeM.IsMaxPrefixSum (w.map f) p := by
  have he : prefixSumWord f w = (w.map f).inits.tail.map List.sum := by
    simp [prefixSumWord, List.map_inits, ← List.map_tail, Function.comp_def, wordSum]
  rw [List.max_eq_iff, he, List.forall_mem_map]
  simp [Cslib.Algorithms.Lean.TimeM.IsMaxPrefixSum, mem_tail_inits, and_assoc, -List.map_tail]

/-- For a nonempty word, a shift adds the same amount to the greatest and least
prefix sums. The extrema are those of the nonempty prefixes only. -/
theorem extrema_shiftedPrefixSumWord {w : List α} (h : w ≠ []) (r : ℝ) :
    (shiftedPrefixSumWord f r w).max (by simp [shiftedPrefixSumWord, prefixSumWord_ne_nil f h]) =
        (prefixSumWord f w).max (prefixSumWord_ne_nil f h) + r ∧
    (shiftedPrefixSumWord f r w).min (by simp [shiftedPrefixSumWord, prefixSumWord_ne_nil f h]) =
        (prefixSumWord f w).min (prefixSumWord_ne_nil f h) + r := by
  have hn := prefixSumWord_ne_nil f h
  rw [List.max_eq_iff, List.min_eq_iff]
  constructor
  · refine ⟨List.mem_map_of_mem (List.max_mem hn), ?_⟩
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact add_le_add_left (List.le_max_of_mem ha) r
  · refine ⟨List.mem_map_of_mem (List.min_mem hn), ?_⟩
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact add_le_add_left (List.min_le_of_mem ha) r

/-- Appending a word shifts its prefix sums by the sum of the first word, by
`List.inits_append` and `List.sum_append`. -/
theorem prefixSumWord_append (v w : List α) :
    prefixSumWord f (v ++ w) = prefixSumWord f v ++ shiftedPrefixSumWord f (wordSum f v) w := by
  have h : v.inits ≠ [] := List.length_pos_iff.mp (by simp)
  simp [shiftedPrefixSumWord, prefixSumWord, List.tail_append_of_ne_nil h,
    Function.comp_def, wordSum, add_comm]

/-- For a list of blocks, concatenate their prefix sum words, shifting each one by
the sum of the original letters in all earlier blocks. Both the list and its blocks
may be empty. -/
theorem prefixSumWord_flatten (ws : List (List α)) :
    prefixSumWord f ws.flatten = (List.finRange ws.length).flatMap fun i ↦
      shiftedPrefixSumWord f (wordSum f (ws.take i.val).flatten) (ws.get i) := by
  induction ws with
  | nil => simp [prefixSumWord]
  | cons v ws ih =>
    have hr : List.finRange (v :: ws).length = 0 :: (List.finRange ws.length).map Fin.succ :=
      List.finRange_succ (n := ws.length)
    rw [List.flatten_cons, prefixSumWord_append, shiftedPrefixSumWord, ih,
      hr, List.flatMap_cons, List.flatMap_map]
    simp [shiftedPrefixSumWord, List.map_flatMap, Function.comp_def, wordSum,
      add_comm, add_left_comm]

/-- Repeating a zero-sum word repeats its prefix sum word with no offset, including
the zeroth power. -/
theorem prefixSumWord_replicate {w : List α} (hw : IsZeroSum f w) (k : ℕ) :
    prefixSumWord f (List.replicate k w).flatten =
      (List.replicate k (prefixSumWord f w)).flatten := by
  induction k with
  | zero => simp [prefixSumWord]
  | succ k ih =>
    simp [List.replicate_succ, prefixSumWord_append, shiftedPrefixSumWord,
      show wordSum f w = 0 from hw, ih]

end

end Cslib.AutomatedReasoning.NumericWord
