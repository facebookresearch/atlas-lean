/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity

open MetaMathlibExt Finset Polynomial

-- At the lower bound, the only term uses the convention F_{-1} = 1.
example : (∑ j ∈ Icc 1 1, ∑ m ∈ range (1 - j + 1),
    (1 - m - 1).choose (j - 1) * (if m = 0 then 1 else Nat.fib (2 * m - 1))) = 1 := by
  rw [← fib_two_mul_eq_sum_sum_choose_mul_fib_odd 1 (by decide)]
  rfl

-- For n = 3 the three inner sums are 4, 3 and 1.
example : ((List.range 3).map fun i =>
    ∑ m ∈ range (3 - (i + 1) + 1),
      (3 - m - 1).choose i * (if m = 0 then 1 else Nat.fib (2 * m - 1))) = [4, 3, 1] := by
  decide

-- At i = n + 1 the outer interval is empty, leaving just the term with m = 0.
example (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ range (n + 2 - (n + 1)),
      (n - m - 1).choose (n + 1 - 2) * (if m = 0 then 1 else Nat.fib (2 * m - 1))) = 1 := by
  rw [sum_choose_mul_fib_odd_eq_choose_add_sum n (n + 1) hn (by omega) le_rfl]
  simp [show n + 1 - 2 = n - 1 by omega]

-- At n = 5 and i = 3 the isolated term is 4 and the three inner sums are 7, 4 and 1.
example : (∑ m ∈ range (5 + 2 - 3),
    (5 - m - 1).choose (3 - 2) * (if m = 0 then 1 else Nat.fib (2 * m - 1))) = 16 := by
  rw [sum_choose_mul_fib_odd_eq_choose_add_sum 5 3 (by decide) (by decide) (by decide)]
  decide

-- Of the five Catalan words of length 4 ending in 2, only 1212 holds water: one cell, above its
-- third letter.
example : catalanCapacityDist 4 2 = 4 + X := by
  have hwords : wordsEndingIn (catalanWords 4) 2 =
      {![1, 1, 1, 2], ![1, 1, 2, 2], ![1, 2, 1, 2], ![1, 2, 2, 2], ![1, 2, 3, 2]} := by
    decide
  have h₁ : wordCapacity ![1, 1, 1, 2] = 0 := by decide
  have h₂ : wordCapacity ![1, 1, 2, 2] = 0 := by decide
  have h₃ : wordCapacity ![1, 2, 1, 2] = 1 := by decide
  have h₄ : wordCapacity ![1, 2, 2, 2] = 0 := by decide
  have h₅ : wordCapacity ![1, 2, 3, 2] = 0 := by decide
  rw [catalanCapacityDist, capacityDist, hwords, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, h₁, h₂, h₃, h₄, h₅]
  ring

-- The count of capacity-zero words agrees with that polynomial at q = 0.
example : (catalanCapacityDist 4 2).eval 0 = 4 := by
  rw [catalanCapacityDist_eval_zero 4 2 (by decide) (by decide)]
  decide

-- The words 1123, 1223 and 1233 are the Catalan words of length 4 ending in 3, all without water;
-- the two terms of the sum are 2 and 1.
example : ((wordsEndingIn (catalanWords 4) 3).filter fun w => wordCapacity w = 0).card = 3 := by
  decide

example : (catalanCapacityDist 4 3).eval 0 = 3 := by
  rw [catalanCapacityDist_eval_zero 4 3 (by decide) (by decide)]
  decide

-- For n = 5 and i = 3 the three terms are 3, 2 and 2.
example : (catalanCapacityDist 5 3).eval 0 = 7 := by
  rw [catalanCapacityDist_eval_zero 5 3 (by decide) (by decide)]
  decide

-- At i = n the only Catalan word ending in n is 12⋯n, and only the term m = 0 remains.
example (n : ℕ) (hn : 2 ≤ n) : (catalanCapacityDist n n).eval 0 = 1 := by
  rw [catalanCapacityDist_eval_zero n n hn le_rfl]
  simp

-- The three constant boundary values hold at the shortest nonempty length.
example : catalanCapacityDist 1 1 = 1 ∧ catalanMaxEndCapacityDist 1 1 = 1 :=
  ⟨(catalanCapacityDist_boundary 1 (by decide)).2.1,
    (catalanCapacityDist_boundary 1 (by decide)).2.2.1⟩

-- The append-one identity starts at length two.
example : catalanCapacityDist 2 1 = 1 := by
  have hwords : catalanWords 1 = {![1]} := by decide
  have hzero : wordCapacity ![1] = 0 := by decide
  rw [(catalanCapacityDist_boundary 2 (by decide)).1 (by decide), capacityDist, hwords,
    sum_singleton, hzero, pow_zero]

-- Appending 1 preserves the positive-degree term from 1212, whereas the bounded class only
-- contains the all-ones word.
example : (catalanCapacityDist 5 1).coeff 1 = 1 ∧ catalanMaxEndCapacityDist 5 1 = 1 := by
  have h := catalanCapacityDist_boundary 5 (by decide)
  refine ⟨?_, h.2.2.1⟩
  rw [h.1 (by decide), capacityDist, finsetSum_coeff]
  simp only [coeff_X_pow]
  have hwords : (catalanWords 4).filter (fun w => 1 = wordCapacity w) = {![1, 2, 1, 2]} := by
    decide
  rw [← sum_filter, hwords, sum_singleton]

-- At the other endpoint the increasing word is counted once, with or without the bound.
example : catalanCapacityDist 4 4 = 1 ∧ catalanMaxEndCapacityDist 4 4 = 1 :=
  ⟨(catalanCapacityDist_boundary 4 (by decide)).2.1,
    (catalanCapacityDist_boundary 4 (by decide)).2.2.2⟩

example : smoothWords 3 = {![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![1, 2, 2], ![1, 2, 3]} := by
  decide

-- The descending word 1232 counts, but the later ascent in 1212 creates a valley.
example : ((wordsEndingIn (smoothWords 4) 2).filter fun w => wordCapacity w = 0) =
    {![1, 1, 1, 2], ![1, 1, 2, 2], ![1, 2, 2, 2], ![1, 2, 3, 2]} := by
  decide

example : (smoothCapacityDist 5 2).eval 0 = 8 := by
  rw [smoothCapacityDist_eval_zero 5 2 (by decide) (by decide)]
  decide

example (n : ℕ) (hn : 2 ≤ n) : (smoothCapacityDist n n).eval 0 = 1 := by
  rw [smoothCapacityDist_eval_zero n n hn le_rfl]
  simp

-- Generate words by appending each positive letter at most one above the preceding one.
private def smallCatalanWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (smallCatalanWords n).flatMap fun w =>
      match w.getLast? with
      | none => [[1]]
      | some a => (List.range (a + 1)).map fun b => w ++ [b + 1]

-- A column holds water exactly if there is a taller column on each side.
private def noBasin (w : List ℕ) : Bool := (List.range w.length).all fun i =>
  let a := w[i]?.getD 0
  (w.take i).all (fun b => decide (b ≤ a)) || (w.drop (i + 1)).all (fun b => decide (b ≤ a))

-- Generate smooth words independently by appending positive letters within one of the last.
private def smallSmoothWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (smallSmoothWords n).flatMap fun w =>
      match w.getLast? with
      | none => [[1]]
      | some a => ((List.range (a + 1)).filter fun b => a ≤ b + 2).map fun b => w ++ [b + 1]

private def smallSmoothZeroCounts (n : ℕ) : ℕ × ℕ :=
  let ws := (smallSmoothWords n).filter noBasin
  (ws.length, (ws.filter fun w => w.getLast? == some 1).length)

#guard [1, 2, 3, 5].map smallSmoothZeroCounts == [(1, 1), (2, 1), (5, 2), (28, 8)]

example : (capacityDist (smoothWords 1)).eval 0 = 1 ∧ (smoothCapacityDist 1 1).eval 0 = 1 ∧
    (capacityDist (smoothWords 2)).eval 0 = 2 ∧ (smoothCapacityDist 2 1).eval 0 = 1 := by
  obtain ⟨h2, h1, _, ht2, ht1⟩ := smoothWords_zero_capacity_count (n := 2) (hn := by decide)
  exact ⟨ht1, h1, ht2, h2.trans (by decide)⟩

example : (capacityDist (smoothWords 3)).eval 0 = 5 ∧ (smoothCapacityDist 3 1).eval 0 = 2 := by
  have h := smoothWords_zero_capacity_count (n := 3) (hn := by decide)
  exact ⟨(h.2.2.1 (by decide)).trans (by decide), h.1.trans (by decide)⟩

example : (capacityDist (smoothWords 5)).eval 0 = 28 ∧ (smoothCapacityDist 5 1).eval 0 = 8 := by
  have h := smoothWords_zero_capacity_count (n := 5) (hn := by decide)
  exact ⟨(h.2.2.1 (by decide)).trans (by decide), h.1.trans (by decide)⟩

private def capacityZeroWords (n : ℕ) : List (List ℕ) := (smallCatalanWords n).filter noBasin

private theorem counts_four :
    ((capacityZeroWords 4).filter (fun w => w.getLast? == some 1)).length = 5 ∧
      (capacityZeroWords 4).length = 13 := by
  decide +kernel

-- The one-letter case checks the special convention separately from the induction.
example : (catalanCapacityDist 1 1).eval 0 = 1 := by
  simpa using (catalanWords_zero_capacity_count 1 le_rfl).1

-- At size four the only excluded word is 1212; five of the remaining words end in 1.
example : (catalanCapacityDist 4 1).eval 0 =
      (((capacityZeroWords 4).filter (fun w => w.getLast? == some 1)).length : ℤ) ∧
    (capacityDist (catalanWords 4)).eval 0 = ((capacityZeroWords 4).length : ℤ) := by
  have h := catalanWords_zero_capacity_count 4 (by decide)
  rw [h.1, h.2, counts_four.1, counts_four.2]
  decide +kernel

-- Reuse the enumerator above, but compute depths independently from the two list segments.
private def smallPeakCapacity (n : ℕ) : ℕ :=
  ((smallCatalanWords n).map fun w => ((List.range w.length).map fun i =>
    min ((w.take i).foldl max 0) ((w.drop (i + 1)).foldl max 0) - w[i]?.getD 0).sum).foldl max 0

#guard ([0, 1, 2, 6, 7, 8].map smallPeakCapacity == [0, 0, 0, 3, 5, 7])

-- Exercise all three residue classes, with the distributions and word sets opaque.
example : (capacityDist (catalanWords (3 * 2))).natDegree = 3 ∧
    (capacityDist (catalanWords (3 * 2 + 1))).natDegree = 5 ∧
      (capacityDist (catalanWords (3 * 2 + 2))).natDegree = 7 := by
  obtain ⟨h0, h1, h2⟩ := catalanWords_capacity_natDegree (m := 2)
  exact ⟨h0.trans (by decide), h1.trans (by decide), h2.trans (by decide)⟩

example : (capacityDist (catalanWords (3 * 0))).natDegree = 0 ∧
    (capacityDist (catalanWords (3 * 0 + 1))).natDegree = 0 ∧
      (capacityDist (catalanWords (3 * 0 + 2))).natDegree = 0 :=
  catalanWords_capacity_natDegree (m := 0)

-- Exercise the sharp lower bound and all three length residues.
example : (capacityDist (catalanWords 4)).leadingCoeff = 1 ∧
    (capacityDist (catalanWords 5)).leadingCoeff = 1 ∧
    (capacityDist (catalanWords 6)).leadingCoeff = 2 := by
  rw [catalanWords_capacity_leadingCoeff 4 (by decide),
    catalanWords_capacity_leadingCoeff 5 (by decide),
    catalanWords_capacity_leadingCoeff 6 (by decide)]
  decide

-- The two distinct ridges at length six both hold three cells.
example : wordCapacity ![1, 2, 1, 1, 1, 2] = 3 ∧
    wordCapacity ![1, 2, 3, 1, 2, 3] = 3 := by decide
