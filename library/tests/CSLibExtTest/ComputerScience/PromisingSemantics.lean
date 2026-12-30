/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.PromisingSemantics

/-!
# Separator checks for concrete relaxed reads
-/

namespace CSLibExtTest.ComputerScience.PromisingSemantics

open Cslib.PromisingSemantics

-- Each message here is identified by its timestamp. Read the separator twice and
-- skip the 'b'. The two copies of 'a' come from different messages.
example :
    List.Pairwise (· < ·) [1, 4] ∧ [1, 4].Nodup ∧ List.Sublist ['a', 'a'] ['a', 'b', 'a'] := by
  let value : ℕ → Option Char := fun i =>
    if i = 2 then none else if i = 3 then some 'b' else some 'a'
  have h := separated_reads_sublist (fun i => i) value [4, 1, 3, 2] [1, 2, 2, 4] 1
    (by decide) (by decide) (by decide) (by decide)
  have sorted : [4, 1, 3, 2].mergeSort (fun i j => decide (i ≤ j)) = [1, 2, 3, 4] := by
    rw [List.mergeSort_eq_insertionSort (· ≤ ·)]
    simp
  rw [sorted] at h
  exact h

-- The letter before the initial view cannot be read. Both end separators are allowed.
example : List.Sublist ['b'] ['a', 'b'] := by
  have h := separated_reads_sublist Prod.fst Prod.snd
    [(1, some 'a'), (2, none), (3, some 'b'), (4, none)]
    [(2, none), (3, some 'b'), (4, none)] (2 : ℕ)
    (by decide) (by decide) (by decide) (by decide)
  rw [List.mergeSort_of_pairwise (by decide)] at h
  exact h.2.2

-- An empty alphabet and a repeated separator give no letter reads.
example : ([] : List (ℕ × Option Empty)).Nodup := by
  exact (separated_reads_sublist Prod.fst Prod.snd
    ([(1, none)] : List (ℕ × Option Empty)) [(1, none), (1, none)] 0
    (by decide) (by decide) (by decide) (by decide)).2.1

-- With no messages, the empty read sequence is legal.
example : List.Sublist ([] : List Char) [] := by
  have h := separated_reads_sublist Prod.fst Prod.snd
    ([] : List (ℕ × Option Char)) [] 7
    (by decide) (by decide) (by decide) (by decide)
  simp only [List.mergeSort_nil] at h
  exact h.2.2

end CSLibExtTest.ComputerScience.PromisingSemantics
