/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SmoothPlateauAreaDist

open MetaMathlibExt Polynomial

-- Enumerate the defining finite set, without using the recurrence.
example : smoothPlateauAreaDist 3 2 = X ^ 6 + X ^ 5 := by
  have hwords : wordsEndingIn ((Fintype.piFinset fun _ : Fin 3 => Finset.Icc 1 2).filter fun w =>
      (∀ i : Fin 3, i.val = 0 → w i = 2) ∧
        ∀ i k : Fin 3, k.val = i.val + 1 → w k ≤ w i + 1 ∧ w i ≤ w k + 1) 2 =
      {![2, 2, 2], ![2, 1, 2]} := by decide
  rw [smoothPlateauAreaDist, hwords]
  simp (disch := decide) only [areaDist, Finset.sum_insert, Finset.sum_singleton]
  norm_num [wordArea, Fin.sum_univ_succ]

-- The two words of area seven put the lower letter in different positions.
example : smoothPlateauAreaDist 4 2 = X ^ 8 + 2 * X ^ 7 + X ^ 6 := by
  have hwords : wordsEndingIn ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc 1 2).filter fun w =>
      (∀ i : Fin 4, i.val = 0 → w i = 2) ∧
        ∀ i k : Fin 4, k.val = i.val + 1 → w k ≤ w i + 1 ∧ w i ≤ w k + 1) 2 =
      {![2, 2, 2, 2], ![2, 2, 1, 2], ![2, 1, 2, 2], ![2, 1, 1, 2]} := by decide
  rw [smoothPlateauAreaDist, hwords]
  simp (disch := decide) only [areaDist, Finset.sum_insert, Finset.sum_singleton]
  norm_num [wordArea, Fin.sum_univ_succ]
  ring

-- A client of the theorem at length two, where there is no interior, and both boundary families.
example (j : ℕ) (hj : 2 ≤ j) : smoothPlateauAreaDist 2 j = X ^ (j + j) := by
  obtain ⟨hr, hb⟩ := smoothPlateauAreaDist_recurrence 2 j le_rfl hj
  have h := (hb j (by omega)).2
  simpa [h, pow_add] using hr

-- At length three the upper limit includes the one-letter interior.
example : smoothPlateauAreaDist 3 2 =
    X ^ 2 * smoothPlateauAreaDist 2 2 + X ^ 2 * ∑ ℓ ∈ Finset.Icc 1 (3 - 2),
      smoothPlateauAreaDist ℓ (2 - 1) * smoothPlateauAreaDist (3 - ℓ - 1) 2 :=
  (smoothPlateauAreaDist_recurrence 3 2 (by decide) le_rfl).1

example : smoothPlateauAreaDist 5 1 = X ^ 5 ∧ smoothPlateauAreaDist 1 5 = X ^ 5 :=
  (smoothPlateauAreaDist_recurrence 2 2 le_rfl le_rfl).2 5 (by decide)
