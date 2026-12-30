/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.CompressedSparseRow

open Cslib.Computability.Machines.WordRAM
open Cslib.Computability.Machines.WordRAM.CSR

-- Two parallel copies of the same weighted arc, followed by an empty row.
private def rows (u : Fin 2) : List (Fin 2 × ℕ) :=
  if u = 0 then [(1, 7), (1, 7)] else []

example : words rows = [2, 0, 2, 2, 1, 7, 1, 7] := by decide

example : words (n := 0) Fin.elim0 = [0, 0] := by decide

-- Eight cells use all the addresses available at width three.
private def width (m : ℕ) : ℕ := if m = 8 then 3 else m

private theorem space (m : ℕ) : m ≤ id m ∧ id m ≤ 2 ^ width m := by
  refine ⟨le_rfl, ?_⟩
  by_cases h : m = 8
  · subst m
    decide
  · simpa [width, h] using (Nat.lt_two_pow_self (n := m)).le

private theorem fits : ∀ x ∈ words rows, x < 2 ^ width (words rows).length := by
  rw [show words rows = [2, 0, 2, 2, 1, 7, 1, 7] by decide]
  simp [width]

example : ∃ s, RunsIn (program 0) width id (input rows 3) 27 s :=
  (enumerate rows width id space fits 0).1

example : ∃ s, RunsIn (program 1) width id (input rows 3) 13 s :=
  (enumerate rows width id space fits 1).1

-- The second copy is still reported when the final increment wraps the cursor to zero.
example : ∃ s, prefixRun (program 0) 26 (initial rows 3 8) = some s ∧
    (s.reg 5).toNat = 1 ∧ (s.reg 6).toNat = 7 :=
  (enumerate rows width id space fits 0).2 1 (by decide)

-- A cost of eight exceeds a three-bit word even when the addresses fit.
example : ¬ (∀ x ∈ words (fun _ : Fin 1 => [(0, 8)]), x < 2 ^ 3) := by
  intro h
  exact (by decide : ¬ 8 < 2 ^ 3) (h 8 (by decide))
