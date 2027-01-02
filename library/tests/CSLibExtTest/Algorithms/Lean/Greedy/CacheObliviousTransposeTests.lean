/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.CacheObliviousTranspose
meta import CSLibExt.Algorithms.Lean.Greedy.CacheObliviousTranspose

/-! # Regression tests for unaligned scans and the recursive row-major transpose -/

namespace Cslib.Algorithms.Lean.IdealCache.Tests

open CacheAlgorithm Cslib.Decidability

-- Realize a scan as a completed sequence of direct RAM loads, including the empty scan.
example (C : Config) (a n : ℕ) (input : List ℕ) :
    ∃ steps, (oblivious ((List.range' a n).map fun i => .load (.dir i))).trace C input n =
        some steps ∧ (C.executionCosts steps).2 ≤ n ⌈/⌉ C.lineWords + 1 := by
  have h := trace_oblivious_loads ((List.range' a n).map some) C input n
  simp only [List.length_map, List.length_range', le_refl, ↓reduceIte, List.map_map,
    Function.comp_def, Option.elim_some, Option.toList_some] at h
  refine ⟨_, h, ?_⟩
  rw [Config.executionCosts_snd, List.flatMap_map]
  simpa using C.cacheMisses_scan a n

-- An odd split along the columns, then a tie broken by a row split. Check the generated
-- addresses, the actual final RAM values and the different counts on two caches.
private meta def checkTranspose : IO Unit := do
  let one : Config := ⟨4, 4, by decide, by decide⟩
  let four : Config := ⟨16, 4, by decide, by decide⟩
  unless one.cacheMisses (List.range' 3 4) == 2 && one.cacheMisses (List.range' 4 4) == 1 do
    throw (IO.userError "A line-length scan can straddle a line boundary")
  unless transposeCopies 1 7 0 3 == [] && transposeCopies 1 7 3 0 == [] do
    throw (IO.userError "An empty rectangle should perform no copies")
  let ops := transposeCopies 1 7 2 3
  unless ops == [(1, 7), (4, 8), (2, 9), (3, 11), (5, 10), (6, 12)] do
    throw (IO.userError "Wrong order of reads and writes for a 2 by 3 matrix")
  let s := ramExecN (copyProgram ops) 12 (ramInit [6, 10, 20, 30, 40, 50, 60])
  unless (List.range' 7 6).map s.regs == [10, 40, 20, 50, 30, 60] do
    throw (IO.userError "Output does not contain the row-major transpose")
  unless one.transposeMisses 1 7 2 3 == 11 && four.transposeMisses 1 7 2 3 == 4 do
    throw (IO.userError "Miss counts should include stores and retain lines between calls")
  unless four.transposeMisses 1 10 1 9 == 5 && four.transposeMisses 1 10 9 1 == 5 do
    throw (IO.userError "Transposing one row or column still copies every word")

#eval checkTranspose

end Cslib.Algorithms.Lean.IdealCache.Tests
