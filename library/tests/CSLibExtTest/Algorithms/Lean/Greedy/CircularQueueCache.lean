/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Greedy.CircularQueueCache
meta import CSLibExt.Algorithms.Lean.Greedy.CircularQueueCache
meta import CSLibExt.Algorithms.Lean.Greedy.IdealCache
meta import CSLibExt.Algorithms.Lean.Greedy.OfflineCaching

namespace Cslib.Algorithms.Lean.CircularQueueCacheTest

open CircularQueueCache

private def twoLines : IdealCache.Config := ⟨8, 4, by decide, by decide⟩
private def wrap : State 9 := ⟨8, 0⟩

-- Two cold misses on successive legal inserts, even though a line holds four words.
example : addresses 0 wrap [.enqueue, .enqueue] = some [8, 0] := by decide
example : twoLines.lineRequests [8, 0] = [2, 0] := by decide

-- The first dequeue of a full queue uses its head; an enqueue into the freed slot wraps back.
example : addresses 3 (⟨1, 2⟩ : State 2) [.dequeue, .enqueue] = some [4, 4] := by decide
example : addresses 0 (⟨0, 2⟩ : State 2) [.enqueue] = none := by decide
example : addresses 0 (⟨0, 0⟩ : State 2) [.dequeue] = none := by decide
example : addresses 0 wrap [.enqueue, .dequeue, .dequeue] = none := by decide
example : addresses 0 wrap [] = some [] := by decide

-- Reuse the actual optimal-replacement implementation for cold misses: no artificial
-- charge for switching between head and tail, even when the buffer is unaligned.
private meta def checkMisses (cache : IdealCache.Config) (start : State 9) : IO Unit := do
  let count (base : ℕ) (s : State 9) (ops : List Op) :=
    (addresses base s ops).map (IdealCache.Config.cacheMisses cache)
  unless count 0 start [.enqueue, .enqueue] == some 2 do
    throw (IO.userError "Expected consecutive cold misses when wrapping from 8 to 0")
  let xs := addresses 3 (⟨0, 0⟩ : State 5)
    [.enqueue, .enqueue, .enqueue, .enqueue, .enqueue, .dequeue, .dequeue, .dequeue,
     .dequeue, .dequeue, .enqueue, .enqueue]
  unless xs.map (IdealCache.Config.cacheMisses cache) == some 2 do
    throw (IO.userError "The five words at addresses 3 to 7 occupy only two lines")
  unless count 0 start [] == some 0 do
    throw (IO.userError "An empty trace fetches no cache line")

#eval checkMisses ⟨8, 4, by decide, by decide⟩ ⟨8, 0⟩

-- Theorem instantiation checks for `cacheMisses_amortized`:
-- existence of a uniform constant independent of cache size, line size, alignment, and trace.
example : ∃ K : ℕ, ∀ (cache : IdealCache.Config),
    2 ≤ cache.lineCapacity → ∀ (base slots : ℕ) (start : State slots) (ops : List Op)
    (xs : List ℕ), addresses base start ops = some xs →
      cache.cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords) :=
  cacheMisses_amortized

-- Degenerate case: empty operation list incurs 0 misses, bounded by K * 1.
example :
    ∃ K : ℕ, ∀ (cache : IdealCache.Config), 2 ≤ cache.lineCapacity →
      ∀ (base slots : ℕ) (start : State slots),
        addresses base start [] = some [] → cache.cacheMisses [] ≤ K := by
  obtain ⟨K, hK⟩ := cacheMisses_amortized
  exact ⟨K, fun cache hcap base slots start h => by
    simpa using hK cache hcap base slots start [] [] h⟩

-- Small-buffer boundary: `slots ≤ lineWords` with unaligned base spanning two lines.
example :
    ∃ K : ℕ,
      let cache : IdealCache.Config := ⟨8, 4, by decide, by decide⟩
      let ops : List Op := [.enqueue, .enqueue, .dequeue, .dequeue, .enqueue, .enqueue]
      ∀ xs, addresses 3 (⟨0, 0⟩ : State 4) ops = some xs →
        cache.cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords) := by
  obtain ⟨K, hK⟩ := cacheMisses_amortized
  exact ⟨K, fun xs h => hK ⟨8, 4, by decide, by decide⟩ (by decide) 3 4 ⟨0, 0⟩ _ xs h⟩

example :
    addresses 3 (⟨0, 0⟩ : State 4)
      [.enqueue, .enqueue, .dequeue, .dequeue, .enqueue, .enqueue] =
      some [3, 4, 3, 4, 5, 6] := by decide

-- Boundary regressions: small unaligned buffer, large-buffer wraparound (`lineWords < slots`),
-- and single-word lines (`lineWords = 1`) at minimum capacity (`lineCapacity = 2`).
private meta def checkAmortized (cache : IdealCache.Config) : IO Unit := do
  let smallOps : List Op := [.enqueue, .enqueue, .dequeue, .dequeue, .enqueue, .enqueue]
  let smallExpected : List ℕ := [3, 4, 3, 4, 5, 6]
  match addresses 3 (⟨0, 0⟩ : State 4) smallOps with
  | none => throw (IO.userError "Expected legal small-buffer trace")
  | some xs =>
    unless xs == smallExpected do
      throw (IO.userError s!"Unexpected small-buffer trace {xs}")
    let m := cache.cacheMisses xs
    let bound := 8 * (1 + smallOps.length / cache.lineWords)
    unless m == 2 do
      throw (IO.userError s!"Expected 2 small-buffer misses, got {m}")
    unless m ≤ bound do
      throw (IO.userError s!"Small-buffer misses {m} exceeded amortized bound {bound}")
  let ops : List Op :=
    [.enqueue, .enqueue, .enqueue, .enqueue, .enqueue, .enqueue,
     .dequeue, .dequeue, .dequeue, .dequeue,
     .enqueue, .enqueue, .enqueue, .enqueue,
     .dequeue, .dequeue, .dequeue, .dequeue]
  match addresses 3 (⟨8, 0⟩ : State 10) ops with
  | none => throw (IO.userError "Expected legal wraparound trace")
  | some xs =>
    let m := cache.cacheMisses xs
    let bound := 8 * (1 + ops.length / cache.lineWords)
    unless m == 7 do
      throw (IO.userError s!"Expected 7 wraparound misses, got {m}")
    unless m ≤ bound do
      throw (IO.userError s!"Misses {m} exceeded amortized bound {bound}")
  -- Single-word lines (`lineWords = 1`), minimum capacity (`lineCapacity = 2`).
  let oneWord : IdealCache.Config := ⟨2, 1, by decide, by decide⟩
  match addresses 0 (⟨0, 0⟩ : State 6) ops with
  | none => throw (IO.userError "Expected legal trace with 1-word lines")
  | some xs =>
    let m := oneWord.cacheMisses xs
    let bound := 8 * (1 + ops.length / oneWord.lineWords)
    unless m == 15 do
      throw (IO.userError s!"Expected 15 1-word misses, got {m}")
    unless m ≤ bound do
      throw (IO.userError s!"1-word misses {m} exceeded amortized bound {bound}")

#eval checkAmortized ⟨8, 4, by decide, by decide⟩

end Cslib.Algorithms.Lean.CircularQueueCacheTest
