/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.CacheObliviousDistributionSort

/-!
# Distribution sort observations on natural-number RAM inputs

Check square and nonsquare partitions, ties in an overflowing bucket, disjoint live ranges,
and a transfer and a base-case call in concrete executions.
-/

namespace Cslib.Algorithms.Lean.IdealCache.DistributionSort.Tests

open Cslib.Decidability

example : SquarePartition ⟨7, [9, 8, 7, 6]⟩ [⟨7, [9, 8]⟩, ⟨9, [7, 6]⟩] := by
  have h : Nat.sqrt 4 = 2 := Nat.sqrt_eq' 2
  simp [SquarePartition, Block.addresses, MathlibExt.Data.Nat.ceilSqrt, h]
  decide

example : SquarePartition ⟨7, [9, 8, 7, 6, 5]⟩ [⟨7, [9, 8]⟩, ⟨9, [7, 6, 5]⟩] := by
  have h : Nat.sqrt 5 = 2 := (Nat.eq_sqrt'.2 (by decide : 2 ^ 2 ≤ 5 ∧ 5 < (2 + 1) ^ 2)).symm
  simp [SquarePartition, Block.addresses, MathlibExt.Data.Nat.ceilSqrt, h]
  decide

-- Correct keys and lengths cannot hide an overlap.
example : ¬ SquarePartition ⟨7, [9, 8, 8, 6]⟩ [⟨7, [9, 8]⟩, ⟨8, [8, 6]⟩] := by
  intro h
  exact (by decide : List.range' 7 2 ++ List.range' 8 2 ≠ List.range' 7 4) h.1

example (s : RAMState) : ¬ Layout s [⟨2, [4, 5]⟩, ⟨3, [5]⟩] := by
  intro h
  exact (by decide : ¬ [2, 3, 3].Nodup) h.1

example : OrderedBuckets 3 [⟨1, [2, 0]⟩, ⟨9, [3, 2, 2]⟩] := by
  simp [OrderedBuckets]

example : ¬ OrderedBuckets 3 [⟨1, [3, 0]⟩, ⟨9, [2, 4]⟩] := by
  simp [OrderedBuckets]

-- Filling the last slot does not split. The next key forces a split, and ties may straddle it.
example : AfterInsert 4 ⟨8, [3, 2, 1, 2]⟩ [] [⟨8, [3, 2, 1, 2]⟩] := by
  simp [AfterInsert]

example : AfterInsert 4 ⟨8, [3, 2, 1, 2, 2]⟩ [(.median, {ramInit [] with acc := 2})]
    [⟨8, [2, 1]⟩, ⟨20, [3, 2, 2]⟩] := by
  rw [AfterInsert, ite_eq_right (by decide)]
  refine ⟨rfl, _, _, _, rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · decide
  all_goals simp

-- Even a correct partition is rejected when the accumulator does not report its median.
example : ¬ AfterInsert 2 ⟨8, [3, 1, 2]⟩ [(.median, ramInit [])]
    [⟨8, [1]⟩, ⟨20, [2, 3]⟩] := by
  simp [AfterInsert, ramInit]

private def transfer : List RAMInstr := [.load (.ind 1), .store (.ind 2), .halt]

private def transfers : ℕ → Option Mark
  | 0 => some .readKey
  | 1 => some .writeKey
  | 2 => some .done
  | _ => none

-- In the length-prefixed input, words 1 and 2 point to the key and the free bucket slot.
example : Distribute transfer 4 [⟨3, [7]⟩] [⟨4, []⟩]
    (observations transfer transfers [3, 4, 7] 3) [⟨4, []⟩] [⟨4, [7]⟩] := by
  let s := ramInit [3, 3, 4, 7]
  let t := ramStep transfer s
  let u := ramStep transfer t
  apply Distribute.transfer (rs := []) (rt := []) (bs := []) (bt := []) (s := s) (t := t)
    (u := u) (b := ⟨4, []⟩) (src := 3) (xs := []) (x := 7) (events := []) (new := [⟨4, [7]⟩])
  · refine ⟨?_, ?_, by decide, 1, 2, rfl, rfl, rfl, rfl, rfl⟩ <;>
      simp [Layout, Block.addresses, s, t, transfer, ramStep, ramInit]
  · simp [AfterInsert]
  · simp [Layout, Block.addresses, s, t, u, transfer, ramStep, ramInit,
      ramResolve, ramDestIndex]
  · simp [OrderedBuckets]

-- Even if memory already contains the desired output, a missing call cannot witness a sort.
example (p : List RAMInstr) (cutoff : ℕ) (a : Block) : ¬ SortCall p cutoff a [] := by
  intro h
  cases h

private def singleton : List RAMInstr := [.load (.imm 1), .jump 2, .halt]

private def calls : ℕ → Option Mark
  | 1 => some .enter
  | 2 => some .leave
  | _ => none

-- Setup is unlabelled, but moving the entry point before it would give the wrong pointer.
example (x : ℕ) : SortCall singleton 4 ⟨1, [x]⟩ (observations singleton calls [x] 3) := by
  let s := ramInit [1, x]
  apply SortCall.small (s := ramStep singleton s) (t := ramExecN singleton 2 s)
  · simp
  · rfl
  · simp [Layout, Block.addresses, s, singleton, ramStep, ramInit]
  · simp [Layout, Block.addresses, Block.sorted, ramExecN, Function.iterate_succ_apply', s,
      singleton, ramStep, ramInit]

end Cslib.Algorithms.Lean.IdealCache.DistributionSort.Tests
