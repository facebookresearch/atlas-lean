/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.DynamicProgramming.MatrixChain.Internal.Optimality

/-!
# Matrix-chain reconstruction internals

Stored splits reconstruct a valid optimum and charge one event per tree node.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MatrixChain

open Cslib.Algorithms.Lean

namespace Internal

abbrev reconstruct? {n : Nat} (table : Table n) :
    (fuel : Nat) → (i j : Fin n) → i.val ≤ j.val →
      TimeM Cost (Option (Parenthesization n)) :=
  matrixChainOrderRaw.reconstruct? tableGet table

/-- Suppose the table is correct for the dimensions $p_0, \dots, p_n$ on all intervals of length at
most $M$: each has a cell storing its least cost, a parenthesization attaining it and, unless the
interval is a single matrix, the first split attaining it, and the cells of the two parts of that
split combine to this cost and parenthesization. Let $i \le j$, let the length $\ell = j - i + 1$ of
$[i, j]$ be at most $M$ and at most the fuel, and let its cell store the cost $m$. Then
reconstruction from $[i, j]$ returns a parenthesization of the matrices $i, \dots, j$, in order, of
cost $m$, and charges no candidate evaluation and $2\ell - 1$ reconstruction nodes. -/
private theorem reconstruct_spec {n : Nat} (dimensions : Vector Nat (n + 1))
    (table : Table n) (maxLength : Nat)
    (hTable : TableCorrectThrough dimensions table maxLength)
    (fuel : Nat) (i j : Fin n) (hij : i.val ≤ j.val)
    (hFuel : intervalLength i j ≤ fuel) (hLength : intervalLength i j ≤ maxLength)
    (cell : Cell n) (hGet : tableGet table i j = some cell) :
    (∃ tree, (reconstruct? table fuel i j hij).ret = some tree ∧
      IsInterval i.val (intervalLength i j) tree ∧
      scalarMultiplicationCost dimensions tree = cell.cost) ∧
    (reconstruct? table fuel i j hij).time = ⟨0, 2 * intervalLength i j - 1⟩ := by
  induction fuel generalizing i j cell with
  | zero => exact (Nat.not_succ_le_zero _ hFuel).elim
  | succ fuel ih =>
      obtain ⟨known, hKnownGet, hOptimal, hSplit, -⟩ := hTable i j hij hLength
      obtain rfl : known = cell := Option.some.inj (hKnownGet.symm.trans hGet)
      by_cases hEq : i = j
      · subst j
        have hIntervalOne : intervalLength i i = 1 := by simp [intervalLength]
        have hLeafInterval : IsInterval i.val (intervalLength i i) (.matrix i) := by
          simpa only [hIntervalOne] using IsInterval.matrix i
        have hCostZero := Nat.eq_zero_of_le_zero (hOptimal.2.2 (.matrix i) hLeafInterval)
        refine ⟨⟨.matrix i, ?_, hLeafInterval, hCostZero.symm⟩, ?_⟩
        · simp [reconstruct?, matrixChainOrderRaw.reconstruct?]
        · simp [reconstruct?, matrixChainOrderRaw.reconstruct?, hIntervalOne]
          rfl
      · obtain hDiagonal | ⟨k, next, left, right, hik, hkj, hCellSplit, hNext, hLeftGet,
          hRightGet, hCellCost, -⟩ := hSplit
        · exact (hEq hDiagonal.1).elim
        obtain rfl : next = ⟨k.val + 1, Nat.lt_of_le_of_lt hkj j.isLt⟩ := Fin.ext hNext
        have hLengthSum : intervalLength i k + intervalLength ⟨k.val + 1, by omega⟩ j =
            intervalLength i j := by
          simp only [intervalLength]
          omega
        have hLeftPos : 0 < intervalLength i k := Nat.succ_pos _
        have hRightPos : 0 < intervalLength ⟨k.val + 1, by omega⟩ j := Nat.succ_pos _
        obtain ⟨⟨leftTree, hLeftRet, hLeftInterval, hLeftCost⟩, hLeftTime⟩ :=
          ih i k hik (by omega) (by omega) left hLeftGet
        obtain ⟨⟨rightTree, hRightRet, hRightInterval, hRightCost⟩, hRightTime⟩ :=
          ih ⟨k.val + 1, by omega⟩ j hkj (by omega) (by omega) right hRightGet
        have hCellSplitRaw : known.2.1 = some k := hCellSplit
        have hSplitRaw : i ≤ k ∧ k < j := ⟨hik, hkj⟩
        refine ⟨⟨.multiply leftTree rightTree, ?_,
          combine_interval hik hkj hNext hLeftInterval hRightInterval, ?_⟩, ?_⟩
        · simp [reconstruct?, matrixChainOrderRaw.reconstruct?, hEq, hGet, hCellSplitRaw,
            hSplitRaw, hLeftRet, hRightRet]
        · rw [hCellCost]
          exact combine_cost_eq dimensions hik hkj hNext hLeftInterval hRightInterval
            hLeftCost hRightCost
        · simp only [reconstruct?, matrixChainOrderRaw.reconstruct?, hEq, ↓reduceIte, hGet,
            hCellSplitRaw, Fin.val_fin_le, Fin.val_fin_lt, hSplitRaw, and_self, ↓reduceDIte,
            TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hLeftTime, hRightTime]
          exact congrArg (Cost.mk 0) (show 1 + (2 * intervalLength i k - 1 +
            (2 * intervalLength ⟨k.val + 1, _⟩ j - 1 + 0)) = _ by omega)

theorem reconstruct_correct {n : Nat} (dimensions : Vector Nat (n + 1))
    (table : Table n) (maxLength : Nat)
    (hTable : TableCorrectThrough dimensions table maxLength)
    (fuel : Nat) (i j : Fin n) (hij : i.val ≤ j.val)
    (hFuel : intervalLength i j ≤ fuel) (hLength : intervalLength i j ≤ maxLength)
    (cell : Cell n) (hGet : tableGet table i j = some cell) :
    ∃ tree, (reconstruct? table fuel i j hij).ret = some tree ∧
      IsInterval i.val (intervalLength i j) tree ∧
      scalarMultiplicationCost dimensions tree = cell.cost :=
  (reconstruct_spec dimensions table maxLength hTable fuel i j hij hFuel hLength cell hGet).1

theorem reconstruct_time {n : Nat} (dimensions : Vector Nat (n + 1))
    (table : Table n) (maxLength : Nat)
    (hTable : TableCorrectThrough dimensions table maxLength)
    (fuel : Nat) (i j : Fin n) (hij : i.val ≤ j.val)
    (hFuel : intervalLength i j ≤ fuel) (hLength : intervalLength i j ≤ maxLength)
    (cell : Cell n) (hGet : tableGet table i j = some cell) :
    (reconstruct? table fuel i j hij).time.candidateEvaluations = 0 ∧
      (reconstruct? table fuel i j hij).time.reconstructionNodes =
        2 * intervalLength i j - 1 := by
  simp [(reconstruct_spec dimensions table maxLength hTable fuel i j hij hFuel hLength cell
    hGet).2]

end Internal

end Cslib.Algorithms.Lean.MatrixChain
