/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Algorithms.Lean.DataStructures.WeightedDominanceRangeCounting
import CSLibExt.Algorithms.Lean.DataStructures.AmortizedCellProbe

namespace Cslib.Algorithms.Lean.CellProbe.WeightedDominanceRangeCountingTest

open Cslib.Algorithms.Lean.CellProbe

-- The empty multiset answers every query with `0`.
example (n b : ℕ) (q : Fin n × Fin n) : dominanceSum n b 0 q = 0 := rfl

-- A point dominated by the query contributes its weight; a point outside the query's quadrant
-- (larger first coordinate) does not.
example : dominanceSum 3 3 {((0, 1), 5), ((2, 0), 6)} (1, 1) = 5 := by
  decide

-- A point on the boundary of the quadrant (equal coordinates) is dominated.
example : dominanceSum 3 3 {((1, 1), 7)} (1, 1) = 7 := by
  decide

-- A weighted point inserted twice is counted twice.
example : dominanceSum 2 2 {((0, 0), 3), ((0, 0), 3)} (1, 1) = 6 := by
  decide

-- The problem's logical state after a sequence of operations is the multiset of the inserted
-- weighted points: here two insertions around a query, with the `4 lg n`-bit weights of the
-- source's proof, read as `4 * Nat.log 2 n`.
example (n : ℕ) (u v : (Fin n × Fin n) × Fin (2 ^ (4 * Nat.log 2 n))) (q : Fin n × Fin n) :
    logicalState (0 : Multiset ((Fin n × Fin n) × Fin (2 ^ (4 * Nat.log 2 n))))
      (fun S u => u ::ₘ S) [Sum.inl u, Sum.inr q, Sum.inl v] = {v, u} := rfl

-- A structure of the cell-probe framework for the problem's data, whose costs and answers are
-- right for every sequence of operations, is in particular a structure for the problem, which
-- asks this only for the sequences with at most `n` insertions.
example (b cells width : ℕ → ℕ) (t_u t_q : ℕ → NNReal) (lasVegas : Bool)
    (x : amortizedCellProbeStructure (fun n => Multiset ((Fin n × Fin n) × Fin (2 ^ b n)))
      (fun n => (Fin n × Fin n) × Fin (2 ^ b n)) (fun n => Fin n × Fin n) (fun _ => ℕ)
      (fun _ => 0) (fun _ S u => u ::ₘ S) (fun n S q => dominanceSum n (b n) S q) cells width
      t_u t_q lasVegas) :
    weightedDominanceRangeCounting b cells width t_u t_q lasVegas :=
  ⟨x.1, fun n ops _ => x.2.1 n ops, by
    cases lasVegas
    · obtain ⟨c, hc, n₀, hn₀, h⟩ := x.2.2
      exact ⟨c, hc, n₀, hn₀, fun n hn ops _ q => h n hn ops q⟩
    · exact fun n ops _ q => x.2.2 n ops q⟩

-- The bound `n` itself is allowed: a Las Vegas structure still answers right after exactly `n`
-- insertions.
example (b cells width : ℕ → ℕ) (t_u t_q : ℕ → NNReal)
    (x : weightedDominanceRangeCounting b cells width t_u t_q true) (n : ℕ)
    (us : List ((Fin n × Fin n) × Fin (2 ^ b n))) (h : us.length = n) (q : Fin n × Fin n) :
    let ops : List (_ ⊕ (Fin n × Fin n)) := us.map Sum.inl
    ∀ r ∈ (runOperations (x.1 n) (ops ++ [Sum.inr q])).support,
      r.2.2 = some (dominanceSum n (b n) (logicalState 0 (fun S u => u ::ₘ S) ops) q) :=
  x.2.2 n _ (by simp [List.countP_map, Function.comp_def, h]) q

end Cslib.Algorithms.Lean.CellProbe.WeightedDominanceRangeCountingTest
