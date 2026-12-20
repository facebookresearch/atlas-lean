/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SequencingToMinimizeMaximumCumulativeCostInstance) :
    sequencingToMinimizeMaximumCumulativeCostDec (bitEncode i) = true ↔
      WellFormed i ∧ SequencingToMinimizeMaximumCumulativeCostFeasible i := by
  simp [sequencingToMinimizeMaximumCumulativeCostDec, bitDecode_bitEncode]

/-- Costs `+2` and `-2`, the given pairs, and the bound `0`. -/
private abbrev pm (ps : List (ℕ × ℕ)) : SequencingToMinimizeMaximumCumulativeCostInstance :=
  ([(2, 0), (0, 2)], ps, (0, 0))

/-- Without pairs the order is free. -/
private theorem pm_nil_wellFormed : WellFormed (pm []) := by
  have h : (∀ a, ¬ Prec (pm []) a a) ∧
      ∀ a b c, Prec (pm []) a b → Prec (pm []) b c → Prec (pm []) a c := by
    unfold Prec; decide
  exact ⟨by decide, { irrefl := h.1, trans := h.2 }⟩

/-- The pair `(0, 1)` is a strict order. -/
private theorem pm_cons_wellFormed : WellFormed (pm [(0, 1)]) := by
  have h : (∀ a, ¬ Prec (pm [(0, 1)]) a a) ∧
      ∀ a b c, Prec (pm [(0, 1)]) a b → Prec (pm [(0, 1)]) b c → Prec (pm [(0, 1)]) a c := by
    unfold Prec; decide
  exact ⟨by decide, { irrefl := h.1, trans := h.2 }⟩

/-- Running the `-2` task first keeps the cumulative costs at `-2` and `0`. -/
private theorem pm_nil_feasible : SequencingToMinimizeMaximumCumulativeCostFeasible (pm []) :=
  ⟨![1, 0], by decide, by unfold Prec; decide, by unfold cost bound; decide⟩

/-- If task `0` (cost `+2`) must come first, its prefix already costs `2 > 0`. -/
private theorem pm_cons_infeasible :
    ¬ SequencingToMinimizeMaximumCumulativeCostFeasible (pm [(0, 1)]) := by
  rintro ⟨σ, -, hp, hs⟩
  have h01 := hp 0 1 (by unfold Prec; decide)
  have hset : (Finset.univ.filter fun t' => σ t' ≤ σ 0) = {0} := by
    ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases t' <;> simp
    omega
  have h := hs 0
  rw [hset, Finset.sum_singleton] at h
  revert h
  unfold cost bound
  decide

/-- The decision problem accepts the encoding of `pm []`. -/
example : sequencingToMinimizeMaximumCumulativeCostDec (bitEncode (pm [])) = true := by
  simp [sequencingToMinimizeMaximumCumulativeCostDec, bitDecode_bitEncode, pm_nil_wellFormed,
    pm_nil_feasible]

/-- It rejects the encoding of the well-formed instance `pm [(0, 1)]`. -/
example : WellFormed (pm [(0, 1)]) ∧
    sequencingToMinimizeMaximumCumulativeCostDec (bitEncode (pm [(0, 1)])) = false :=
  ⟨pm_cons_wellFormed, by
    simp [sequencingToMinimizeMaximumCumulativeCostDec, bitDecode_bitEncode,
      pm_cons_infeasible]⟩

/-- Malformed: a pair names task `5`, which does not exist; the precedence relation ignores it,
so the feasibility predicate alone accepts the instance. -/
example : SequencingToMinimizeMaximumCumulativeCostFeasible (pm [(0, 5)]) ∧
    ¬ WellFormed (pm [(0, 5)]) ∧
    sequencingToMinimizeMaximumCumulativeCostDec (bitEncode (pm [(0, 5)])) = false := by
  have hw : ¬ WellFormed (pm [(0, 5)]) := fun h => absurd (h.1 (0, 5) (by simp)).2 (by decide)
  refine ⟨⟨![1, 0], by decide, by unfold Prec; decide, by unfold cost bound; decide⟩, hw, ?_⟩
  simp [sequencingToMinimizeMaximumCumulativeCostDec, bitDecode_bitEncode, hw]

/-- Malformed: the cycle `0 < 1 < 0` is not a strict order. -/
example : ¬ WellFormed (pm [(0, 1), (1, 0)]) := by
  rintro ⟨-, h⟩
  have h01 : Prec (pm [(0, 1), (1, 0)]) 0 1 := by unfold Prec; decide
  have h10 : Prec (pm [(0, 1), (1, 0)]) 1 0 := by unfold Prec; decide
  exact h.irrefl 0 (h.trans _ _ _ h01 h10)

/-- The pair `(p, q)` stands for the cost `p - q`, which may be negative. -/
example : cost (pm []) 1 = -2 ∧ bound (([], [], (1, 4)) :
    SequencingToMinimizeMaximumCumulativeCostInstance) = -3 := by
  unfold cost bound; decide

/-- A negative bound: one task of cost `-1` meets the bound `-1`. -/
example : SequencingToMinimizeMaximumCumulativeCostFeasible ([(0, 1)], [], (0, 1)) :=
  ⟨fun _ => 0, by decide, by unfold Prec; decide, by unfold cost bound; decide⟩

/-- The order must be injective: both tasks at position `0` are rejected even though the cost
condition would then read `0 ≤ 0`. -/
example : ¬ Function.Injective (![0, 0] : Task (pm []) → ℕ) := by decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : sequencingToMinimizeMaximumCumulativeCostDec [true] = false := by
  have h : bitDecode (α := SequencingToMinimizeMaximumCumulativeCostInstance) [true] = none := rfl
  simp [sequencingToMinimizeMaximumCumulativeCostDec, h]

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost
