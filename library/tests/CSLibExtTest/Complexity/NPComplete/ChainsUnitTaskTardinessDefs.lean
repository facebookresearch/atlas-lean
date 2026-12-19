/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainsUnitTaskTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness

open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec
  PrecedenceUnitTaskTardinessFeasible)
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline
  IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Three unit tasks of weight `1` with due dates `d₀, d₁, d₂`, the chain `0 → 1 → 2` (with its
implied pair `0 → 2`), and bound `K`. -/
private abbrev chain (d₀ d₁ d₂ K : ℕ) : PrecedenceUnitTaskTardinessInstance :=
  (([(1, 1, d₀), (1, 1, d₁), (1, 1, d₂)], K), [(0, 1), (1, 2), (0, 2)])

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : PrecedenceUnitTaskTardinessInstance) :
    chainsUnitTaskTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i := by
  simp [chainsUnitTaskTardinessDec, bitDecode_bitEncode]

/-- The two chain instances used below are well formed. -/
private theorem chain_wellFormed (i : PrecedenceUnitTaskTardinessInstance)
    (hi : i = chain 1 2 3 1 ∨ i = chain 1 1 1 2) : WellFormed i := by
  rcases hi with rfl | rfl <;>
  · refine ⟨⟨by unfold SequencingToMinimizeWeightedTardiness.WellFormed; decide, by decide,
      by decide, { irrefl := ?_, trans := ?_ }⟩, ?_, ?_⟩
    · unfold Prec; decide
    · unfold Prec; decide
    · unfold ImmediatePredecessor Prec; decide
    · unfold ImmediatePredecessor Prec; decide

/-- Tasks at times `0`, `1`, `2` meet the due dates `1`, `2`, `3`. -/
private theorem chain_feasible : PrecedenceUnitTaskTardinessFeasible (chain 1 2 3 1) :=
  ⟨fun t => t.1, by unfold IsOneProcessorSchedule; decide, by unfold Prec; decide, by decide⟩

/-- With all due dates `1`, task `1` starts at `1` or later and task `2` at `2` or later, so the
total tardiness is at least `1 + 2 = 3`. -/
private theorem chain_infeasible : ¬ PrecedenceUnitTaskTardinessFeasible (chain 1 1 1 2) := by
  rintro ⟨σ, -, hprec, hsum⟩
  have h01 := hprec 0 1 (by unfold Prec; decide)
  have h12 := hprec 1 2 (by unfold Prec; decide)
  change σ 0 + 1 ≤ σ 1 at h01
  change σ 1 + 1 ≤ σ 2 at h12
  have hsub : ({1, 2} : Finset (Task (chain 1 1 1 2).1)) ⊆ Finset.univ.filter fun t =>
      deadline (chain 1 1 1 2).1 t < σ t + taskLength (chain 1 1 1 2).1 t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl
    · change 1 < σ 1 + 1; omega
    · change 1 < σ 2 + 1; omega
  have := Finset.sum_le_sum_of_subset (f := fun t =>
    (σ t + taskLength (chain 1 1 1 2).1 t - deadline (chain 1 1 1 2).1 t) *
      weight (chain 1 1 1 2).1 t) hsub
  rw [Finset.sum_pair (by decide)] at this
  change (σ 1 + 1 - 1) * 1 + (σ 2 + 1 - 1) * 1 ≤ _ at this
  change _ ≤ 2 at hsum
  omega

/-- Tardiness truncates at zero: an early task contributes nothing. -/
example : PrecedenceUnitTaskTardinessFeasible (([(1, 1, 5)], 1), []) :=
  ⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by unfold Prec; decide, by decide⟩

/-- The decision problem accepts the encoding of the chain with due dates `1, 2, 3`. -/
example : chainsUnitTaskTardinessDec (bitEncode (chain 1 2 3 1)) = true := by
  simp [chainsUnitTaskTardinessDec, bitDecode_bitEncode, chain_wellFormed _ (.inl rfl),
    chain_feasible]

/-- It rejects the encoding of the well-formed chain with all due dates `1` and bound `2`. -/
example : WellFormed (chain 1 1 1 2) ∧
    chainsUnitTaskTardinessDec (bitEncode (chain 1 1 1 2)) = false :=
  ⟨chain_wellFormed _ (.inr rfl), by
    simp [chainsUnitTaskTardinessDec, bitDecode_bitEncode, chain_infeasible]⟩

/-- Malformed but feasible: a job with two immediate successors is a strict order but not a
chain; the decision problem rejects it only through `WellFormed`. -/
example : PrecedenceUnitTaskTardinessFeasible
      (([(1, 1, 1), (1, 1, 2), (1, 1, 3)], 1), [(0, 1), (0, 2)]) ∧
    chainsUnitTaskTardinessDec (bitEncode
      ((([(1, 1, 1), (1, 1, 2), (1, 1, 3)], 1), [(0, 1), (0, 2)]) :
        PrecedenceUnitTaskTardinessInstance)) = false := by
  have hw : ¬ WellFormed ((([(1, 1, 1), (1, 1, 2), (1, 1, 3)], 1), [(0, 1), (0, 2)]) :
      PrecedenceUnitTaskTardinessInstance) := by
    intro h
    exact absurd (h.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      (by unfold ImmediatePredecessor Prec; decide)
      (by unfold ImmediatePredecessor Prec; decide)) (by decide)
  refine ⟨⟨fun t => t.1, by unfold IsOneProcessorSchedule; decide, by unfold Prec; decide,
    by decide⟩, ?_⟩
  simp [chainsUnitTaskTardinessDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `2`, or a task of weight `2`. -/
example : ¬ WellFormed ((([(2, 1, 1)], 1), []) : PrecedenceUnitTaskTardinessInstance) ∧
    ¬ WellFormed ((([(1, 2, 1)], 1), []) : PrecedenceUnitTaskTardinessInstance) :=
  ⟨fun h => absurd (h.1.2.1 (2, 1, 1) (by decide)).1 (by decide),
    fun h => absurd (h.1.2.1 (1, 2, 1) (by decide)).2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : chainsUnitTaskTardinessDec [true] = false := by
  have h : bitDecode (α := PrecedenceUnitTaskTardinessInstance) [true] = none := rfl
  simp [chainsUnitTaskTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness
