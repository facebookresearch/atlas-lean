/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness

open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline
  IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PrecedenceUnitTaskTardinessInstance) :
    precedenceUnitTaskTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i := by
  simp [precedenceUnitTaskTardinessDec, bitDecode_bitEncode]

/-- Three unit tasks with deadlines `5`, `5`, `d`, tardiness bound `1`, and the chain
`0 < 1 < 2` (listed transitively) or no pairs. -/
private abbrev three (d : ℕ) (P : List (ℕ × ℕ)) : PrecedenceUnitTaskTardinessInstance :=
  (([(1, 1, 5), (1, 1, 5), (1, 1, d)], 1), P)

/-- The chain `0 < 1 < 2` with its transitive pair. -/
private abbrev chainPairs : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]

private theorem chain_wellFormed (d : ℕ) (hd : 0 < d) : WellFormed (three d chainPairs) := by
  refine ⟨⟨by simp [hd], Nat.one_pos⟩, by simp, by simp,
    { irrefl := fun a h => ?_, trans := fun a b c h1 h2 => ?_ }⟩
  · simp [Prec] at h; omega
  · simp [Prec] at h1 h2 ⊢; omega

/-- Run in chain order, the tasks complete at `1`, `2`, `3`, all by their deadline `5`. -/
private theorem chain_on_time : PrecedenceUnitTaskTardinessFeasible (three 5 chainPairs) :=
  ⟨![0, 1, 2], by unfold IsOneProcessorSchedule Function.Injective taskLength; decide,
    by unfold Prec taskLength; decide, by unfold taskLength deadline weight; decide⟩

/-- Task `2` comes last in the chain and completes at `3` or later, tardy by `2 > 1` against
its deadline `1`. -/
private theorem chain_tardy : ¬ PrecedenceUnitTaskTardinessFeasible (three 1 chainPairs) := by
  rintro ⟨σ, -, hp, hK⟩
  have h01 := hp ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec])
  have h12 := hp ⟨1, by decide⟩ ⟨2, by decide⟩ (by simp [Prec])
  change σ _ + 1 ≤ σ _ at h01 h12
  have hmem : (⟨2, by decide⟩ : Task (three 1 chainPairs).1) ∈ Finset.univ.filter
      (fun t => deadline (three 1 chainPairs).1 t < σ t + taskLength (three 1 chainPairs).1 t) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change 1 < σ _ + 1
    omega
  have := (Finset.single_le_sum (f := fun t => (σ t + taskLength (three 1 chainPairs).1 t -
    deadline (three 1 chainPairs).1 t) * weight (three 1 chainPairs).1 t)
    (fun _ _ => Nat.zero_le _) hmem).trans hK
  change (σ _ + 1 - 1) * 1 ≤ 1 at this
  omega

/-- Without precedence pairs, task `2` runs first and nothing is tardy. -/
example : PrecedenceUnitTaskTardinessFeasible (three 1 []) :=
  ⟨![1, 2, 0], by unfold IsOneProcessorSchedule Function.Injective taskLength; decide,
    by unfold Prec taskLength; decide, by unfold taskLength deadline weight; decide⟩

/-- The decision problem accepts the chain with deadlines `5`. -/
example : precedenceUnitTaskTardinessDec (bitEncode (three 5 chainPairs)) = true := by
  simp [precedenceUnitTaskTardinessDec, bitDecode_bitEncode, chain_wellFormed 5 (by decide),
    chain_on_time]

/-- It rejects the encoding of the well-formed chain whose last task is due at `1`. -/
example : WellFormed (three 1 chainPairs) ∧
    precedenceUnitTaskTardinessDec (bitEncode (three 1 chainPairs)) = false :=
  ⟨chain_wellFormed 1 (by decide), by
    simp [precedenceUnitTaskTardinessDec, bitDecode_bitEncode, chain_tardy]⟩

/-- Malformed: a task of weight `2`, or a pair naming a missing task; both feasible only through
the parent conditions. -/
example : ¬ WellFormed ((([(1, 2, 5)], 1), []) : PrecedenceUnitTaskTardinessInstance) ∧
    ¬ WellFormed ((([(1, 1, 5)], 1), [(0, 1)]) : PrecedenceUnitTaskTardinessInstance) :=
  ⟨fun h => absurd (h.2.1 (1, 2, 5) (by simp)).2 (by decide),
    fun h => absurd (h.2.2.1 (0, 1) (by simp)).2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceUnitTaskTardinessDec [true] = false := by
  have h : bitDecode (α := PrecedenceUnitTaskTardinessInstance) [true] = none := rfl
  simp [precedenceUnitTaskTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness
