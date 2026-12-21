/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistoriesDefs
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SerializabilityOfDatabaseHistoriesInstance) :
    serializabilityOfDatabaseHistoriesDec (bitEncode i) = true ↔
      WellFormed i ∧ SerializabilityOfDatabaseHistoriesFeasible i := by
  simp [serializabilityOfDatabaseHistoriesDec, bitDecode_bitEncode]

/-- One variable, two transactions that each read and write it, in history `h`. -/
private abbrev twoRW (h : List (ℕ × Bool)) : SerializabilityOfDatabaseHistoriesInstance :=
  (1, [([0], [0]), ([0], [0])], h)

/-- The lost update `R₀ R₁ W₀ W₁`. -/
private abbrev lost : List (ℕ × Bool) := [(0, false), (1, false), (0, true), (1, true)]

/-- Transaction `n` writes every variable first and transaction `n + 1` reads them all last;
`augment` wraps the history between them. -/
example : readSet (twoRW lost) 3 = [0] ∧ writeSet (twoRW lost) 2 = [0] ∧
    writeSet (twoRW lost) 3 = [] ∧
    augment (twoRW lost) [] = [(2, false), (2, true), (3, false), (3, true)] := by
  decide

/-- In the lost update, transaction `1` reads the initial value and the final reader reads
transaction `1`'s write. -/
example : ReadsFrom (twoRW lost) lost 1 2 0 ∧ ReadsFrom (twoRW lost) lost 3 1 0 ∧
    ¬ ReadsFrom (twoRW lost) lost 3 0 0 := by
  unfold ReadsFrom; decide

/-- A single transaction reading and writing `x₀` is serial. -/
example : serializabilityOfDatabaseHistoriesDec (bitEncode ((1, [([0], [0])],
    [(0, false), (0, true)]) : SerializabilityOfDatabaseHistoriesInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed IsHistory numTxns; decide, [(0, false), (0, true)],
    by unfold IsHistory numTxns; decide, by unfold IsSerial numTxns; decide,
    fun _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

/-- In the lost update, only transactions `1`, `2` and `3` are live: nothing reads from
transaction `0`. -/
private theorem lost_live (t : ℕ) (h : Live (twoRW lost) lost t) : t ∈ [3, 1, 2] := by
  have step : ∀ j ∈ [3, 1, 2], ∀ x ∈ readSet (twoRW lost) j,
      ((((augment (twoRW lost) lost).take
          ((augment (twoRW lost) lost).idxOf (j, false))).reverse.find?
        fun o => o.2 && decide (x ∈ writeSet (twoRW lost) o.1)).map Prod.fst) ∈
        [some 3, some 1, some 2, none] := by
    decide
  induction h with
  | refl => decide
  | tail _ hr ih =>
    obtain ⟨x, hx, hf⟩ := hr
    have := step _ ih x hx
    rw [hf] at this
    simpa using this

/-- Each serial order changes who reads from whom: in `R₀ W₀ R₁ W₁` transaction `1` reads
transaction `0`'s write, and in `R₁ W₁ R₀ W₀` the final reader does, which makes transaction `0`
live. -/
private theorem lost_infeasible : ¬ SerializabilityOfDatabaseHistoriesFeasible (twoRW lost) := by
  rintro ⟨h', ⟨hnd, hlen, hlt, -⟩, hser, hlive, hrf⟩
  have hsub : h' ⊆ [(0, false), (0, true), (1, false), (1, true)] := fun o ho => by
    have := hlt o ho
    change o.1 < 2 at this
    obtain ⟨a, b⟩ := o
    simp only at this
    interval_cases a <;> cases b <;> simp
  have hperm : h' ∈ ([(0, false), (0, true), (1, false), (1, true)] :
      List (ℕ × Bool)).permutations' := List.mem_permutations'.mpr
    ((List.subperm_of_subset hnd hsub).perm_of_length_le (by rw [hlen]; rfl))
  have key : ∀ h ∈ ([(0, false), (0, true), (1, false), (1, true)] :
      List (ℕ × Bool)).permutations', IsSerial 2 h →
        h = [(0, false), (0, true), (1, false), (1, true)] ∨
          h = [(1, false), (1, true), (0, false), (0, true)] := by
    unfold IsSerial; decide
  rcases key h' hperm hser with rfl | rfl
  · have hl : Live (twoRW lost) lost 1 :=
      Relation.ReflTransGen.single ⟨0, by unfold ReadsFrom; decide⟩
    have := (hrf 1 2 0 hl).1 (by unfold ReadsFrom; decide)
    revert this; unfold ReadsFrom; decide
  · have hl : Live (twoRW lost) [(1, false), (1, true), (0, false), (0, true)] 0 :=
      Relation.ReflTransGen.single ⟨0, by unfold ReadsFrom; decide⟩
    have := lost_live 0 ((hlive 0).2 hl)
    simp at this

/-- The decision problem rejects the well-formed lost update. -/
example : WellFormed (twoRW lost) ∧
    serializabilityOfDatabaseHistoriesDec (bitEncode (twoRW lost)) = false :=
  ⟨by unfold WellFormed IsHistory numTxns; decide,
    by simp [serializabilityOfDatabaseHistoriesDec, bitDecode_bitEncode, lost_infeasible]⟩

/-- A history in which a transaction writes before it reads is malformed. -/
example : ¬ WellFormed ((1, [([0], [0])], [(0, true), (0, false)]) :
    SerializabilityOfDatabaseHistoriesInstance) := by
  unfold WellFormed IsHistory numTxns; decide

/-- With no transactions, the empty history is trivially serial, but there must be at least one
transaction. -/
example : SerializabilityOfDatabaseHistoriesFeasible ((1, [], []) :
      SerializabilityOfDatabaseHistoriesInstance) ∧
    ¬ WellFormed ((1, [], []) : SerializabilityOfDatabaseHistoriesInstance) :=
  ⟨⟨[], by unfold IsHistory numTxns; decide, by unfold IsSerial numTxns; decide,
    fun _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩, by unfold WellFormed IsHistory numTxns; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : serializabilityOfDatabaseHistoriesDec [true] = false := by
  have h : bitDecode (α := SerializabilityOfDatabaseHistoriesInstance) [true] = none := rfl
  simp [serializabilityOfDatabaseHistoriesDec, h]

end MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories
