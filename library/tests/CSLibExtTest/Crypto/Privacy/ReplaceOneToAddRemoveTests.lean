/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Privacy.ReplaceOneToAddRemove
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the conversion from replace-one to add/remove privacy

Check add/remove neighbours on concrete padded databases: removing a record and filling the empty
slot again are add/remove steps, while replacing a record by another is a step of neighbouring row
databases but no add/remove step. No padded database is its own add/remove neighbour, the relation
is symmetric, and with no slots there are no add/remove neighbours although equal databases are
neighbouring row databases. A client applies the conversion to the removal of one record.
-/

open Cslib.Crypto.Privacy MeasureTheory
open scoped ENNReal

private def fullRows : Fin 3 → Option Bool := ![some true, some false, some true]
private def removedRows : Fin 3 → Option Bool := ![some true, none, some true]
private def replacedRows : Fin 3 → Option Bool := ![some true, some true, some true]

-- Removing the middle record, and adding it back, are add/remove steps.
example : addRemoveAdj fullRows removedRows ∧ addRemoveAdj removedRows fullRows :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩

-- Replacing the middle record by another is a step of neighbouring row databases, but no
-- add/remove step: no slot holds the null record.
example : hammingAdj fullRows replacedRows ∧ ¬ addRemoveAdj fullRows replacedRows := by
  refine ⟨Or.inr ⟨1, by decide⟩, ?_⟩
  unfold addRemoveAdj
  decide

-- Two databases that differ in two slots are not add/remove neighbours, even when both changed
-- slots hold the null record on one side.
example :
    ¬ addRemoveAdj (![some true, none] : Fin 2 → Option Bool) ![none, some false] := by
  unfold addRemoveAdj
  decide

-- No padded database is its own add/remove neighbour.
example {U : Type*} {n : ℕ} (S : Fin n → Option U) : ¬ addRemoveAdj S S :=
  fun ⟨_, hne, _⟩ ↦ hne rfl

-- Add/remove adjacency is symmetric.
example {U : Type*} {n : ℕ} {S S' : Fin n → Option U} (h : addRemoveAdj S S') :
    addRemoveAdj S' S :=
  let ⟨i, hne, hnull, hrest⟩ := h
  ⟨i, hne.symm, hnull.symm, fun j hj ↦ (hrest j hj).symm⟩

-- With no slots there are no add/remove neighbours, while equal databases are neighbouring row
-- databases.
example {U : Type*} (S S' : Fin 0 → Option U) : ¬ addRemoveAdj S S' ∧ hammingAdj S S' :=
  ⟨fun ⟨i, _⟩ ↦ i.elim0, Or.inl (funext fun i ↦ i.elim0)⟩

-- A mechanism that is `(ε, δ)`-private for neighbouring row databases bounds the removal of the
-- middle record with the same `ε` and `δ`.
example {Ω : Type*} [MeasurableSpace Ω] {M : (Fin 3 → Option Bool) → Measure Ω} {ε : ℝ}
    {δ : ℝ≥0∞} (h : DifferentiallyPrivate hammingAdj M ε δ) {A : Set Ω} (hA : MeasurableSet A) :
    M fullRows A ≤ ENNReal.ofReal (Real.exp ε) * M removedRows A + δ :=
  h.replace_one_to_add_remove (show addRemoveAdj fullRows removedRows from ⟨1, by decide⟩) A hA
