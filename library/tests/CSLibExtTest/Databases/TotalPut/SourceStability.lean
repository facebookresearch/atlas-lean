/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TotalPut.SourceStability

open Bidirectional.TotalPut

-- Overwriting has a different fixing view for each Boolean source.
example : SourceStability (fun _ v : Bool ↦ v) ∧ ¬ ∃ v : Bool, ∀ s : Bool, v = s := by
  refine ⟨(sourceStability_iff _).mpr (fun s ↦ ⟨s, rfl⟩), ?_⟩
  rintro ⟨v, h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

-- Ignoring the view allows both choices.
example : SourceStability (fun s _ : Bool ↦ s) := fun _ ↦ ⟨false, rfl⟩

-- Negation reaches both sources but never fixes its input.
example : ¬ SourceStability (fun (s : Bool) (_ : Unit) ↦ !s) := by
  intro h
  obtain ⟨_, he⟩ := (sourceStability_iff _).mp h true
  exact Bool.false_ne_true he

example (p : Unit → Empty → Unit) : ¬ SourceStability p := by
  intro h
  obtain ⟨v, _⟩ := h ()
  exact v.elim
