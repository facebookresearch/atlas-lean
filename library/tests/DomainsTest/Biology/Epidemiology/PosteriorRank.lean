/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PosteriorRank

/-! # Evidence and posterior rankings in a one-outcome network -/

open Domains.Biology.Epidemiology.PosteriorRank

private noncomputable def model : Network Unit Unit Unit Bool where
  law := .single ()
  risk _ _ := true
  active _ _ := true
  response _ a s := s && a ()

private def record : Evidence Unit Bool := ⟨fun _ => some true, some⟩

example : fits model record () := by
  simp [fits, model, record]

example : ¬ fits model { record with symptoms := fun _ => some true } () := by
  intro h
  exact Bool.false_ne_true (h.2 false true rfl)

example : ¬ fits model { record with risks := fun _ => some false } () := by
  intro h
  exact Bool.false_ne_true (h.1 () false rfl).symm

example : posterior model ⟨fun _ => none, fun _ => none⟩ () = 1 := by
  simp [posterior, massOf, fits, model]

example : consistent model (posterior model) := onlyConsistency.1 _ _ _ _ model
