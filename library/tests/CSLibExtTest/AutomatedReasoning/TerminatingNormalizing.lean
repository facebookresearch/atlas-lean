/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.TerminatingNormalizing

/-! # Tests for termination and normalization -/

open Relation MathlibExt.Logic.TerminatingNormalizingWanted

example : Normalizing (fun a b : ℕ => b < a) :=
  (terminating_implies_normalizing ℕ (fun a b => b < a)).1 Nat.lt_wfRel.wf

example : ¬ ∀ r : Bool → Bool → Prop, Normalizing r → Terminating r := by
  intro h
  let r : Bool → Bool → Prop := fun x _ => x = false
  obtain ⟨hn, ht⟩ := (terminating_implies_normalizing Bool r).2
  exact ht (h r hn)
