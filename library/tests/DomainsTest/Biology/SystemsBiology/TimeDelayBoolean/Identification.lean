/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.TimeDelayBoolean.Identification

/-! # Tests of time-delay relations and compatibility -/

open Domains.Biology.SystemsBiology.TimeDelayBoolean

-- An active input permits delay, but the complementary pair forces activation.
example : prerequisite true true false ∧ ¬prerequisite false false false := by
  exact ⟨(prerequisite_outputs true false).2.1, fun h =>
    Bool.false_ne_true ((complementary_iff true false).mp ⟨by simp [prerequisite], h⟩)⟩

-- An all-off sample is consistent with the ordinary positive disjunction.
example : ∀ k : Fin 1, basic ![false, false, true] ((fun _ => fun _ => false) k) := by
  apply (consistent_iff _ _).mpr
  decide

example : Fintype.card (Hypothesis 3) = 72 := by rw [card_hypothesis]; decide

-- A score tying the threshold is not retained.
example {n : ℕ} (p : ℝ) : compatible (n := n) (fun _ => p) p := by
  intro x
  exact ⟨x, fun _ hp => (lt_irrefl _ hp).elim⟩

-- Once every clause is retained, even the all-off input has no possible next profile.
example {p t : ℝ} (h : p < t) : ¬compatible (n := 2) (fun _ => p) t := by
  intro hc
  obtain ⟨z, hz⟩ := hc (fun _ => false)
  have bad := hz (0, ⟨Finset.univ, by simp⟩, ![false, false, z 0]) h
  simp [basic, prerequisite, triple] at bad
