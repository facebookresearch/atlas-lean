/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Prenex

open Cslib.GroupInterpretation.Prenex MathlibExt.GroupTheory.PrenexSentenceShared

example (G : Type) [Group G] (x : ℕ → G) : CNF.HoldsAt (disj [[]] []) x := by
  rw [holds_disj]
  simp [CNF.HoldsAt]

example (G : Type) [Group G] (x : ℕ → G) : ¬ Eval (neg ([false, true], [])) 3 x := by
  rw [eval_neg]
  simp [Eval, realizePrenex, CNF.HoldsAt]

example : Express (fun H _ (x : Unit → H) ↦ ∀ y, Commute (x ()) y) := by
  apply Express.all
  exact Express.comm (some ()) none

example : ∃ f : ℕ → PrenexSentence, Primrec f ∧ ∀ n (H : Type) [Group H],
    (f n).HoldsIn H ↔ ∀ v : Unit → H, Commute (v ()) (v ()) := by
  refine Cslib.GroupInterpretation.Prenex.compile () (fun _ _ _ _ x ↦ Commute x x)
    (fun _ _ _ _ _ ↦ False) (Express.comm none none) Express.falsum ?_
  intro n H _ v x
  simp [Commute.refl]
