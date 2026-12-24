/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.DeepInference

open Cslib.Logic.PL.DeepInference Formula

example : Analytic ks ∧ Analytic ksg ∧ ¬Analytic sks ∧ ¬Analytic sksg := by
  simp [analytic_iff, sks_def, ks_def, sksg_def, ksg_def]

example : Rule.medial ∈ sks ∧ Rule.medial ∉ sksg ∧ Rule.iDown ∉ sks := by
  simp [sks_def, ks_def, sksg_def, ksg_def]

example : (conj (var 1 false) (atom 1 true)).dual = disj (var 1 true) (atom 1 false) := by
  simp

-- The two occurrences of a renamed atom remain complementary under two connectives.
example (P Q : Formula) : Step sks (conj P (disj top Q))
    (conj P (disj (disj (atom 7 false) (atom 7 true)) Q)) := by
  simpa using Step.apply (show Rule.aiDown ∈ sks by simp [sks_def, ks_def])
    (.aiDown 7 false) (.conjRight P (.disjLeft .hole Q))

example (P Q : Formula) : ¬Rule.Instance .acDown (disj (conj P Q) (conj P Q)) (conj P Q) := by
  intro h
  cases h

example (P : Formula) : Step sksg (disj P P) P := by
  simpa using Step.apply (show Rule.cDown ∈ sksg by simp [sksg_def, ksg_def]) (.cDown P) .hole

example (P : Formula) : StructuralEq (disj bot (conj P top)) P :=
  .trans (.orComm _ _) (.trans (.orBot _) (.andTop P))

example : ∃ d : Proof sks (disj (atom 0 true) (atom 0 false)), d.size = 6 := by
  have h : Step sks top (disj (atom 0 true) (atom 0 false)) := by
    simpa using Step.apply (show Rule.aiDown ∈ sks by simp [sks_def, ks_def]) (.aiDown 0 true) .hole
  exact ⟨.cons (.refl _) h (.eq (.refl _)), by simp⟩

example : ¬Nonempty (Proof sks bot) := by
  rintro ⟨d⟩
  exact not_holds_bot _ _ (Proof.sound (fun _ => True) (fun _ => False) d)
