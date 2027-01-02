/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.PDA.PushdownSaturationCost

namespace Cslib.Automata.PushdownSaturation.Cost

open DenseNormalForm

private def base : StackAutomaton Unit Unit (Fin 3) :=
  ⟨{(.inl (), 2, .inr ())}, {.inl ()}⟩

private def pop : Rule Unit (Fin 3) := ⟨(), 0, (), []⟩
private def long : Rule Unit (Fin 3) := ⟨(), 1, (), [0, 0, 0]⟩
private def short : Rule Unit (Fin 3) := ⟨(), 1, (), [0]⟩
private def rules := [long, short, pop]

private lemma noEntry : base.NoControlEntry := by
  intro u a p
  simp [base]

-- The pop creates a loop. Both nonempty pushes can then propose the same edge.
-- The input edge on the unused label must not be needed for this derivation.
example : (runDirect rules base).out.accepts ((), [1]) ∧
    (runSplit rules base).out.accepts ((), [1]) := by
  have hr : rules.Nodup := by simp [rules, long, short, pop]
  obtain ⟨_, hd, _, _, _, _, _, hs, _⟩ := saturation_work_space rules hr base noEntry
  rw [hd, hs, and_self]
  refine ⟨((), []), ?_, ?_⟩
  · exact (((Relation.ReflTransGen.single (Step.rewrite long (by simp [rules]) [])).tail
      (Step.rewrite pop (by simp [rules]) [0, 0])).tail
      (Step.rewrite pop (by simp [rules]) [0])).tail (Step.rewrite pop (by simp [rules]) [])
  · rw [StackAutomaton.accepts_iff]
    exact ⟨.inl (), by simp [base], by simp⟩

-- The split through a fresh control still uses the two original destinations.
example : (runSplit rules base).work ≤ 1024 * (1 + 2 ^ 2 * (normalize rules).length) ∧
    (runSplit rules base).peak ≤ 256 * (1 + 1 + 2 * (normalize rules).length) := by
  have hr : rules.Nodup := by simp [rules, long, short, pop]
  obtain ⟨_, _, _, _, hlen, _, _, _, bound⟩ := saturation_work_space rules hr base noEntry
  rw [hlen]
  simpa [Bounds, base] using bound

example : Bounds base (runDirect [short, pop] base) 2 := by
  have hr : [short, pop].Nodup := by simp [short, pop]
  obtain ⟨_, _, _, h, _⟩ := saturation_work_space [short, pop] hr base noEntry
  exact h (by simp [short, pop])

example : (execute [] base Finset.univ).events = 0 ∧ (execute [] base Finset.univ).high = 0 := by
  obtain ⟨_, he, _, hp⟩ := execute_spec (rs := []) (by simp) base Finset.univ
    (fun _ _ _ _ ↦ Finset.mem_univ _)
  simp [letters] at he hp
  exact ⟨he, hp⟩

example : ¬(StackAutomaton.mk (P := Unit) (Q := Unit) (Γ := Fin 3)
    {(.inr (), 2, .inl ())} ∅).NoControlEntry := by
  intro h
  exact h (.inr ()) 2 () (by simp)

end Cslib.Automata.PushdownSaturation.Cost
