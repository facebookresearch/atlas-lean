/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoLetterReversibleProbeOrientations
public meta import CSLibExt.Computability.Automata.TwoLetterReversibleProbeOrientations

import Mathlib.Tactic

open RevOrient
example : s((true, false), (false, true)) = s((false, true), (true, false)) :=
  Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
example : s((true, true), (false, false)) ≠ s((false, true), (true, false)) := by
  rw [Ne, Sym2.eq_iff]; decide

private def opposite : Equiv.Perm (Bool × Bool) :=
  ⟨fun (i,s) => (i,!s),fun (i,s) => (i,!s),by intro z; simp,by intro z; simp⟩
private def mixed (b : Bool) (s : Bool × Bool) := if b=s.1 then s else opposite s
example : Fits (Equiv.refl _) opposite (fun _ _ => False) mixed := by
  refine ⟨?_,?_,by simp⟩
  · intro b; have inv (i : Bool × Bool) : mixed b (mixed b i)=i := by
              obtain ⟨c,s⟩ := i; cases b <;> cases c <;> cases s <;> rfl
    exact ⟨Function.LeftInverse.injective inv,Function.RightInverse.surjective inv⟩
  · rintro ⟨c,s⟩; cases c <;> cases s <;> rw [Sym2.eq_iff] <;> decide
example : ¬Fits (Equiv.refl _) opposite (fun _ _ => True) mixed := by
  intro h; have e := h.2.2 (false,false) (true,false) trivial
  rcases Sym2.eq_iff.mp e with ⟨l,_⟩|⟨l,_⟩ <;> contradiction
