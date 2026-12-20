/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.LAVASS

namespace Cslib.Automata.LAVASS.Test

-- Read only `true`, update x to 2x + 1 and test x = 1 at the end.
private def counter : LAVASS Bool Unit 1 where
  transitions := {((), {true}, ())}
  update _ _ := (2, 1)
  initial := ()
  final := Set.univ
  condition := ⟨.equal (.var (.inl 0)) (.func (.inl .one) Fin.elim0), .of_isAtomic (.equal _ _)⟩

example : [true] ∈ counter.language := by
  rw [language, NFA.mem_accepts, NFA.evalFrom_singleton]
  change ∃ c ∈ counter.toNFA.accept, c ∈ counter.toNFA.stepSet {((), 0)} true
  rw [NFA.stepSet_singleton]
  exact ⟨((), fun _ ↦ 1), ⟨Set.mem_univ _, rfl⟩,
    ⟨_, Finset.mem_singleton_self _⟩, rfl, rfl, rfl, fun _ ↦ rfl⟩

example : [] ∉ counter.language := by
  rw [language, NFA.mem_accepts, NFA.evalFrom_nil]
  rintro ⟨c, hc, hc₀⟩
  obtain rfl : c = ((), 0) := hc₀
  exact Nat.zero_ne_one hc.2

example : [false] ∉ counter.language := by
  rw [language, NFA.mem_accepts, NFA.evalFrom_singleton]
  rintro ⟨c, _, h⟩
  obtain ⟨_, _, ⟨t, ht⟩, _, hx, _⟩ := NFA.mem_stepSet.mp h
  obtain rfl : t = ((), {true}, ()) := Finset.mem_singleton.mp ht
  exact Bool.false_ne_true hx

example : ((), fun _ ↦ 3) ∈ counter.toNFA.step ((), fun _ ↦ 1) true :=
  ⟨⟨_, Finset.mem_singleton_self _⟩, rfl, rfl, rfl, fun _ ↦ rfl⟩

-- A result of -1 is not a step to zero, even in an otherwise accepting state.
example : ((), 0) ∉ ({ counter with update := fun _ _ ↦ (1, -1) } : LAVASS Bool Unit 1).toNFA.step
    ((), 0) true := by
  rintro ⟨_, _, _, _, h⟩
  have bad : (0 : ℤ) = -1 := h 0
  contradiction

example (code : Computability.Encoding (Condition 1) Bool) :
    counter.size 4 code = 3 + ((code.encode counter.condition).length : ℝ) := by
  have hn : counter.updateNorm = 3 := by decide
  have ht : counter.transitions.card = 1 := by decide
  rw [size, hn, ht, Nat.card_eq_fintype_card, Fintype.card_unit]
  norm_num [Real.logb_self_eq_one (show (1 : ℝ) < 4 by norm_num)]

private def noCounters : LAVASS Bool Unit 0 where
  transitions := {((), Set.univ, ())}
  update _ := Fin.elim0
  initial := ()
  final := Set.univ
  condition := ⟨⊤, .top⟩

example : [true, false] ∈ noCounters.language := by
  rw [language, NFA.accepts_iff_exists_path]
  have step (x : Bool) : ((), 0) ∈ noCounters.toNFA.step ((), 0) x :=
    ⟨⟨_, Finset.mem_singleton_self _⟩, rfl, Set.mem_univ _, rfl, fun i ↦ Fin.elim0 i⟩
  exact ⟨((), 0), rfl, ((), 0), ⟨Set.mem_univ _, id⟩,
    ⟨.cons _ _ _ _ _ (step true) (.cons _ _ _ _ _ (step false) (.nil _))⟩⟩

example : [] ∈ noCounters.language :=
  ⟨((), 0), ⟨Set.mem_univ _, id⟩, rfl⟩

example : [] ∉ ({ noCounters with final := ∅ } : LAVASS Bool Unit 0).language := by
  rintro ⟨_, ⟨h, _⟩, _⟩
  exact h

example : noCounters.updateNorm = 0 := by decide

end Cslib.Automata.LAVASS.Test
