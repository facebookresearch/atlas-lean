/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.SymmetricUniRing

namespace Cslib.Distributed.SymmetricUniRing.Tests

private def raise : SymmetricUniRing 2 := ⟨{(0, 0, 1)}⟩
private def start : State 2 0 := fun _ => 0
private def left : State 2 0 := Function.update start 0 1
private def right : State 2 0 := Function.update start 1 1

-- Each of the two sites reads the other as predecessor.
example : (SymmetricUniRing.mk (m := 2) {(1, 0, 1)}).Enabled right 0 1 0 1 :=
  ⟨rfl, rfl, rfl⟩

example : (SymmetricUniRing.mk (m := 2) {(1, 0, 1)}).Enabled left 1 1 0 1 :=
  ⟨rfl, rfl, rfl⟩

private theorem raise_det : raise.IsDeterministic := by
  intro a b c hc d hd
  simp [raise] at hc hd
  exact hc.2.2.trans hd.2.2.symm

example : (raise.lts 0).Deterministic :=
  (raise.isDeterministic_iff 0).mp raise_det

-- Even a deterministic table gives distinct successors when the site is free.
example : (raise.lts 0).UnlabelledTr start left ∧
    (raise.lts 0).UnlabelledTr start right ∧ left ≠ right := by
  refine ⟨⟨0, 1, rfl, rfl⟩, ⟨1, 1, rfl, rfl⟩, ?_⟩
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (congrFun h 0)

example : (raise.lts 0).IsTerminal left := by
  rw [raise.isTerminal_iff]
  rintro ⟨i, a, b, c, ht, rfl, rfl⟩
  fin_cases i <;> simp [raise, left, start] at ht

example : (raise.lts 1).UnlabelledTr (fun _ => 0)
    (Function.update (fun _ => 0) 2 1) :=
  (raise.unlabelledTr_iff _ _).mpr ⟨2, 0, 0, 1, ⟨rfl, rfl, rfl⟩, rfl⟩

example (y : State 2 0) : ¬ (raise.lts 0).Tr left 0 y := by
  have h : raise.IsSelfDisabling := by
    simp [IsSelfDisabling, raise]
  exact (raise.isSelfDisabling_iff 0).mp h start 0 left y ⟨1, rfl, rfl⟩

example : ¬ (SymmetricUniRing.mk (m := 2) Set.univ).IsDeterministic :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (h 0 0 (Set.mem_univ _) (Set.mem_univ _))

example : ((SymmetricUniRing.mk (m := 2) ∅).lts 0).IsTerminal start := by
  rw [isTerminal_iff]
  simp [Enabled]

-- A single value is allowed. Writing it back still counts as a step.
example : ((SymmetricUniRing.mk (m := 1) {(0, 0, 0)}).lts 0).Tr
    (fun _ => 0) 0 (fun _ => 0) :=
  ⟨0, rfl, (Function.update_eq_self _ _).symm⟩

example : TokenRing.Step (n := 1) (K := 2) start left :=
  (tokenRing_step_iff start left).mpr ⟨0, 1, ⟨rfl, rfl⟩, rfl⟩

end Cslib.Distributed.SymmetricUniRing.Tests
