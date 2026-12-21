/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ReversalCounting

open Cslib.CountingRegularWanted

example : reversalCount [0, -1, 0, -1, 1, 0, 1, -1, 0] = 2 := by decide
example : reversalCount [0, 0] = 0 := by decide
example : (StackOp.replace true).apply [false, false] = some [true, false] := rfl
example : (StackOp.replace true).apply [] = none := rfl

-- An accepting initial configuration is a complete computation on the empty word.
private def stopStack : PushdownAcceptor Unit Unit where
  initial := ()
  accept := Set.univ
  Tr _ _ _ _ := False
  acceptHalting _ _ _ _ _ h := h

private theorem uniqueStack {w : List Unit} (p : stopStack.Computation w) :
    p.val = RelSeries.singleton _ ⟨(), 1, []⟩ := by
  obtain ⟨p, hp⟩ := p
  change p = _
  induction p using RelSeries.inductionOn' with
  | singleton x => rw [RelSeries.head_singleton] at hp; rw [hp]
  | snoc _ _ h _ => obtain ⟨_, h, _⟩ := h; exact False.elim h

private def emptyInput : Fin 0 ↪ Unit := ⟨Fin.elim0, fun i => i.elim0⟩

example : [] ∈ (Machine.pushdown stopStack).language emptyInput :=
  ⟨⟨RelSeries.singleton _ ⟨(), 1, []⟩, rfl⟩, rfl, trivial⟩

example {R : Language (Fin 0)} (hR : R.IsRegular) :
    ∃ S : Language (Fin 1), S.IsRegular ∧ ∀ n,
      Cslib.Language.countAtLength ((Machine.pushdown stopStack).language emptyInput ⊓ R) n =
        Cslib.Language.countAtLength S n := by
  have hu : (Machine.pushdown stopStack).IsUnambiguous emptyInput := by
    intro w p q _ _
    exact Subtype.ext ((uniqueStack p).trans (uniqueStack q).symm)
  have hb : (Machine.pushdown stopStack).IsReversalBounded emptyInput := by
    refine ⟨0, ?_⟩
    intro w p
    change reversalCount (List.ofFn fun i : Fin p.val.length =>
      ((p.val i.succ).stack.length : ℤ) - ((p.val i.castSucc).stack.length : ℤ)) ≤ 0
    rw [uniqueStack p]
    exact Nat.le_refl 0
  have h := unambiguous_reversal_bounded_strongly_counting_regular _ _ hu hb R hR
  rw [Fintype.card_fin] at h
  exact h

private def stopTape : TapeAcceptor Unit Unit where
  q₀ := ()
  Tr _ _ _ _ := False
  accept := Set.univ
  oneWay _ _ _ _ h := False.elim h
  noOutput _ _ _ _ h := False.elim h
  acceptHalting _ _ _ _ _ h := h

example : [] ∈ (Machine.turing stopTape).language (Function.Embedding.refl Unit) :=
  ⟨⟨RelSeries.singleton _ (stopTape.toMultiTapeNTM.initCfg []), rfl⟩, rfl, (), trivial, rfl⟩
