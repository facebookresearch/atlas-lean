/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.BranchWSTS
import Cslib.Foundations.Semantics.LTS.Execution
import Mathlib.Data.Int.Order.Basic

/-! # Replay, coverability and boundedness of labelled systems -/

namespace Cslib.BranchOrder.Tests

-- Integer order is not a global well-quasi-order. Each branch here is constant.
private def loops : System ℤ Unit where
  lts := ⟨fun x _ y => x = y⟩
  initial := 0

private theorem loops_strong : StronglyMonotone loops := by
  intro x y h _ z hx
  change x = z at hx
  exact ⟨y, rfl, hx ▸ h⟩

example : IsBranchWSTS loops := by
  refine ⟨?_, replay loops loops_strong, ?_⟩
  · intro x
    apply (Set.finite_singleton x).subset
    rintro y ⟨_, h⟩
    exact Eq.symm h
  · intro run h0 hr
    left
    apply (Set.finite_singleton loops.initial).subset
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact h0
    | succ n ih =>
      obtain ⟨_, h⟩ := hr n
      exact (Eq.symm h).trans ih

example : IsBounded loops := by
  apply (Set.finite_singleton loops.initial).subset
  rintro y ⟨w, hw⟩
  suffices ∀ x z word, loops.lts.MTr x word z → z = x from this _ _ w hw
  intro x z word h
  induction h with
  | refl => rfl
  | stepL hx _ ih => exact ih.trans (Eq.symm hx)

example : InitiallyCoverable loops (-1) :=
  ⟨0, ⟨[], .refl⟩, by decide⟩

example : WSTS.CanCover loops.lts.UnlabelledTr 4 3 :=
  (bridge loops 4 3).mp ⟨4, ⟨[()], .single _ rfl⟩, by decide⟩

example : ∃ states : List ℤ, loops.lts.Execution 0 [] 0 states ∧ {x | x ∈ states}.Finite := by
  obtain ⟨states, h⟩ := LTS.Execution.of_mTr (show loops.lts.MTr 0 [] 0 from .refl)
  exact ⟨states, h, states.finite_toSet⟩

-- State zero has no outgoing steps. At positive states the only label is the source.
private def tagged : System ℕ ℕ where
  lts := ⟨fun x a y => 0 < x ∧ a = x ∧ y = x + 1⟩
  initial := 0

example : WSTS.StronglyCompatible tagged.lts.UnlabelledTr := by
  rintro x y _ h ⟨_, hx, _, rfl⟩
  exact ⟨y + 1, ⟨y, lt_of_lt_of_le hx h, rfl, rfl⟩, Nat.succ_le_succ h⟩

example : ¬ tagged.lts.CanReach tagged.initial 1 := by
  rintro ⟨w, hw⟩
  cases hw with
  | stepL h _ => exact (Nat.lt_irrefl 0) h.1

example : ¬ BranchMonotone tagged := by
  intro repeatable
  have h : tagged.lts.Tr 1 1 2 := ⟨by decide, rfl, rfl⟩
  obtain ⟨z, hz, _⟩ := repeatable 1 2 [1] (.single _ h) (by decide)
  have e := (LTS.MTr.singleton_iff _ _ _ _).mp hz
  exact (by decide : (1 : ℕ) ≠ 2) e.2.1

private def oneState : System Unit Unit := ⟨⟨fun _ _ _ => True⟩, ()⟩

example : WSTS.FinitelyBranching oneState.lts.UnlabelledTr := by
  apply finitelyBranching_of_effective
  refine ⟨?_, ?_, fun _ => [()], Computable.const _, ?_⟩
  · apply Decidability.tm2Decidable_iff_computablePred.mpr
    exact ComputablePred.computable_iff.mpr
      ⟨fun _ => true, Computable.const _, by funext p; simp⟩
  · apply Decidability.tm2Decidable_iff_computablePred.mpr
    exact ComputablePred.computable_iff.mpr
      ⟨fun _ => true, Computable.const _, by funext p; simp [oneState]⟩
  · intro x y
    exact ⟨fun _ => ⟨(), trivial⟩, fun _ => by simp⟩

end Cslib.BranchOrder.Tests
