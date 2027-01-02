/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.RepeatingValuesDecidability

/-!
# Tests for decidability of single-sided repeating-values games

A decision procedure accepts a past equality obligation that the system can meet and rejects a
formula that asks for a repetition in the first round, over the integers. It also accepts a
winnable past difference obligation, and it rejects a code outside the fragment.
-/

namespace CSLibExtTest.TheoryOfComputation.RepeatingValuesDecidability

open Cslib.Logic.LRV Cslib.Logic.RepeatingValuesWanted

/-- In the second round, `x₁` repeats an earlier value of `x₀`. -/
private def copyPrevious : GameFormula :=
  .next (.obligation .past .equal (.inr 1) .top (.inr 0))

/-- In the first round, `x₁` repeats an earlier value of `x₀`. -/
private def copyTooEarly : GameFormula :=
  .obligation .past .equal (.inr 1) .top (.inr 0)

/-- In the second round, `x₀` differs from an earlier value of itself. -/
private def changeValue : GameFormula :=
  .next (.obligation .past .different (.inr 0) .top (.inr 0))

/-- A future obligation, which is outside the fragment. -/
private def copyLater : GameFormula :=
  .obligation .future .equal (.inr 1) .top (.inr 0)

private theorem copyPrevious_wins : Game.HasWinningStrategy ℤ copyPrevious := by
  refine ⟨fun _ _ => ⟨fun _ => false, fun _ => 0⟩, fun e => ?_⟩
  simp only [copyPrevious, Formula.Satisfies, Word.valid_infinite,
    Word.lookup_infinite, Direction.past_relates, Comparison.equal_relates, true_and]
  exact ⟨0, Game.play e _ 1, Game.play e _ 0, by decide, rfl, rfl, rfl, trivial⟩

private theorem copyTooEarly_loses : ¬Game.HasWinningStrategy ℤ copyTooEarly := by
  rintro ⟨s, hs⟩
  have h := hs fun _ => ⟨fun _ => false, fun _ => 0⟩
  simp [copyTooEarly, Formula.Satisfies] at h

private theorem changeValue_wins : Game.HasWinningStrategy ℤ changeValue := by
  let s : Game.SysStrategy ℕ ℕ ℕ ℕ ℤ := fun h _ => ⟨fun _ => false, fun _ => h.length⟩
  refine ⟨s, fun e => ⟨Word.valid_infinite _ _, 0, Game.play e s 1, Game.play e s 0,
    Direction.past_relates.mpr (by decide), rfl, rfl, ?_, Word.valid_infinite _ _⟩⟩
  rw [Comparison.different_relates, Game.play_sys_data, Game.play_sys_data]
  simp [s, Game.history_length]

private theorem codeFormula_inj : ∀ φ ψ : GameFormula, codeFormula φ = codeFormula ψ →
    φ.InFragment pastFragment → ψ = copyLater → False := by
  rintro φ _ h hf rfl
  cases φ with
  | obligation d c x p y =>
    have hd : d = .past := hf.2.2.2.1 rfl
    subst hd
    simp [copyLater, codeFormula, Nat.pair_eq_pair] at h
  | _ => simp [copyLater, codeFormula, Nat.pair_eq_pair] at h

example : ∃ test : ℕ → Bool, Computable test ∧ test (codeFormula copyPrevious) = true ∧
    test (codeFormula changeValue) = true ∧ test (codeFormula copyTooEarly) = false ∧
    test (codeFormula copyLater) = false := by
  obtain ⟨test, hcomputable, htest⟩ :=
    ComputablePred.computable_iff.mp (single_sided_lrv_past_decidable ℤ)
  refine ⟨test, hcomputable, ?_, ?_, ?_, ?_⟩
  · refine (congrFun htest _).mp ⟨copyPrevious, rfl, ?_, ⟨trivial, trivial, trivial⟩, trivial,
      copyPrevious_wins⟩
    simp [copyPrevious, Formula.InFragment, pastFragment]
  · refine (congrFun htest _).mp ⟨changeValue, rfl, ?_, ⟨trivial, trivial, trivial⟩, trivial,
      changeValue_wins⟩
    simp [changeValue, Formula.InFragment, pastFragment]
  · refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨φ, h, hf, hs, _, hw⟩ := (congrFun htest _).mpr h
    refine copyTooEarly_loses ?_
    cases φ with
    | obligation d c x p y =>
      have hd : d = .past := hf.2.2.2.1 rfl
      have hp : p = .top := hf.1 rfl
      subst hd hp
      simp only [copyTooEarly, codeFormula, Nat.pair_eq_pair, EmbeddingLike.apply_eq_iff_eq,
        true_and] at h
      obtain ⟨hc, rfl, rfl⟩ := h
      cases c with
      | equal => exact hw
      | different => simp at hc
    | _ => simp [copyTooEarly, codeFormula, Nat.pair_eq_pair] at h
  · refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨φ, h, hf, _⟩ := (congrFun htest _).mpr h
    exact codeFormula_inj φ _ h hf rfl

end CSLibExtTest.TheoryOfComputation.RepeatingValuesDecidability
