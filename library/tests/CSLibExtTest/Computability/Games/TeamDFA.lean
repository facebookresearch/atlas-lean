/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.TeamDFA
import Mathlib.Data.Fintype.Prod

/-!
# Tests for team DFA games

Member 1 must guess member 0's input bit. A single bit sent before the moves suffices;
the same bit sent after the moves arrives too late.
-/

namespace CSLibExtTest.TeamDFA

open Cslib.Games TeamDFAGame

private def guessing : TeamDFAGame (Fin 5 × Bool) where
  machine := {
    start := (0, false)
    step := fun (k, v) b ↦ match k.val with
      | 0 => (1, b)
      | 1 => (2, v)
      | 2 => (3, v)
      | _ => (4, v == b)
    accept := {(4, true)} ∪ {(4, false)} }
  team := {(4, true)}
  adversary := {(4, false)}
  disjoint := by simp
  terminal := rfl

private def channel (before after : ℕ) : Policy Unit where
  start := ()
  tick := id
  mid _ i := if i then 0 else before
  final _ i := if i then 0 else after

example : (channel 1 2).IsRateLimited 2 6 0 3 := by
  intro ℓ i
  cases i <;> simp [channel]

private def relay : ∀ i, (channel 1 0).Strategy i
  | false => fun _ _ b ↦ (fun _ ↦ b, fun _ ↦ (false, fun j ↦ Fin.elim0 j))
  | true => fun _ _ _ ↦ (fun j ↦ Fin.elim0 j, fun m ↦ (m (0 : Fin 1), fun j ↦ Fin.elim0 j))

example : guessing.HasForcedWinWith (channel 1 0) := by
  refine ⟨relay, fun τ ↦ ⟨1, ?_, ?_⟩⟩
  · have h : (guessing.run (channel 1 0) relay τ 1).1 = (4, true) := by
      let b := τ 0 (0, false) (fun j ↦ Fin.elim0 j) false
      change ((4, b == b) : Fin 5 × Bool) = (4, true)
      cases b <;> rfl
    rw [h]
    exact ⟨Or.inl rfl, rfl⟩
  · intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    change ((0, false) : Fin 5 × Bool) ∉ ({(4, true)} ∪ {(4, false)} : Set (Fin 5 × Bool))
    simp

-- No number of bits sent at the end of the round can affect the first guess.
private theorem tooLate (a : ℕ) : ¬ guessing.HasForcedWinWith (channel 0 a) := by
  rintro ⟨σ, win⟩
  let guess := ((σ true 0 (fun j ↦ Fin.elim0 j) false).2 (fun j ↦ Fin.elim0 j)).1
  let τ : (channel 0 a).Adversary (Fin 5 × Bool) := fun _ _ _ i ↦ if i then false else !guess
  have h : (guessing.run (channel 0 a) σ τ 1).1 = (4, false) := by
    have fixed (v : (channel 0 a).View true 0) (m : (channel 0 a).Mid 0 false) :
        ((σ true 0 v false).2 m).1 = guess := by
      have hv : v = fun j ↦ Fin.elim0 j := funext fun j ↦ Fin.elim0 j
      have hm : m = fun j ↦ Fin.elim0 j := funext fun j ↦ Fin.elim0 j
      rw [hv, hm]
      rfl
    change ((4, (!guess) == ((σ true 0 _ false).2 _).1) : Fin 5 × Bool) = (4, false)
    rw [fixed]
    cases guess <;> rfl
  obtain ⟨n, ⟨_, hn⟩, prior⟩ := win τ
  match n with
  | 0 => exact absurd (show ((0, false) : Fin 5 × Bool) = (4, true) from hn) (by decide)
  | 1 =>
    rw [h] at hn
    exact absurd (show ((4, false) : Fin 5 × Bool) = (4, true) from hn) (by decide)
  | n + 2 => exact prior 1 (by omega) (by rw [h]; exact Or.inr rfl)

example : ¬ guessing.HasForcedWinWith (channel 0 1) := tooLate 1

private def loop : TeamDFAGame Unit where
  machine := ⟨fun q _ ↦ q, (), ∅⟩
  team := ∅
  adversary := ∅
  disjoint := by simp
  terminal := by simp

example : ¬ loop.HasForcedWin := by
  rintro ⟨σ, win⟩
  obtain ⟨_, ⟨_, h⟩, _⟩ := win (fun _ _ _ _ ↦ false)
  exact h

end CSLibExtTest.TeamDFA
