/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.CCS.TestingPreorders

namespace CslibTest.CCS.Testing

open Cslib.CCS.Testing

private abbrev idle : Proc Unit := ⟨.nil, trivial⟩
private abbrev stop : Observer Unit := ⟨.nil, trivial⟩
private abbrev win : Observer Unit := ⟨.prefix none .nil, .inl rfl, trivial⟩
private abbrev later : Observer Unit := ⟨.prefix (some .tau) win.val, .inl rfl, win.property⟩

-- One silent choice enables success; the other leads to a maximal unsuccessful run.
example : let o : Observer Unit := ⟨.choice later.val (.prefix (some .tau) .nil),
      later.property, .inl rfl, trivial⟩
    maySatisfy idle o ∧ ¬mustSatisfy idle o := by
  intro o
  constructor
  · refine ⟨(win, idle), ⟨[()], Cslib.LTS.MTr.single _ ?_⟩, .nil, .prefix⟩
    exact .parallelLeft (.choiceLeft .prefix)
  · intro h
    let s := fun i : ℕ => if i = 0 then (o, idle) else (stop, idle)
    have hs : Computation (o, idle) s := by
      refine ⟨rfl, .inr ⟨1, ?_, ?_, ?_⟩⟩
      · intro i hi
        obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
        exact ⟨(), .parallelLeft (.choiceRight .prefix)⟩
      · intro _ y step
        change Step (.parallel .nil .nil) (some .tau) (.parallel y.1.val y.2.val) at step
        generalize Term.parallel y.1.val y.2.val = t at step
        cases step with
        | parallelLeft h | parallelRight h | sync h _ _ => cases h
      · intro i hi
        simp [s, Nat.ne_of_gt hi]
    obtain ⟨i, t, ht⟩ := (h s hs).1
    cases i with
    | zero =>
      change Step (.choice later.val (.prefix (some .tau) .nil)) none t at ht
      cases ht with
      | choiceLeft h | choiceRight h => cases h
    | succ =>
      change Step .nil none t at ht
      cases ht

-- Success at a nonconvergent initial state counts; even one silent step later is too late.
example (p : Proc Unit) : mustSatisfy p win := by
  intro s hs
  have h : Success (s 0).1 := by rw [hs.1]; exact ⟨.nil, .prefix⟩
  exact ⟨⟨0, h⟩, fun k _ => ⟨0, Nat.zero_le k, h⟩⟩

example : ¬mustSatisfy (⟨.undef, trivial⟩ : Proc Unit) later := by
  intro h
  obtain ⟨s, hs⟩ := exists_computation (later, (⟨.undef, trivial⟩ : Proc Unit))
  have hbad : ¬(Term.parallel (s 0).1.val (s 0).2.val).Converges := by
    rw [hs.1]
    exact fun h => h.2
  obtain ⟨i, hi, t, ht⟩ := (h s hs).2 0 hbad
  rw [Nat.eq_zero_of_le_zero hi, hs.1] at ht
  cases ht

-- Without a competing step the observer must progress. The initial pair cannot stutter.
example : mustSatisfy idle later := by
  intro s hs
  have hnext : ∃ a, (internal Unit).Tr (s 0) a (s 1) := by
    rcases hs.2 with h | ⟨n, h, ht, _⟩
    · exact h 0
    · cases n with
      | zero =>
        rw [hs.1] at ht
        exact (ht () (win, idle) (.parallelLeft .prefix)).elim
      | succ => exact h 0 (Nat.zero_lt_succ _)
  obtain ⟨a, ha⟩ := hnext
  rw [hs.1] at ha
  have hwin : Success (s 1).1 := by
    generalize s 1 = y at ha ⊢
    rcases y with ⟨⟨o, ho⟩, ⟨p, hp⟩⟩
    change Step (.parallel later.val .nil) (some .tau) (.parallel o p) at ha
    cases ha with
    | parallelLeft step => cases step; exact ⟨.nil, .prefix⟩
    | parallelRight step | sync _ step _ => cases step
  refine ⟨⟨1, hwin⟩, ?_⟩
  rintro (_ | k) hk
  · rw [hs.1] at hk
    exact (hk ⟨trivial, trivial⟩).elim
  · exact ⟨1, Nat.zero_lt_succ _, hwin⟩

-- A guarded recursion can loop silently forever, even when the observer could progress.
example : let loop : Proc Unit := ⟨.fix (.prefix (some .tau) (.var 0)),
      .inr (by simp), Nat.zero_lt_one⟩
    ¬mustSatisfy loop later := by
  intro loop h
  have step : Step loop.val (some .tau) loop.val := .unfold .prefix
  have hs : Computation (later, loop) (fun _ => (later, loop)) :=
    ⟨rfl, .inl fun _ => ⟨(), .parallelRight step⟩⟩
  obtain ⟨_, _, ht⟩ := (h _ hs).1
  cases ht

-- Complementary visible actions synchronize to give a silent move.
example : maySatisfy (⟨.prefix (some (.input ())) .nil, .inr (by simp), trivial⟩ : Proc Unit)
    ⟨.prefix (some (.output ())) win.val, .inl rfl, win.property⟩ := by
  refine ⟨(win, idle), ⟨[()], Cslib.LTS.MTr.single _ ?_⟩, .nil, .prefix⟩
  exact .sync (a := .output ()) (b := .input ()) .prefix .prefix rfl

-- Success is not a CCS label, so no renaming can pass it through.
example (f : Renaming Unit) : ¬Success ⟨.relabel f win.val, win.property⟩ := by
  rintro ⟨_, h⟩
  cases h

-- Unfolding across a nested binder leaves its own bound variable alone.
example : Term.plug (.nil : Term Unit) 0 (.fix (.choice (.var 0) (.var 1))) =
    .fix (.choice (.var 0) .nil) := rfl

example : ¬(Term.fix (.var 0) : Term Unit).Converges := id

example : ¬(Term.prefix (some .tau) (.prefix none .nil) : Term Unit).WellFormed false 0 := by
  simp [Term.WellFormed]

example (p q : Proc Unit) (h : testingEquivalent p q) : testingEquivalent q p :=
  testingEquivalent_equivalence.symm h

end CslibTest.CCS.Testing
