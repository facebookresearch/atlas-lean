/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.TwoCounterMachine
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! Examples and checks for `CSLibExt.Computability.Machines.TwoCounterMachine`. -/

namespace CSLibExtTest.Computability.Machines.TwoCounterMachine

open Cslib.Computability.Machines Cslib.Computability.Machines.TwoCounterMachine

/-- A machine with states `Fin 3`, initial state `0` and final state `2`, that increments
counter `0` from state `0` to state `1` and decrements it from state `1` to state `2`. -/
private def incDec : TwoCounterMachine (Fin 3) where
  init := 0
  final := {2}
  trans := {(0, .inc 0, 1), (1, .dec 0, 2)}

/-- `incDec` accepts: it increments counter `0` to `1` and decrements it back to `0`, ending in
its final state `2` with both counters zero. -/
example : incDec.Accepts := by
  refine (accepts_iff incDec).mpr ⟨2, rfl, ?_⟩
  have h₁ : Step incDec ⟨0, fun _ => 0⟩ ⟨1, Function.update (fun _ => 0) 0 1⟩ :=
    Step.inc (q := 0) (q' := 1) (i := 0) (k := fun _ => 0) (by simp [incDec])
  have h₂ : Step incDec ⟨1, Function.update (fun _ => 0) 0 1⟩ ⟨2, fun _ => 0⟩ := by
    have h := Step.dec (M := incDec) (q := 1) (q' := 2) (i := 0)
      (k := Function.update (fun _ => 0) 0 1) (by simp [incDec]) (by simp)
    convert h using 2
    funext j
    fin_cases j <;> simp
  exact Relation.ReflTransGen.head h₁ (Relation.ReflTransGen.single h₂)

/-- A machine with states `Fin 2`, initial state `0` and final state `1`, whose only transition
tests counter `1` for zero on the way from `0` to `1`. -/
private def zeroTest : TwoCounterMachine (Fin 2) where
  init := 0
  final := {1}
  trans := {(0, .test 1, 1)}

/-- `zeroTest` accepts by one zero test, since counter `1` starts at zero. -/
example : zeroTest.Accepts :=
  (accepts_iff zeroTest).mpr ⟨1, rfl, Relation.ReflTransGen.single
    (Step.zero (q := 0) (q' := 1) (i := 1) (k := fun _ => 0) (by simp [zeroTest]) rfl)⟩

/-- A machine with states `Fin 2`, initial state `0`, final state `1` and no transitions. -/
private def stuck : TwoCounterMachine (Fin 2) where
  init := 0
  final := {1}
  trans := ∅

/-- `stuck` does not accept: with no transitions it has no steps, so it stays in its initial state
`0`, which is not final. -/
example : ¬ stuck.Accepts := by
  intro hacc
  obtain ⟨q, hq, h⟩ := (accepts_iff stuck).mp hacc
  have hno : ∀ a b, ¬ Step stuck a b := by
    intro a b hs
    cases hs <;> simp [stuck] at *
  rcases Relation.ReflTransGen.cases_head h with heq | ⟨c, hs, -⟩
  · have hq0 : q = 0 := by
      have := congrArg Prod.fst heq
      simpa [stuck] using this.symm
    subst hq0
    simp [stuck] at hq
  · exact hno _ _ hs

/-- From state `1` with counter `0` zero, `incDec` has no step: its only transition from state `1`
decrements counter `0`, and a decrement needs a positive counter. -/
example (k : Fin 2 → ℕ) (hk : k 0 = 0) (c : Cslib.CounterMachine.Configuration (Fin 3) 2) :
    ¬ Step incDec ⟨1, k⟩ c := by
  intro hs
  cases hs <;> simp_all [incDec]

/-- A machine with states `Fin 3`, initial state `0` and final state `2`, that increments counter
`0` from state `0` to state `1` and tests counter `0` for zero from state `1` to state `2`. -/
private def incTest : TwoCounterMachine (Fin 3) where
  init := 0
  final := {2}
  trans := {(0, .inc 0, 1), (1, .test 0, 2)}

/-- From state `1` with counter `0` positive, `incTest` has no step: its only transition from
state `1` tests counter `0` for zero, and a zero test needs a zero counter. -/
example (k : Fin 2 → ℕ) (hk : 0 < k 0) (c : Cslib.CounterMachine.Configuration (Fin 3) 2) :
    ¬ Step incTest ⟨1, k⟩ c := by
  intro hs
  cases hs <;> simp_all [incTest]

/-- A machine with states `Fin 2`, initial state `0` and final state `1`, whose only transition
increments counter `0` on the way from `0` to `1`. -/
private def incOnly : TwoCounterMachine (Fin 2) where
  init := 0
  final := {1}
  trans := {(0, .inc 0, 1)}

/-- `incOnly` does not accept: every configuration reachable from the initial one is `(0, 0, 0)` or
`(1, 1, 0)`, so it reaches its final state `1` only with counter `0` equal to `1`, while acceptance
asks for both counters zero. -/
example : ¬ incOnly.Accepts := by
  intro hacc
  obtain ⟨q, hq, h⟩ := (accepts_iff incOnly).mp hacc
  have inv : ∀ c, Relation.ReflTransGen (Step incOnly) (incOnly.init, fun _ => 0) c →
      c = (0, fun _ => 0) ∨ c = (1, Function.update (fun _ => 0) 0 1) := by
    intro c hc
    induction hc with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      rcases ih with rfl | rfl
      · cases hs with
        | inc h =>
          simp only [incOnly, Finset.mem_singleton, Prod.mk.injEq,
            Cslib.CounterMachine.Op.inc.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := h
          right
          simp
        | dec h => simp [incOnly] at h
        | zero h => simp [incOnly] at h
      · cases hs <;> simp_all [incOnly]
  rcases inv _ h with h' | h'
  · have hq0 : q = 0 := congrArg Prod.fst h'
    simp [incOnly, hq0] at hq
  · have h0 := congrArg (fun c : Fin 2 × (Fin 2 → ℕ) => c.2 0) h'
    simp at h0

end CSLibExtTest.Computability.Machines.TwoCounterMachine
