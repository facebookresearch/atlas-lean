/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.LTLModelChecking

namespace Cslib.LTLModelCheckingTests

open Automata.NA Automata.ωAcceptor LTL LTLModelCheckingWanted

/-- The system may stay at its current state or move from false to true. -/
private def lts : LTS Bool Unit where
  Tr s _ t := s = false ∨ t = true

private def valuation (s : Bool) (a : ℕ) : Prop := s = true ∧ a = 0

private def eventuallyZero : Formula ℕ := Formula.eventually (.atom 0)

private def trace (run : ℕ → Bool) : ωSequence (Set ℕ) :=
  ⟨fun k => {x | valuation (run k) x}⟩

private def movesToTrue : ℕ → Bool
  | 0 => false
  | _ + 1 => true

example : movesToTrue 0 = false ∧ lts.OmegaRun movesToTrue :=
  ⟨rfl, fun _ => ⟨(), Or.inr rfl⟩⟩

/-- From false, staying put violates the formula, whereas moving to true satisfies it. -/
example :
    ∃ (P : Type) (_ : Finite P) (a : Buchi P (Set ℕ)),
      trace (fun _ => false) ∈ language a ∧ trace movesToTrue ∉ language a ∧
        ¬ ForallRuns lts valuation false eventuallyZero := by
  obtain ⟨P, hP, a, hLanguage, hEmpty⟩ :=
    ltl_model_checking_wanted lts valuation false eventuallyZero
  have hLoop : trace (fun _ => false) ∈ language a := by
    rw [hLanguage]
    refine ⟨fun _ => false, rfl, fun _ => ⟨(), Or.inl rfl⟩, fun _ => rfl, ?_⟩
    intro h
    obtain ⟨k, hk⟩ := Satisfies.eventually_iff.mp h
    exact Bool.false_ne_true (Satisfies.atomAt_iff.mp hk).1
  refine ⟨P, hP, a, hLoop, ?_, ?_⟩
  · rw [hLanguage]
    rintro ⟨run, _, _, htrace, hnot⟩
    apply hnot
    refine Satisfies.eventually_iff.mpr ⟨1, Satisfies.atomAt_iff.mpr ?_⟩
    change 0 ∈ {x | valuation (run 1) x}
    rw [← htrace 1]
    exact ⟨rfl, rfl⟩
  · intro h
    rw [hEmpty.mp h] at hLoop
    exact hLoop

/-- From true, every run already sees atom zero at its initial state. -/
example : ForallRuns lts valuation true eventuallyZero := by
  obtain ⟨_, _, _, hLanguage, hEmpty⟩ :=
    ltl_model_checking_wanted lts valuation true eventuallyZero
  apply hEmpty.mpr
  rw [hLanguage]
  apply ωLanguage.mem_ext
  intro w
  refine ⟨?_, False.elim⟩
  rintro ⟨run, hstart, _, _, hnot⟩
  exact hnot (Satisfies.eventually_iff.mpr ⟨0, Satisfies.atomAt_iff.mpr ⟨hstart, rfl⟩⟩)

end Cslib.LTLModelCheckingTests
