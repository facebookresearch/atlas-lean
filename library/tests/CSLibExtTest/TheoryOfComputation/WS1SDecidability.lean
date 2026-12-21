/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.WS1SDecidability

/-!
# Tests for WS1S decidability

An indicator supplied by the theorem accepts valid formulas with quantifiers and rejects
nonvalid formulas and malformed codes.
-/

namespace Cslib.Logic.WS1SWanted.Tests

open Cslib.Logic.WS1S

private def validCode (n : Nat) : Prop :=
  ∃ φ : WS1SFormula, codeWS1S φ = n ∧ ∀ v V, φ.Holds v V

private theorem validCode_code (φ : WS1SFormula) :
    validCode (codeWS1S φ) ↔ ∀ v V, φ.Holds v V := by
  constructor
  · rintro ⟨ψ, h, hψ⟩
    exact codeWS1S_injective h ▸ hψ
  · exact fun h => ⟨φ, rfl, h⟩

private def successorInSomeSet : WS1SFormula :=
  .all (.exSet (.mem (.succ (.var 0)) 0))

private def membershipImpliesOrder : WS1SFormula :=
  .allSet (.all (.imp (.mem (.var 0) 0) (.lt (.var 0) (.succ (.var 0)))))

private def allEqualZero : WS1SFormula := .all (.eq (.var 0) .zero)

private def oneInEverySet : WS1SFormula := .allSet (.mem (.succ .zero) 0)

example : ∃ f : Nat → Bool, Computable f ∧
    f (codeWS1S successorInSomeSet) = true ∧
    f (codeWS1S membershipImpliesOrder) = true ∧
    f (codeWS1S allEqualZero) = false ∧
    f (codeWS1S oneInEverySet) = false ∧
    f (codeWS1S .falsum) = false ∧
    f (Nat.pair 7 0) = false := by
  obtain ⟨f, hf, hspec⟩ := ComputablePred.computable_iff.1 ws1s_decidable
  have test (n : Nat) : validCode n ↔ f n = true := Iff.of_eq (congrFun hspec n)
  have accept (φ : WS1SFormula) : f (codeWS1S φ) = true ↔ ∀ v V, φ.Holds v V :=
    (test _).symm.trans (validCode_code φ)
  have reject (n : Nat) (h : ¬ validCode n) : f n = false := by
    cases he : f n
    · rfl
    · exact (h ((test n).2 he)).elim
  refine ⟨f, hf, (accept _).2 ?_, (accept _).2 ?_, reject _ ?_, reject _ ?_, reject _ ?_,
    reject _ ?_⟩
  · intro v V x h
    exact h {x + 1} (by simp [WS1SFormula.Holds, WS1STerm.eval])
  · intro v V X x hm
    exact Nat.lt_succ_self x
  · intro h
    have h1 := (validCode_code _).1 h (fun _ => 0) (fun _ => ∅) 1
    exact Nat.noConfusion h1
  · intro h
    have h0 := (validCode_code _).1 h (fun _ => 0) (fun _ => ∅) ∅
    exact Finset.notMem_empty _ h0
  · intro h
    exact (validCode_code _).1 h (fun _ => 0) (fun _ => ∅)
  · rintro ⟨φ, h, _⟩
    cases φ <;> simp [codeWS1S, Nat.pair_eq_pair] at h

end Cslib.Logic.WS1SWanted.Tests
