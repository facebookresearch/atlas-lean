/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.FirstOrder.TruePiOneArithmetic

/-!
# Tests of universal bounded arithmetic truth

The examples check truth, falsity, the zero endpoint of a bounded search, variable scope,
and specialization of the completeness theorem to an arbitrary predicate.
-/

public section

namespace UniversalArithmeticTest

open Cslib.Decidability Cslib.Decidability.UniversalArithmetic

/-- **True sentence.** The code of $\forall x\,(0\le x)$ belongs to the truth set. -/
theorem zero_le_variable : (Formula.all (.le .zero (.var 0))).code ∈ truePi01Codes := by
  apply (mem_all_iff (by simp [Formula.BoundedAt, Term.width])).mpr
  exact fun x ↦ Nat.zero_le x

/-- **False sentence.** The code of $\forall x\,(x+1\le0)$ is excluded, already at $x=0$. -/
theorem not_successor_le_zero :
    (Formula.all (.le (.add (.var 0) (.succ .zero)) .zero)).code ∉ truePi01Codes := by
  intro h
  have hf := (mem_all_iff (by simp [Formula.BoundedAt, Term.width])).mp h
  exact Nat.not_succ_le_zero 0 (hf 0)

/-- **Inclusive endpoint.** The sentence $\forall x\,\exists y\le0\,(y=0)$ is true. -/
theorem zero_witness :
    (Formula.all (.exLe .zero (.equal (.var 0) .zero))).code ∈ truePi01Codes := by
  apply (mem_all_iff (by simp [Formula.BoundedAt, Term.width])).mpr
  exact fun _ ↦ ⟨0, le_rfl, rfl⟩

/-- **Scope of a bound.** In a one-variable context, a bound referring to index $1$ is invalid. -/
theorem escaping_bound : ¬ (Formula.allLe (.var 1) (.equal (.var 0) .zero)).BoundedAt 1 := by
  simp [Formula.BoundedAt, Term.width]

/-- **Rejection of a term.** Code $0$ denotes a term, not a universally quantified sentence. -/
theorem reject_zero : isPi01Code 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p, hp, _⟩ := isPi01Code_iff.mp h
  exact Nat.succ_ne_zero _ hp

/-- **A reduction for each predicate.** For any $A\in\Pi^0_1$, a total computable $f$ satisfies
$a\in A\iff f(a)\in T$ at every input. -/
theorem reduction (A : Set ℕ) (h : IsPi 1 (· ∈ A)) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ a, a ∈ A ↔ f a ∈ truePi01Codes :=
  truePi01_complete.2 A h

end UniversalArithmeticTest
