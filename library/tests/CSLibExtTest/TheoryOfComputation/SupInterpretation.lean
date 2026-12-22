/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.SupInterpretation

/-!
# Tests for sup-interpretation completeness

These examples specialize
`Cslib.SupInterpretationWanted.sup_interpretation_pi_one_complete` to the
successor bound, derive the impossibility of a computable classifier, and check
programs that satisfy and violate that bound.
-/

set_option autoImplicit false

namespace CSLibExtTest.TheoryOfComputation.SupInterpretation

open Cslib.SupInterpretationWanted Cslib.Decidability
open Nat.Partrec (Code)
open Denumerable

example : IsPi 1 (SupInterpretationIndices Nat.succ) :=
  (sup_interpretation_pi_one_complete Nat.succ Computable.succ).1

example : ¬ ComputablePred (SupInterpretationIndices Nat.succ) := by
  intro h
  exact (sup_interpretation_pi_one_complete Nat.succ Computable.succ).2.2
    (tm2Decidable_iff_computablePred.2 h)

example : ∃ f : ℕ → ℕ, Computable f ∧
    (∀ x, ¬ haltingSet x ↔ SupInterpretationIndices Nat.succ (f x)) ∧
    ¬ SupInterpretationIndices Nat.succ (f (Encodable.encode Code.zero)) := by
  obtain ⟨f, hf, hiff⟩ :=
    (sup_interpretation_pi_one_complete Nat.succ Computable.succ).2.1
  refine ⟨f, hf, hiff, ?_⟩
  intro h
  exact (hiff (Encodable.encode Code.zero)).2 h
    (by simp [haltingSet, Code.eval, pure, PFun.pure])

example : SupInterpretationIndices Nat.succ (Encodable.encode Code.succ) := by
  intro z y hy
  rw [ofNat_encode] at hy
  exact (Part.mem_some_iff.1 hy).le

set_option backward.isDefEq.respectTransparency false in
example : ¬ SupInterpretationIndices Nat.succ
    (Encodable.encode (Code.comp Code.succ Code.succ)) := by
  intro h
  have hy : 2 ∈ (ofNat Code
      (Encodable.encode (Code.comp Code.succ Code.succ))).eval 0 := by
    simp [Code.eval]
  exact Nat.not_succ_le_self 1 (h 0 2 hy)

end CSLibExtTest.TheoryOfComputation.SupInterpretation
