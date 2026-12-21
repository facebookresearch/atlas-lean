/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
import CSLibExt.Computability.Decidability.RiceApplications
import Mathlib.Computability.Reduce

/-!
# Tests for the emptiness index set
-/

open Cslib.Decidability
open Nat.Partrec (Code)
open Denumerable Encodable

-- The index predicate uses the same domain as the original program.
example (c : Code) : (EmptyCode ∘ ofNat Code) (encode c) ↔ ∀ n, ¬(c.eval n).Dom := by
  rw [Function.comp_apply, ofNat_encode]
  rfl

-- The two constant answers have reductions with opposite behaviours.
example : ManyOneReducible (fun _ : ℕ ↦ False) (EmptyCode ∘ ofNat Code) := by
  refine ⟨fun _ ↦ encode Code.id, Computable.const _, fun _ ↦ ?_⟩
  rw [Function.comp_apply, ofNat_encode]
  exact ⟨False.elim, fun h ↦ h 0 (by simp [Code.eval_id])⟩

example : ManyOneReducible (fun _ : ℕ ↦ True) (EmptyCode ∘ ofNat Code) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp Nat.Partrec.none
  refine ⟨fun _ ↦ encode c, Computable.const _, fun _ ↦ ?_⟩
  rw [Function.comp_apply, ofNat_encode]
  exact ⟨fun _ n ↦ by simp [hc], fun _ ↦ trivial⟩

-- At level one the quantifier over the computable matrix is universal.
example (B : ℕ → Prop) : IsPi 1 B ↔
    ∃ Q : ℕ → Prop, ComputablePred Q ∧ ∀ x, B x ↔ ∀ y, Q (Nat.pair x y) := Iff.rfl
