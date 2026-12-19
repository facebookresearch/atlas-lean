/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.InformationFlow.RobustDeclassification

/-!
# Tests for robust declassification

Check the law of `robustDeclassification` in its stated form, and that a context without holes is
robust: both fills give the same command, so strong indistinguishability gives the weak one.
-/

namespace Cslib.Security.InformationFlow.Tests

open Cslib.IMP Cslib.Security.InformationFlow.RobustDeclassification

variable {C I : Type*} [Lattice C] [OrderBot C] [Lattice I] [OrderTop I]
  (Γ : Nat → C × I) (A : C × I)

-- The law, in the stated form.
example (n : Nat) (c : Context (C × I) n) :
    (robustDeclassification Γ A).1 n c ↔
      ∀ (M₁ M₂ : State) (a a' : Fin n → Cmd),
        (∀ i, FairAttack Γ A (a i)) → (∀ i, FairAttack Γ A (a' i)) →
          StrongIndistinguishable Γ (readLevel A) (fill c a, M₁) (fill c a, M₂) →
            WeakIndistinguishable Γ (readLevel A) (fill c a', M₁) (fill c a', M₂) :=
  (robustDeclassification Γ A).2 n c

-- A context without holes is robust.
example (c : Context (C × I) 0) : (robustDeclassification Γ A).1 0 c := by
  rw [(robustDeclassification Γ A).2]
  intro M₁ M₂ a a' _ _ h
  obtain rfl : a' = a := Subsingleton.elim _ _
  exact h.2.2

end Cslib.Security.InformationFlow.Tests
