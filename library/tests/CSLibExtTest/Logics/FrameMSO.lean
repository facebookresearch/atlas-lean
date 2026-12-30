/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FrameMSO

/-! # Tests for full monadic second-order consequence on frames -/

namespace Cslib.Logic.FrameMSO.Tests

-- The outer individual is the first argument of the relation.
example (r : ℕ → ℕ → Prop) (a : ℕ) :
    Realize r (.all (.lt 1 0)) ![a] Fin.elim0 ↔ ∀ b, r a b := Iff.rfl

-- Binding an individual and a set leaves both outer assignments accessible.
example (r : ℕ → ℕ → Prop) (a : ℕ) (s : Set ℕ) :
    Realize r (.allSet (.all (.mem 1 1))) ![a] ![s] ↔ ∀ (_ : Set ℕ) (_ : ℕ), a ∈ s := Iff.rfl

-- A single set can cover the entire infinite domain.
example : Holds (fun _ _ : ℕ => False) (.exSet (.all (.mem 0 0))) := by
  change ¬ ∀ s : Set ℕ, ¬ ∀ a : ℕ, a ∈ s
  exact fun h => h Set.univ Set.mem_univ

-- The empty domain would invalidate this consequence.
example : Entails (.all (.eq 0 0)) (.ex (.eq 0 0)) := by
  rintro W ⟨a⟩ r _
  change ¬ ∀ b : W, ¬ b = b
  exact fun h => h a rfl

-- Equality on two points is reflexive but does not relate every pair.
example : ¬ Entails.{0} (.all (.lt 0 0)) (.all (.all (.lt 1 0))) := by
  intro h
  have hall : ∀ a b : Bool, a = b := h Bool ⟨true⟩ Eq (fun _ => rfl)
  exact Bool.false_ne_true (hall false true)

end Cslib.Logic.FrameMSO.Tests
