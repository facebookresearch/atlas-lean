/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlgebraicallyClosedGroupKourovka1Problem2

/-!
# Tests for algebraically closed groups (Kourovka Notebook Problem 1.2)
-/

open MathlibExt.GroupTheory.AlgebraicallyClosedGroupKourovka1Problem2Wanted

example : ∃ (G : Type) (_ : Group G), Nontrivial G ∧ ∀ (n : ℕ)
    (v : Monoid.Coprod G (FreeGroup (Fin n))), (∀ g : G, ¬ IsConj v (Monoid.Coprod.inl g)) →
      ∃ x : Fin n → G, Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) v = 1 :=
  existsAlgebraicallyClosedGroup_holds

/-- The trivial group satisfies the definition, which is why the target asks for a nontrivial
group. -/
example : IsAlgebraicallyClosedGroup Unit := fun _ _ _ => ⟨1, rfl⟩
