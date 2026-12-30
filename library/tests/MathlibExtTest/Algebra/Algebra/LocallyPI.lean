/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Algebra.LocallyPI

@[expose] public section

-- Even for no generators, the identity cannot be zero or just a variable:
-- the generated subalgebra contains 1, so the all-ones substitution must be tested.
example (k : Type*) (A : Type*) [Field k] [Ring A] [Nontrivial A] [Algebra k A]
    (h : Algebra.IsLocallyPI k A) :
    ∃ m : ℕ, 0 < m ∧ ∃ p : FreeAlgebra k (Fin m), p ≠ 0 ∧
      (∀ x : Fin m → Algebra.adjoin k (∅ : Set A), FreeAlgebra.lift k x p = 0) ∧
      ∀ i : Fin m, p ≠ FreeAlgebra.ι k i := by
  obtain ⟨m, hm, p, hp, heval⟩ := h ∅ Set.finite_empty
  refine ⟨m, hm, p, hp, heval, ?_⟩
  intro i hi
  have hones := heval (fun _ => 1)
  rw [hi, FreeAlgebra.lift_ι_apply] at hones
  exact one_ne_zero hones
