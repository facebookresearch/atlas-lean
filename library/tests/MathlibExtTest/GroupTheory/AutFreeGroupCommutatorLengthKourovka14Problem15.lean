/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutFreeGroupCommutatorLengthKourovka14Problem15

/-!
# Consequences of unbounded commutator length in `Aut F_n`
-/

open MathlibExt.GroupTheory.AutFreeGroupCommutatorLengthKourovka14Problem15Wanted

-- No number of commutators suffices for the whole derived subgroup of `Aut F₃`.
example : ¬ ∃ k : ℕ, ∀ z ∈ commutator (MulAut (FreeGroup (Fin 3))),
    IsProductOfCommutators k z := by
  rintro ⟨k, hk⟩
  obtain ⟨z, hz, h⟩ := autFreeGroupCommutatorLengthUnbounded_holds 3 le_rfl k
  exact h (hk z hz)

-- Only the identity is a product of no commutators.
example {G : Type*} [Group G] (z : G) : IsProductOfCommutators 0 z ↔ z = 1 := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    rfl
  · rintro rfl
    exact ⟨[], le_rfl, rfl⟩

-- The statement fails in rank zero, where the automorphism group is trivial.
example : ¬ ∀ n k : ℕ, ∃ z ∈ commutator (MulAut (FreeGroup (Fin n))),
    ¬ IsProductOfCommutators k z := by
  intro h
  obtain ⟨z, -, hz⟩ := h 0 0
  refine hz ⟨[], le_rfl, MulEquiv.ext fun x => ?_⟩
  exact Subsingleton.elim _ _
