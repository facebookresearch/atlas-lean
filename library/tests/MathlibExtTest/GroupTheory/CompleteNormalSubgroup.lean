/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CompleteNormalSubgroup
import Mathlib.GroupTheory.Complement

/-!
# The centralizer as a complement, and a normal subgroup of order two

In the cyclic group of order four, the subgroup of order two has nontrivial center, and it lies in
its own centralizer.
-/

variable {E : Type*} [Group E] (N : Subgroup E) [N.Normal]

example (hZ : Subgroup.center N = ⊥) (hinn : ∀ φ : MulAut N, ∃ a : N, φ = MulAut.conj a) :
    N.IsComplement' (Subgroup.centralizer (N : Set E)) := by
  obtain ⟨-, h1, h2, -⟩ := N.exists_mulEquiv_prod_centralizer_of_complete hZ hinn
  exact Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr h1) h2

example (hZ : Subgroup.center N = ⊥) (hinn : ∀ φ : MulAut N, ∃ a : N, φ = MulAut.conj a) :
    Nonempty (E ≃* N × Subgroup.centralizer (N : Set E)) := by
  obtain ⟨-, -, -, ⟨e, -⟩, -⟩ := N.exists_mulEquiv_prod_centralizer_of_complete hZ hinn
  exact ⟨e.symm⟩

example : let N := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    N ⊓ Subgroup.centralizer (N : Set (Multiplicative (ZMod 4))) ≠ ⊥ := by
  intro N h
  have h1 : Multiplicative.ofAdd (2 : ZMod 4) ∈ N ⊓ Subgroup.centralizer N :=
    ⟨Subgroup.mem_zpowers _, Subgroup.mem_centralizer_iff.mpr fun _ _ => mul_comm _ _⟩
  rw [h, Subgroup.mem_bot] at h1
  exact absurd h1 (by decide)
