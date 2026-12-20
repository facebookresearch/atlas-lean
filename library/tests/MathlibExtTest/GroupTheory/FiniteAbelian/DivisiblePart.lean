/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FiniteAbelian.DivisiblePart
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false

-- The theorem as stated, from the public importing-client API.
example {M : Type*} [AddCommGroup M] (D : AddSubgroup M) [Finite (M ⧸ D)] (m : ℕ)
    (hm : ∀ z : M ⧸ D, ∃ n : ℕ, m ^ n • z = 0) {x : M}
    (hx : ∀ n : ℕ, ∃ y : M, m ^ n • y = x) : x ∈ D :=
  AddSubgroup.mem_of_forall_exists_pow_nsmul_eq D m hm hx

-- With `D = ⊥`: in a finite abelian group killed elementwise by powers of `m`, an element that
-- is divisible by every power of `m` is zero.
example {G : Type*} [AddCommGroup G] [Finite G] (m : ℕ)
    (hm : ∀ z : G, ∃ n : ℕ, m ^ n • z = 0) {x : G}
    (hx : ∀ n : ℕ, ∃ y : G, m ^ n • y = x) : x = 0 := by
  have : Finite (G ⧸ (⊥ : AddSubgroup G)) :=
    Finite.of_equiv G QuotientAddGroup.quotientBot.toEquiv.symm
  have hm' : ∀ z : G ⧸ (⊥ : AddSubgroup G), ∃ n : ℕ, m ^ n • z = 0 := by
    intro z
    obtain ⟨n, hn⟩ := hm (QuotientAddGroup.quotientBot z)
    refine ⟨n, QuotientAddGroup.quotientBot.injective ?_⟩
    rw [map_nsmul, hn, map_zero]
  exact AddSubgroup.mem_bot.1 (AddSubgroup.mem_of_forall_exists_pow_nsmul_eq ⊥ m hm' hx)

#print axioms AddSubgroup.mem_of_forall_exists_pow_nsmul_eq
