/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PairingDivisible

set_option autoImplicit false

-- The theorem as stated, from the public importing-client API.
example {M N T : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    (P : M →+ N →+ T) (D : AddSubgroup M) (hN : IsAddTorsion N)
    (hD : ∀ x ∈ D, ∀ n : ℕ, 0 < n → ∃ y : M, n • y = x) :
    ∀ a ∈ D, ∀ a' : N, P a a' = 0 :=
  P.pairing_eq_zero_of_mem_divisible D hN hD

-- A subgroup that is divisible within itself satisfies the hypothesis.
example {M N T : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    (P : M →+ N →+ T) (D : AddSubgroup M) (hN : IsAddTorsion N)
    (hD : ∀ x ∈ D, ∀ n : ℕ, 0 < n → ∃ y ∈ D, n • y = x) :
    ∀ a ∈ D, ∀ a' : N, P a a' = 0 :=
  P.pairing_eq_zero_of_mem_divisible D hN fun x hx n hn =>
    (hD x hx n hn).imp fun _ hy => hy.2

-- The second slot, through `P.flip`: if `M` is torsion, a subgroup of `N` whose elements are
-- divisible in `N` is killed.
example {M N T : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    (P : M →+ N →+ T) (D' : AddSubgroup N) (hM : IsAddTorsion M)
    (hD' : ∀ x ∈ D', ∀ n : ℕ, 0 < n → ∃ y : N, n • y = x) :
    ∀ a' ∈ D', ∀ a : M, P a a' = 0 := by
  intro a' ha' a
  rw [← AddMonoidHom.flip_apply P a a']
  exact P.flip.pairing_eq_zero_of_mem_divisible D' hM hD' a' ha' a

#print axioms AddMonoidHom.pairing_eq_zero_of_mem_divisible
