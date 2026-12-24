/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.MembershipOperations

/-!
# Tests for membership in ideal operations
-/

variable {R : Type*} [CommRing R] (I J : Ideal R)

example {a b : R} (ha : a ∈ I) (hb : b ∈ J) : a + b ∈ I + J :=
  (Ideal.mem_add_inf_mul_iff I J _).1.mpr ⟨a, ha, b, hb, rfl⟩

example {x : R} (hx : x ∈ I ⊓ J) : x ∈ I ∧ x ∈ J :=
  (Ideal.mem_add_inf_mul_iff I J x).2.1.mp hx

example : (0 : R) ∈ I * J :=
  (Ideal.mem_add_inf_mul_iff I J 0).2.2.mpr ⟨0, Fin.elim0, Fin.elim0, by simp⟩

example (x : R) (hx : x ∈ I * J) :
    ∃ (n : ℕ) (a : Fin n → I) (b : Fin n → J), ∑ i, (a i : R) * (b i : R) = x :=
  (Ideal.mem_add_inf_mul_iff I J x).2.2.mp hx
