/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteFieldLine.PrimeSieve

/-!
# Tests for the finite field line sieve
-/

open MetaMathlibExt MetaMathlibExt.FiniteFieldLine Polynomial

/-- A linear prime contributes to the moment in degree two via its square. -/
example : (X : (ZMod 2)[X]) ∈ primeSlice (ZMod 2) 2 := by
  exact (mem_primeSlice (by decide)).mpr ⟨monic_X, irreducible_X, by simp⟩

/-- The empty sieve includes the line through zero over the two-element field. -/
example : ∃ a : ZMod 2, IsPrimitiveRoot (a + 1) 1 := by
  have h := mem_lineProblem_of_prime_sieve (q := 2) (n := 1) ∅ (by simp) (by simp)
    (by norm_num) (ZMod 2) (ZMod 2) (ZMod.card _) (Module.finrank_self _) 1 1 one_ne_zero
    one_ne_zero (Subsingleton.elim _ _)
  rw [ZMod.card] at h
  obtain ⟨a, ha⟩ := h
  rw [mul_one] at ha
  exact ⟨a, ha⟩

local instance prime127 : Fact (Nat.Prime 127) := ⟨by decide⟩

/-- In degree two over the field of 127 elements, sieve by 3 and 7 and keep 2 in the core.
The line is a generating translate of the base field. -/
example (L : Type) [Field L] [Fintype L] [Algebra (ZMod 127) L]
    (hL : Module.finrank (ZMod 127) L = 2) :
    ∃ θ : L, IntermediateField.adjoin (ZMod 127) {θ} = ⊤ ∧
      ∃ a : ZMod 127, IsPrimitiveRoot (algebraMap (ZMod 127) L a + θ) (Fintype.card L - 1) := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element (ZMod 127) L
  have hn : θ ≠ 0 := by
    intro h
    have he := (IntermediateField.finrank_adjoin_simple_eq_one_iff
      (F := ZMod 127) (α := θ)).mpr (by rw [h]; exact zero_mem _)
    rw [hθ, IntermediateField.finrank_top', hL] at he
    contradiction
  have hp : (127 ^ 2 - 1 : ℕ).primeFactors = {2, 3, 7} := by
    rw [show (127 ^ 2 - 1 : ℕ) = 2 ^ 8 * 3 ^ 2 * 7 by decide,
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_seven.primeFactors]
    decide
  refine ⟨θ, hθ, ?_⟩
  have h := mem_lineProblem_of_prime_sieve (q := 127) (n := 2) {3, 7} (by rw [hp]; decide)
    (by norm_num [Finset.sum_insert]) (by rw [hp]; norm_num [Finset.sum_insert])
    (ZMod 127) L (ZMod.card _) hL θ 1 hn one_ne_zero (by rw [div_one]; exact hθ)
  simpa only [mul_one] using h
