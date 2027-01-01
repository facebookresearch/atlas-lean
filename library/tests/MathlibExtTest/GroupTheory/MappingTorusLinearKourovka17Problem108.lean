/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MappingTorusLinearKourovka17Problem108
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Tests for the linearity of Sapir's group

The defining relations; two homomorphisms which show that `t` has infinite order and that `a` and
`b` do not commute; and the theorem applied to these elements: some integral representation sends
`t` to a matrix of infinite order and `a`, `b` to matrices which do not commute.
-/

namespace MathlibExt.GroupTheory.MappingTorusLinearKourovka17Problem108Wanted

/-- The generators of Sapir's group. -/
private abbrev gen (i : Fin 3) : SapirGroup := PresentedGroup.of i

/-- The defining relations: `t⁻¹ a t = a b` and `t⁻¹ b t = b a`. -/
example : (gen 2)⁻¹ * gen 0 * gen 2 = gen 0 * gen 1 ∧
    (gen 2)⁻¹ * gen 1 * gen 2 = gen 1 * gen 0 := by
  constructor <;> rw [← mul_inv_eq_one] <;> exact PresentedGroup.one_of_mem (by simp)

/-- The exponent sum of `t`. -/
private def exponent : SapirGroup →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := ![1, 1, Multiplicative.ofAdd 1])
    (by rintro r (rfl | rfl) <;> simp)

/-- A homomorphism from Sapir's group to the symmetric group on four letters. -/
private def quotient : SapirGroup →* Equiv.Perm (Fin 4) :=
  PresentedGroup.toGroup (f := ![c[1, 2, 3], c[0, 3, 2], c[0, 2, 1, 3]])
    (by rintro r (rfl | rfl) <;> simp <;> decide)

private theorem pow_ne_one {n : ℕ} (hn : n ≠ 0) : gen 2 ^ n ≠ 1 := by
  intro h
  have h := congrArg exponent h
  rw [map_pow, map_one, show exponent (gen 2) = Multiplicative.ofAdd 1 from
    PresentedGroup.toGroup.of _, ← ofAdd_nsmul] at h
  exact hn (by simpa using congrArg Multiplicative.toAdd h)

private theorem mul_ne_mul : gen 0 * gen 1 ≠ gen 1 * gen 0 := by
  intro h
  have h := congrArg quotient h
  rw [map_mul, map_mul, show quotient (gen 0) = c[1, 2, 3] from PresentedGroup.toGroup.of _,
    show quotient (gen 1) = c[0, 3, 2] from PresentedGroup.toGroup.of _] at h
  exact absurd h (by decide)

/-- An integral representation in which `t` has infinite order and `a`, `b` do not commute. -/
example : ∃ n : ℕ, ∃ f : SapirGroup →* Matrix.GeneralLinearGroup (Fin n) ℤ,
    (∀ k : ℕ, k ≠ 0 → f (gen 2) ^ k ≠ 1) ∧ f (gen 0) * f (gen 1) ≠ f (gen 1) * f (gen 0) := by
  obtain ⟨n, f, hf⟩ := sapirGroupIntegerLinear_holds
  refine ⟨n, f, fun k hk h => pow_ne_one hk (hf ?_), fun h => mul_ne_mul (hf ?_)⟩
  · rw [map_pow, h, map_one]
  · rw [map_mul, map_mul, h]

end MathlibExt.GroupTheory.MappingTorusLinearKourovka17Problem108Wanted
