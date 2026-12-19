/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompatiblePrimeSquareLattices
import Mathlib.Tactic

#print axioms MathlibExt.NumberTheory.incompatible_prime_square_lattices

open MathlibExt.NumberTheory

-- At `p = 2`: `(1,0)` lies in `L 0` but not `L 2`, `(1,2)` lies in `L 2` but not `L 0`, both
-- quotients are `ZMod 4`, and the standard basis with separate scale factors does not align
-- both lattices.
example : ∃ L : ℤ → AddSubgroup (ℤ × ℤ),
    ((1, 0) : ℤ × ℤ) ∈ L 0 ∧ ((1, 0) : ℤ × ℤ) ∉ L 2 ∧
    ((1, 2) : ℤ × ℤ) ∈ L 2 ∧ ((1, 2) : ℤ × ℤ) ∉ L 0 ∧
    Nonempty (((ℤ × ℤ) ⧸ L 0) ≃+ ZMod 4) ∧ Nonempty (((ℤ × ℤ) ⧸ L 2) ≃+ ZMod 4) ∧
    ¬∀ t ∈ ({0, 2} : Set ℤ), ∃ r s : ℤ, ∀ X : ℤ × ℤ, X ∈ L t ↔ ∃ i j : ℤ,
      X = (r * i * 1 + s * j * 0, r * i * 0 + s * j * 1) := by
  obtain ⟨L, mem, quot, no⟩ := incompatible_prime_square_lattices 2 Nat.prime_two
  refine ⟨L, (mem 0 1 0).mpr (by norm_num), fun h => ?_, (mem 2 1 2).mpr (by norm_num),
    fun h => ?_, quot 0, quot 2, fun H => no ⟨(1, 0), (0, 1), by norm_num, ?_⟩⟩
  · have := (mem 2 1 0).mp h; norm_num at this
  · have := (mem 0 1 2).mp h; norm_num at this
  · simpa using H
