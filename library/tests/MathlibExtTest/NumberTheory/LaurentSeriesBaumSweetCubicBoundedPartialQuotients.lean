/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LaurentSeriesBaumSweetCubicBoundedPartialQuotients
import Mathlib.Tactic.ComputeDegree

/-!
# A quadratic substitution in the Baum–Sweet cubic

The denominator-cleared equation for `p = X² + 1` gives a single cutoff for the
supports of all partial quotients, including the zeroth.
-/

namespace MathlibExtTest.NumberTheory

open MetaMathlibExt

example (f : LaurentSeries (ZMod 2))
    (hf : polyToLaurentInv (Polynomial.X ^ 2 + 1) * (f ^ 3 + 1) + f = 0) :
    ∃ B : ℤ, ∀ n, (laurentPartialQuotient f n).support ⊆ {m | -B ≤ m} := by
  let p : Polynomial (ZMod 2) := Polynomial.X ^ 2 + 1
  have hp : 1 ≤ p.natDegree := by
    have hd : p.natDegree = 2 := by unfold p; compute_degree!
    omega
  have hn : p ≠ 0 := by intro h; simp [h] at hp
  have he := polyToLaurentInv_ne_zero p hn
  have hroot : f ^ 3 + (polyToLaurentInv p)⁻¹ * f + 1 = 0 := by
    apply mul_left_cancel₀ he
    rw [mul_zero, mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ he, one_mul, mul_one]
    linear_combination hf
  obtain ⟨B, hB⟩ := baumSweet_cubic_boundedPartialQuotients p hp f hroot
  exact ⟨B, fun n m hm => le_of_not_gt fun h => hm (hB n m h)⟩

end MathlibExtTest.NumberTheory
