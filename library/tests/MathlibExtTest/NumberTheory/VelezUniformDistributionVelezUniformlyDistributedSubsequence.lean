/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VelezUniformDistributionVelezUniformlyDistributedSubsequence
import Mathlib.Tactic.Ring

/-!
# Tests for uniform distribution along the Vélez stride
-/

open MetaMathlibExt

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- At the prime two the stride is one, so any block of four consecutive integers
-- meets every residue modulo four once.
example (s : ℕ) (x : ℤ) : residueCount (fun i => ((s + i : ℕ) : ℤ)) 4 4 x = 1 := by
  have hw (n : ℕ) : ((n + 2 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) + -1 * (n : ℤ) := by
    push_cast
    ring
  have hu := (uniformlyDistributedMod_two_pow_iff (w := fun n => n) hw (e := 2) le_rfl
    (by decide)).1.mpr (by unfold IsRegularMod; decide)
  obtain ⟨hc, _, htwo⟩ := velez_uniformlyDistributed_subsequence (w := fun n => n) hw
    (p := 2) (e := 2) (by decide) (by decide) hu s
  simp only [htwo rfl, mul_one] at hc
  exact hc x

private def triple (n : ℕ) : ℤ := n * 3 ^ n

private theorem triple_rec (n : ℕ) : triple (n + 2) = 6 * triple (n + 1) + -9 * triple n := by
  simp only [triple, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_add]
  ring

-- The double root three has order four modulo five: the stride is four, and every block
-- of twenty-five terms along it meets every residue modulo twenty-five once.
example (s : ℕ) (x : ℤ) : residueCount (fun i => triple (s + i * 4)) 25 25 x = 1 := by
  have hu := (uniformlyDistributedMod_prime_pow_iff_of_five_le triple_rec
    (p := 5) (e := 2) le_rfl le_rfl (by decide)).1.mpr
    ⟨by decide, by unfold IsRegularMod triple; decide⟩
  obtain ⟨hc, hodd, _⟩ := velez_uniformlyDistributed_subsequence triple_rec (p := 5) (e := 2)
    (by decide) (by decide) hu s
  have hE : orderOf ((6 : ZMod 5) * 2⁻¹) = 4 := by
    rw [show (6 : ZMod 5) * 2⁻¹ = 3 by rw [mul_inv_eq_iff_eq_mul₀ (by decide)]; decide]
    exact (orderOf_eq_iff (by decide)).mpr ⟨by decide, by decide⟩
  rw [(hodd (by decide)).2, Int.cast_ofNat, hE] at hc
  exact hc x
