/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.BasisCodes
import Mathlib.Tactic

/-!
# Finite base of the recurrence at five, seven and eleven

Each calculation is a Boolean test of Fourier rows modulo the
prime square. At eleven we split the 55 positive inputs into five
blocks, each checking both twists.
-/

open PowerSeries UpperHalfPlane

namespace MathlibExt.PartitionCongruences

open Packed

/-- Five is prime. -/
public local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Seven is prime. -/
public local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
attribute [local instance] primeEleven

/-- At five the family of eta quotient powers meets all the finite
gain conditions. -/
public theorem base_five : Base 5 (fun m ↦ (Eta.quotient 5 ^ 6) ^ m) := by
  have : Fact ((5 : ℕ) ≤ 11) := ⟨by decide⟩
  refine base_of_rows (Or.inl rfl) twists.1 (family_five _)
    ((eta_jet (p := 5) (n := 36) (by decide) 25).up 1)
    (b := powerCode 5 6) (fun n hn ↦ power_jet 6 (hn.trans (by decide))) ?_ ?_
  · decide +kernel
  · decide +kernel

/-- At seven the family of eta quotient powers meets all the finite
gain conditions. -/
public theorem base_seven : Base 7 (fun m ↦ (Eta.quotient 7 ^ 4) ^ m) := by
  have : Fact ((7 : ℕ) ≤ 11) := ⟨by decide⟩
  refine base_of_rows (Or.inr (Or.inl rfl)) twists.2.1 (family_seven _)
    ((eta_jet (p := 7) (n := 64) (by decide) 49).up 2)
    (b := powerCode 7 4) (fun n hn ↦ power_jet 4 (hn.trans (by decide))) ?_ ?_
  · decide +kernel
  · decide +kernel

private def test := row 11 twistBlock elevenCode

set_option maxHeartbeats 12000000 in
-- The kernel reduces 22 rows with inputs of length 628.
private theorem block₂ : rows test 2 11 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
-- The kernel reduces 22 rows with inputs of length 628.
private theorem block₁₃ : rows test 13 11 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
-- The kernel reduces 22 rows with inputs of length 628.
private theorem block₂₄ : rows test 24 11 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
-- The kernel reduces 22 rows with inputs of length 628.
private theorem block₃₅ : rows test 35 11 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
-- The kernel reduces 22 rows with inputs of length 628.
private theorem block₄₆ : rows test 46 11 = true := by decide +kernel

/-- At eleven there is a pole family over the local ring satisfying
all the finite gain conditions. -/
public theorem base_eleven :
    ∃ (F : ℕ → ℍ → ℂ) (A : ℕ → ℂ⟦X⟧), Family (integral 11) 11 F A ∧ Base 11 F := by
  have hs : (3000 : ℂ)⁻¹ ∈ integral 11 := by
    exact_mod_cast inverse_mem (p := 11) (n := 3000) (by decide) (by decide)
  obtain ⟨x, y, F, h, hx, hy⟩ := Eleven.family _ hs
  obtain ⟨a, b, c, d, e⟩ := eleven_prefixes h hx hy
  refine ⟨F, _, h, base_of_rows (Or.inr (Or.inr rfl)) twists.2.2 h e (b := elevenCode)
    (fun _ hn ↦ eleven_jet a b c d hn) ?_ ?_⟩
  · decide +kernel
  · exact rows_add (rows_add (rows_add (rows_add block₂ block₁₃) block₂₄) block₃₅) block₄₆

end MathlibExt.PartitionCongruences
