/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.FixedListJohnsonRadius
import Mathlib.Tactic

open Finset MathlibExt.Combinatorics.Coding.JohnsonBound
open MathlibExt.Combinatorics.Coding.ListDecoding

-- With d=4, n=8, q=2 and budget 3 the square-root radius is exactly 2.
example (C : Finset (Fin 8 → Bool))
    (hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 4 ≤ hammingDist a b) : IsListDecodable C 1 3 := by
  apply isListDecodable_fixedRadius C (by decide) (by decide) hc
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  norm_num [johnsonRadius, hs]

-- At equality, four unit vectors at pairwise distance two all lie in the radius-one
-- ball about zero. With length four and budget three, that radius is the boundary.
private def u (i : Fin 4) (j : Fin 4) : Bool := decide (j = i)
private def C := (univ : Finset (Fin 4)).image u
example : (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ hammingDist a b) ∧
    (C.filter (fun c ↦ hammingDist (fun _ ↦ false) c ≤ 1)).card = 4 := by decide +kernel
example : ¬ IsListDecodable C 1 3 := by
  intro h
  have h0 := h (fun _ ↦ false)
  have hc : (C.filter (fun c ↦ hammingDist (fun _ ↦ false) c ≤ 1)).card = 4 := by decide +kernel
  omega
