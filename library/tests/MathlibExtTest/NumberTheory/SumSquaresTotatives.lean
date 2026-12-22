/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumSquaresTotatives
import Mathlib.Tactic

open Finset

-- Twelve has positive correction and a radical strictly smaller than the modulus.
example : (∑ j ∈ range 12 with j.Coprime 12, (j : ℤ) ^ 2) = 196 := by
  have H := Nat.sum_sq_totatives (by decide : 1 < 12)
  rw [Nat.radical_eq_prod_primeFactors] at H
  have he : (12 : ℕ).primeFactors = {2,3} := by decide +kernel
  rw [he, show Nat.totient 12 = 4 by decide +kernel] at H
  norm_num at H; omega

-- A single prime factor gives a negative correction.
example : (∑ j ∈ range 9 with j.Coprime 9, (j : ℤ) ^ 2) = 159 := by
  have H := Nat.sum_sq_totatives (by decide : 1 < 9)
  rw [Nat.radical_eq_prod_primeFactors, show (9 : ℕ).primeFactors = {3} by decide +kernel,
    show Nat.totient 9 = 6 by decide +kernel] at H
  norm_num at H; omega
