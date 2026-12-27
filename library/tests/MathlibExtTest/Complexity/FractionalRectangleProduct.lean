/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FractionalRectangleProduct
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Classical in
example (k : ℕ) := fractional_rectangle_product (fun (_ _ : Unit) => true)
  (fun _ : Unit => (univ : Finset Unit)) (fun _ : Unit => (univ : Finset Unit)) (fun _ => 1)
  (fun _ => 1) (by simp) (by simp) (by simp) (by simp) (by simp)
  (by intro U V _; have u := card_le_univ U; have v := card_le_univ V
      simpa using mul_le_mul (show (U.card:ℝ) ≤ 1 by exact_mod_cast u)
        (show (V.card:ℝ) ≤ 1 by exact_mod_cast v) (Nat.cast_nonneg _) zero_le_one)
  (by simp) k
