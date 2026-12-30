/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Coefficient
import Mathlib.Tactic.NormNum

/-! # Unit index and a single shifted polynomial -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example {m : ℕ} (β α : Fin m → ℝ) (l : ℝ) : coeff β α l 1 = 0 :=
  coeff_eq_zero_of_not_prime_pow β α l
    (ArithmeticFunction.vonMangoldt_eq_zero_iff.mp ArithmeticFunction.vonMangoldt_apply_one)

example (l t a : ℝ) :
    poly (m := 1) (fun _ => 1) (fun _ => a) l (Finset.Icc 1 ⌊Real.exp l⌋₊) t =
      logPoly l (t + a) := by
  simp [poly_eq_sum]

example {m : ℕ} (β α : Fin m → ℝ) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊Real.exp 1⌋₊) :
    ‖coeff β α 1 n‖ ^ 2 ≤ varianceTerm β α 2 n := by
  have h := norm_coeff_sq_le β α (l := 1) (L := 1) one_pos le_rfl hn
  norm_num at h
  exact h

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
