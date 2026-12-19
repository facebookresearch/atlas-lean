/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LiouvilleExponentGapSeries
import Mathlib.Tactic

open Filter

-- A factorial subsequence, in a base other than the one in the source.
example : Liouville (∑' k : ℕ, ((3 : ℝ)⁻¹) ^ ((k + 1).factorial)) := by
  apply liouville_of_exponent_gaps (b := 3) (a := fun k ↦ (k + 1).factorial) (by decide)
  · apply strictMono_nat_of_lt_succ; intro n
    rw [Nat.factorial_succ (n + 1)]
    nlinarith [Nat.factorial_pos (n + 1)]
  · decide
  · have eq : (fun k : ℕ ↦ (((k + 1 + 1).factorial : ℕ) : ℝ) / (k + 1).factorial) =
        fun k : ℕ ↦ (k : ℝ) + 2 := by
      funext k; rw [Nat.factorial_succ (k + 1)]; push_cast
      field_simp; ring
    rw [eq]; exact tendsto_natCast_atTop_atTop.atTop_add (by apply tendsto_const_nhds)
