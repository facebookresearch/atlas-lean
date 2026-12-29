/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Short
import Mathlib.Tactic

open Finset Real MetaMathlibExt.SmoothShiftedPrimes

-- The first factor has only the term m = 1, a unit for any prime modulus.
example {p : ℕ} (hp : p.Prime) (N : ℕ) :
    |box 1 N (fun m ↦ if m = 1 then 1 else 0) (fun _ ↦ 1) (errorWeight {p})| ≤
      4 * (p : ℝ) * 1 * (max (log p) 1) ^ 3 := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply short_le (P := p) (by simp [hp]) h.le (le_max_left ..) zero_le_one h
  · intro m hm
    simp [ne_of_gt (show 1 < m by exact_mod_cast hm)]
  · intro m _
    split <;> simp [zero_le_one.trans (le_max_right (log p) 1)]
  · exact monotone_const
  · exact zero_le_one
  · exact le_max_right ..
