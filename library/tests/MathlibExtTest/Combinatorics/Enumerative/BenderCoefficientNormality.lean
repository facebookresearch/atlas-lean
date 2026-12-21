/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.BenderCoefficientNormality
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum

/-! # Moments with a zero root, and the fair-binomial normal limit -/

open MetaMathlibExt Polynomial Filter Topology ProbabilityTheory Finset

-- The factor X contributes one success with certainty. The other succeeds with probability 1/4.
example :
    let a := (X * (X + C 3) : ℝ[X]).coeff
    (∑ k ∈ range 3, (k : ℝ) * a k) / (∑ k ∈ range 3, a k) = 5 / 4 ∧
      (∑ k ∈ range 3, ((k : ℝ) - 5 / 4) ^ 2 * a k) / (∑ k ∈ range 3, a k) = 3 / 16 := by
  let r (n : ℕ) (i : Fin n) : ℝ := if i.val = 0 then 0 else 3
  have h := (bender_asymptotic_normality r (fun n i => by simp [r]; split <;> norm_num)).1 2
  norm_num only [Fin.prod_univ_two, Fin.sum_univ_two, r, Fin.val_zero, Fin.val_one, ite_true,
    ite_false, map_zero, add_zero] at h
  exact h

-- Equal roots at -1 give the fair-binomial distribution, with variance n/4 tending to infinity.
example (x : ℝ) : Tendsto (fun n : ℕ =>
    (∑ k ∈ (range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ n / 2 + x * √(n / 4 : ℝ)),
      (n.choose k : ℝ)) / 2 ^ n) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have h := (bender_asymptotic_normality (fun n (_ : Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one)).2
  have v (n : ℕ) : (∑ _ : Fin n, (1 : ℝ) / (1 + 1) ^ 2) = (n : ℝ) / 4 := by simp; ring
  have m (n : ℕ) : (∑ _ : Fin n, (1 : ℝ) / (1 + 1)) = (n : ℝ) / 2 := by simp; ring
  have growth := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hn := h (by simpa only [v] using growth) x
  have denom (n : ℕ) : (∑ k ∈ range (n + 1), (n.choose k : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  simpa only [map_one, prod_const, card_univ, Fintype.card_fin, coeff_X_add_one_pow,
    v, m, denom] using hn
