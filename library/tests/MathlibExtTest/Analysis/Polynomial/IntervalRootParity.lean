/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.IntervalRootParity
import Mathlib.Tactic.NormNum

/-! # Repeated interior roots, an excluded endpoint, and the monic exercise -/

open Polynomial Set

namespace IntervalRootParityTest

-- The double root of X² does not force opposite signs across zero.
example : ¬ Odd ((X ^ 2 : ℝ[X]).roots.countP (fun r ↦ (-1 : ℝ) < r ∧ r < 1)) := by
  rw [odd_roots_countP_Ioo_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- Odd multiplicity includes a triple root; the theorem does not assert a simple root.
example : ∃ r ∈ Ioo (-1 : ℝ) 1, (X ^ 3 : ℝ[X]).IsRoot r ∧ Odd ((X ^ 3 : ℝ[X]).rootMultiplicity r) :=
  exists_odd_rootMultiplicity_Ioo_of_mul_neg (by norm_num) (by norm_num)

-- An odd count on a translated interval detects opposite endpoint signs.
example (p : ℝ[X]) (ha : p.eval 1 ≠ 0) (hb : p.eval 4 ≠ 0)
    (hn : Odd (p.roots.countP (fun r ↦ 1 < r ∧ r < 4))) : p.eval 1 * p.eval 4 < 0 :=
  (odd_roots_countP_Ioo_iff (by norm_num) ha hb).mp hn

-- With an endpoint root the strict sign test can fail: X(X−1) has one root in (0,2).
example : let p : ℝ[X] := X * (X - C 1)
          Odd (p.roots.countP (fun r ↦ 0 < r ∧ r < 2)) ∧ p.eval 0 * p.eval 2 = 0 := by
  dsimp only
  constructor
  · rw [roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)), roots_X, roots_X_sub_C]
    norm_num [Multiset.countP_add, Multiset.countP_eq_card_filter, Multiset.filter_singleton]
  · simp

-- The positive-leading even-degree polynomial 2(X² − 9) is negative at 1, so 1 lies between two
-- roots of odd multiplicity.
example : let p : ℝ[X] := C 2 * (X ^ 2 - C 9)
          ∃ l r : ℝ, l < 1 ∧ 1 < r ∧ p.IsRoot l ∧ Odd (p.rootMultiplicity l) ∧
            p.IsRoot r ∧ Odd (p.rootMultiplicity r) := by
  dsimp only
  apply exists_odd_roots_straddling_of_eval_neg
  · rw [natDegree_C_mul (by norm_num), natDegree_X_pow_sub_C]; decide
  · rw [natDegree_C_mul (by norm_num), natDegree_X_pow_sub_C]; decide
  · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow_sub_C (by decide)]; norm_num
  · norm_num

-- Lebl I Exercise 3.3.6: a monic polynomial of positive even degree that is negative at zero has
-- two distinct real roots.
example (p : ℝ[X]) (hm : p.Monic) (hd : 0 < p.natDegree) (he : Even p.natDegree)
    (h₀ : p.eval 0 < 0) : ∃ l r : ℝ, l ≠ r ∧ p.IsRoot l ∧ p.IsRoot r := by
  obtain ⟨l, r, hl, hr, hpl, _, hpr, _⟩ :=
    exists_odd_roots_straddling_of_eval_neg hd he (hm.leadingCoeff ▸ zero_lt_one) h₀
  exact ⟨l, r, (hl.trans hr).ne, hpl, hpr⟩

end IntervalRootParityTest
