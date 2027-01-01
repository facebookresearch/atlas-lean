/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Combinatorics.SimpleGraph.MaximalIndependentSets

/-! # A product bound for positive multiplicities -/

namespace Finset

private lemma cube_le_three_pow (k : ℕ) : k ^ 3 ≤ 3 ^ k := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg k)
    (MetaMathlibExt.MaximalIndependentSets.nat_le_three_rpow k) 3
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.rpow_natCast] at h
  exact_mod_cast h

/-- For $r$ positive integers $m_i$ with sum $d$, their product is at most
$3^{\min\{d,2d-2r\}/3}$, with the exponent taken in the reals.

Source: [P. Escorcielo and D. Perrucci, *On the Davenport–Mahler bound*
(arXiv:1606.06572v1, Lemma 8, p. 3)][escorcielo2016davenportv1] (not read; unverified).

Source: [P. Escorcielo and D. Perrucci, *On the Davenport–Mahler bound*
(*Journal of Complexity* **41** (2017), 72–81)][escorcielo2017davenport] (not read; unverified). -/
public lemma prod_le_three_rpow_of_sum_eq {r d : ℕ} (m : Fin r → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hd : ∑ i, m i = d) :
    ∏ i, (m i : ℝ) ≤ (3 : ℝ) ^ (min (d : ℝ) (2 * d - 2 * r) / 3) := by
  have hrd : r ≤ d := by
    simpa [hd] using sum_le_sum (s := univ) (fun i _ => hm i)
  have hsum : ∑ i, (2 * m i - 2) = 2 * d - 2 * r := by
    rw [sum_tsub_distrib _ (fun i _ => by have := hm i; omega), ← mul_sum, hd,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm r]
  -- Each unit factor consumes no exponent. The other factors use the cube bound.
  have hpow : (∏ i, m i) ^ 3 ≤ 3 ^ min d (2 * d - 2 * r) := by
    calc
      _ = ∏ i, m i ^ 3 := (prod_pow _ _ _).symm
      _ ≤ ∏ i, 3 ^ min (m i) (2 * m i - 2) := by
        apply prod_le_prod
        intro i _
        have hi := hm i
        by_cases h : m i = 1
        · simp [h]
        rw [min_eq_left (by omega : m i ≤ 2 * m i - 2)]
        exact cube_le_three_pow _
      _ = 3 ^ ∑ i, min (m i) (2 * m i - 2) := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_min
        ((sum_le_sum fun _ _ => min_le_left _ _).trans_eq hd)
        ((sum_le_sum fun _ _ => min_le_right _ _).trans_eq hsum))
  have hcast : ((2 * d - 2 * r : ℕ) : ℝ) = 2 * (d : ℝ) - 2 * r := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ← hcast, ← Nat.cast_min, Real.rpow_natCast]
  exact_mod_cast hpow

end Finset
