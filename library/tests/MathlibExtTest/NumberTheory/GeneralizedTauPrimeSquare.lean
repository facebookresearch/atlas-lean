/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand
import MathlibExt.NumberTheory.GeneralizedTauPrimeSquare

open MetaMathlibExt

-- At degree zero only (0, 0) contributes, so the shifted tau coefficient has residue one.
example (p : ℕ) (hp : p.Prime) (hodd : Odd p) : generalizedTau (p ^ 2 + 1) 1 ≡ 1 [ZMOD p] := by
  simpa [pentagonal_def] using generalizedTau_prime_sq_add_one_succ_modEq p hp hodd 0

-- At degree 18 for p = 3 only (0, -1) contributes, giving sign -1 from the dilated factor.
example : generalizedTau 10 19 ≡ -1 [ZMOD 3] := by
  have h := generalizedTau_prime_sq_add_one_succ_modEq 3 (by decide) (by decide) 18
  refine h.trans ?_
  simp only [Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
  decide

open PowerSeries

-- Independent computation at n = 1: only (r, s) = (1, 0) contributes.
example : generalizedTau 24 2 ≡
    ∑ r ∈ Finset.Icc (-1 : ℤ) 1, ∑ s ∈ Finset.Icc (-1 : ℤ) 1,
      if pentagonal r + 23 * pentagonal s = 1 then ((r + s).negOnePow : ℤ) else 0
    [ZMOD 23] := by
  have htau : generalizedTau 24 2 = -24 := by
    have hEuler : coeff 1 (pentagonalSeries ℤ) = -1 := by
      simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 1
    change generalizedTau ((24 : ℕ) : ℤ) (1 + 1) = -24
    rw [generalizedTau_natCast, coeff_succ_X_mul, coeff_one_pow, hEuler,
      constantCoeff_pentagonalSeries_int]
    norm_num
  rw [htau, show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
  norm_num [pentagonal_def, Int.ModEq]

open scoped Finset

-- In (1 + F)^24 the middle binomial coefficients vanish modulo 23.
-- Here F starts with -X, has no X^23 term, and F^24 has order at least 24.
private theorem tau_twentyfour_mod_twenty_three : generalizedTau 24 24 ≡ -1 [ZMOD 23] := by
  let E := pentagonalSeries ℤ
  let φ := Int.castRingHom (ZMod 23)
  let F := map φ E - 1
  let G := PowerSeries.mk (fun i => coeff (i + 1) F)
  have h0 : coeff 0 E = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries_int]
  have h1 : coeff 1 E = -1 := by
    simpa [E, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 1
  have h23 : coeff 23 E = 0 := by
    rw [show E = expand 1 one_ne_zero E by rw [expand_one_apply],
      coeff_expand_pentagonalSeries 1 one_ne_zero (n := 23) le_rfl]
    simp only [one_mul, Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
      Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
    decide +kernel
  have hF : F = X * G := by
    ext i
    cases i with
    | zero => simp [F, map_sub, coeff_map, coeff_one, h0, φ]
    | succ i => rw [coeff_succ_X_mul, coeff_mk]
  have hG : coeff 0 G = -1 := by
    rw [coeff_mk]
    simp [F, coeff_map, coeff_one, h1, φ]
  have hFlin : coeff 23 F = 0 := by simp [F, coeff_map, coeff_one, h23, φ]
  have hFpow : coeff 23 (F ^ 23) = -1 := by
    rw [hF, mul_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, hG]
    decide
  have hFhigh : coeff 23 (F ^ 24) = 0 := by
    rw [hF, mul_pow, coeff_X_pow_mul', ite_eq_right (by decide)]
  change generalizedTau ((24 : ℕ) : ℤ) (23 + 1) ≡ -1 [ZMOD 23]
  rw [generalizedTau_natCast, coeff_succ_X_mul]
  apply (ZMod.intCast_eq_intCast_iff _ _ 23).mp
  change φ (coeff 23 (E ^ 24)) = (-1 : ZMod 23)
  rw [← coeff_map, map_pow, show map φ E = F + 1 by simp [F], add_pow]
  simp_rw [one_pow, mul_one, map_sum, coeff_mul_natCast]
  rw [Finset.sum_eq_single 23]
  · rw [hFpow]
    decide
  · intro j hj hj23
    rw [Finset.mem_range] at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j ∧ j ≤ 22 ∨ j = 24) with rfl | rfl | hmid | rfl
    · simp [coeff_one]
    · simp [hFlin]
    · have hchoose : ((Nat.choose 24 j : ℕ) : ZMod 23) = 0 := by
        obtain ⟨hlo, hhi⟩ := hmid
        interval_cases j <;> decide
      rw [hchoose, mul_zero]
    · rw [hFhigh, zero_mul]
  · norm_num

-- At n = 23 the pair (0, 1) is the whole support, with sign -1.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
example : generalizedTau 24 24 ≡
    ∑ r ∈ Finset.Icc (-23 : ℤ) 23, ∑ s ∈ Finset.Icc (-23 : ℤ) 23,
      if pentagonal r + 23 * pentagonal s = 23 then ((r + s).negOnePow : ℤ) else 0
    [ZMOD 23] := by
  let I := Finset.Icc (-23 : ℤ) 23
  have hpairs : ((I ×ˢ I).filter (fun x => pentagonal x.1 + 23 * pentagonal x.2 = 23)) = {(0, 1)} := by
    simp only [I, pentagonal_def]
    decide +kernel
  rw [← Finset.sum_product', ← Finset.sum_filter, hpairs, Finset.sum_singleton]
  simpa using tau_twentyfour_mod_twenty_three

-- Client at the first degree reached by a nonconstant term of the dilated series.
example : generalizedTau 24 24 ≡
    ∑ r ∈ Finset.Icc (-23 : ℤ) 23, ∑ s ∈ Finset.Icc (-23 : ℤ) 23,
      if pentagonal r + 23 * pentagonal s = 23 then ((r + s).negOnePow : ℤ) else 0
    [ZMOD 23] :=
  ramanujanTau_succ_modEq_pentagonal_sum_twentythree 23 (by decide)
