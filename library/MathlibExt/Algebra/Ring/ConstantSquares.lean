/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Localization.Integer

/-! # Descent of representations of minus one by rational function squares -/

open Finset Polynomial
open scoped nonZeroDivisors

namespace ConstantSquares

variable {K : Type*} [Field K] {n : ℕ}

private theorem pivot (p : Fin (n + 1) → K[X]) (hne : p 0 ≠ 0) (hz : ∑ i, p i ^ 2 = 0) :
    ∃ c : Fin n → K, ∑ i, c i ^ 2 = -1 := by
  classical
  -- A zero polynomial can tie a nonzero constant in natural degree.
  let s := univ.filter fun i => p i ≠ 0
  have hs : s.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => (p i).natDegree) hs
  let d := (p j).natDegree
  have hd (i) : (p i).natDegree ≤ d := by
    by_cases h : p i = 0
    · simp [h]
    exact hmax i (mem_filter.mpr ⟨mem_univ _, h⟩)
  let a (i) := (p i).coeff d
  have hj' : a j ≠ 0 := leadingCoeff_ne_zero.mpr (mem_filter.mp hj).2
  have ha : ∑ i, a i ^ 2 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff (2 * d)) hz
    simp only [finsetSum_coeff, coeff_zero] at h
    exact (sum_congr rfl fun i _ => (coeff_pow_of_natDegree_le (m := 2) (hd i)).symm).trans h
  -- The nonzero coefficient may come from any entry, not necessarily the first one.
  rw [Fin.sum_univ_succAbove _ j] at ha
  refine ⟨fun i => a (j.succAbove i) / a j, ?_⟩
  simp only [div_pow, ← Finset.sum_div, div_eq_iff (pow_ne_zero 2 hj'), neg_one_mul]
  exact eq_neg_of_add_eq_zero_right ha

private theorem clear_denominators (r : Fin n → FractionRing K[X]) (hr : ∑ i, r i ^ 2 = -1) :
    ∃ p : Fin (n + 1) → K[X], p 0 ≠ 0 ∧ ∑ i, p i ^ 2 = 0 := by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (K[X])⁰ r
  let φ := algebraMap K[X] (FractionRing K[X])
  simp only [Algebra.smul_def] at hq
  change ∀ i, ∃ p : K[X], φ p = φ q * r i at hq
  choose p hp using hq
  refine ⟨Fin.cons (q : K[X]) p, nonZeroDivisors.coe_ne_zero q, ?_⟩
  apply IsFractionRing.injective K[X] (FractionRing K[X])
  change φ _ = φ _
  rw [Fin.sum_univ_succ, map_add, map_sum, map_zero]
  simp only [Fin.cons_zero, Fin.cons_succ, map_pow, hp, mul_pow, ← Finset.mul_sum, hr,
    mul_neg_one, add_neg_cancel]

/-- Let `K` be a field and let `n` be a natural number. If minus one is a sum of `n` squares in
the fraction field of `K[X]`, then it is a sum of `n` squares in `K`. Zero summands are allowed.
The cited paper states `char K ≠ 2` and `n ≥ 1`; the descent holds without those restrictions
(at `n = 0`, the premise `0 = -1` is impossible in a field).

Source: [Yong Hu, *The Pythagoras number and the u-invariant of Laurent series fields in several
variables* (arXiv:1303.1005v2, fixed-length consequence of (2.1), p. 3, and the first display
of (2.2)(5), p. 4)][hu2015pythagoras] (not read; unverified).

Source: [Yong Hu, *The Pythagoras number and the u-invariant of Laurent series fields in several
variables* (Journal of Algebra 426 (2015), 243–258)][hu2015pythagoras] (not read; unverified). -/
public theorem descend (K : Type*) [Field K] (n : ℕ)
    (r : Fin n → FractionRing K[X]) (hr : ∑ i, r i ^ 2 = -1) :
    ∃ c : Fin n → K, ∑ i, c i ^ 2 = -1 := by
  obtain ⟨p, hne, hz⟩ := clear_denominators r hr
  exact pivot p hne hz

end ConstantSquares
