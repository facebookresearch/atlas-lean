/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsDerangementPolynomial
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Tests for the real zeros of the derangement cycle polynomial -/

namespace MathlibExtTest.Combinatorics.Enumerative.FixedPointsKPermutationsDerangementPolynomial

open MetaMathlibExt Polynomial

-- At the smallest allowed `n = 2`, the polynomial is `D₂(x) = d(3, 1) + d(4, 2) x`, where
-- `d(3, 1)` counts the 3-cycles of three points and `d(4, 2)` the products of two disjoint
-- transpositions of four points.
example : (C (kPermFixedPointCount 3 1 0 : ℝ) + C (kPermFixedPointCount 4 2 0 : ℝ) * X).Splits := by
  have h := derangementCyclePolynomial_real_roots (n := 2) le_rfl
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at h
  simpa using h

-- For `n = 3`, `D₃(x) = d(4, 1) + d(5, 2) x + d(6, 3) x ^ 2`; a real zero of the quadratic forces
-- a nonnegative discriminant, so `4 d(4, 1) d(6, 3) ≤ d(5, 2) ^ 2`.
example : 4 * (kPermFixedPointCount 4 1 0 : ℝ) * kPermFixedPointCount 6 3 0 ≤
    (kPermFixedPointCount 5 2 0 : ℝ) ^ 2 := by
  have h := derangementCyclePolynomial_real_roots (n := 3) (by norm_num)
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  simp only [Nat.reduceAdd, Nat.sub_self, Nat.add_one_sub_one, pow_zero, mul_one, pow_one] at h
  set a := (kPermFixedPointCount 4 1 0 : ℝ)
  set b := (kPermFixedPointCount 5 2 0 : ℝ)
  set c := (kPermFixedPointCount 6 3 0 : ℝ)
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc, mul_zero]
    positivity
  · have hdeg : (C a + (C b * X + C c * X ^ 2)).degree ≠ 0 := by
      intro h0
      have h2 := congrArg (fun p : ℝ[X] => p.coeff 2) (eq_C_of_degree_eq_zero h0)
      exact hc (by simpa [coeff_C, coeff_X] using h2)
    obtain ⟨x, hx⟩ := h.exists_eval_eq_zero hdeg
    have hq : c * (x * x) + b * x + a = 0 := by
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at hx
      linear_combination hx
    have hd := discrim_eq_sq_of_quadratic_eq_zero hq
    rw [discrim] at hd
    nlinarith [sq_nonneg (2 * c * x + b)]

-- `Splits` says that every zero is real: counted with multiplicity, `Dₙ` has as many real roots
-- as its degree.
example {n : ℕ} (hn : 2 ≤ n) :
    let D : ℝ[X] := ∑ k ∈ Finset.Icc 1 n, C (kPermFixedPointCount (n + k) k 0 : ℝ) * X ^ (k - 1)
    Multiset.card D.roots = D.natDegree :=
  splits_iff_card_roots.mp (derangementCyclePolynomial_real_roots hn)

-- Equivalently, `Dₙ` is its leading coefficient times the product of `X - r` over its real roots.
example {n : ℕ} (hn : 2 ≤ n) :
    let D : ℝ[X] := ∑ k ∈ Finset.Icc 1 n, C (kPermFixedPointCount (n + k) k 0 : ℝ) * X ^ (k - 1)
    C D.leadingCoeff * (D.roots.map fun r => X - C r).prod = D :=
  (derangementCyclePolynomial_real_roots hn).eq_prod_roots.symm

-- To enumerate concrete derangements, count nontrivial cycles; there are no singleton cycles.
private theorem count_derangements_by_cycleType (n k : ℕ) : kPermFixedPointCount n k 0 =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      σ.cycleType.card = k ∧ ∀ x, σ x ≠ x).card := by
  rw [kPermFixedPointCount_zero_eq_card_filter]
  congr 1
  apply Finset.filter_congr
  intro σ _
  by_cases h : ∀ x, σ x ≠ x
  · have hzero : Fintype.card (Function.fixedPoints σ) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun x => h x.val x.property⟩
    simp [cycleQuotientCount_eq, hzero, h]
  · simp [h]

-- The three transpositions are the permutations of three points with two cycles.
-- Each has one fixed point, so the polynomial is `3 * X` and its only root is `0`.
example :
    let P : ℝ[X] := ∑ j ∈ Finset.range (2 + 1), C (kPermFixedPointCount 3 2 j : ℝ) * X ^ j
    P.roots = {0} := by
  intro P
  have h0 : kPermFixedPointCount 3 2 0 = 0 := by
    rw [count_derangements_by_cycleType, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ ⟨hc, hder⟩
    have hs : σ.supportFinset = Finset.univ := by
      ext x
      simp [Equiv.Perm.mem_supportFinset_iff, hder x]
    have hthree : σ.IsThreeCycle := card_supportFinset_eq_three_iff.mp (by simp [hs])
    simp [hthree.cycleType] at hc
  have h1 : kPermFixedPointCount 3 2 1 = 3 := by
    have hd : kPermFixedPointCount 2 1 0 = 1 := by
      rw [count_derangements_by_cycleType, Finset.card_eq_one_iff_existsUnique]
      let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hτ : ∀ x, τ x ≠ x := by decide
      have hc : τ.IsCycle := Equiv.Perm.isCycle_swap (by decide : (0 : Fin 2) ≠ 1)
      refine ⟨τ, by simp [Equiv.Perm.card_cycleType_eq_one, hc, hτ], ?_⟩
      intro σ hσ
      have hder := (Finset.mem_filter.mp hσ).2.2
      ext x
      have ha : (σ x).val ≠ x.val := fun h => hder x (Fin.ext h)
      have hb : (τ x).val ≠ x.val := fun h => hτ x (Fin.ext h)
      omega
    rw [kPermFixedPointCount_eq_choose_mul_derangement (by decide)]
    norm_num [hd]
  have h2 : kPermFixedPointCount 3 2 2 = 0 := by
    have hd : kPermFixedPointCount 1 0 0 = 0 := by
      rw [count_derangements_by_cycleType, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ ⟨_, hder⟩
      exact hder 0 (Subsingleton.elim _ _)
    rw [kPermFixedPointCount_eq_choose_mul_derangement (by decide)]
    norm_num [hd]
  have hP : P = C 3 * X := by
    simp [P, Finset.sum_range_succ, h0, h1, h2, map_ofNat]
  rw [hP, roots_C_mul _ (by norm_num), roots_X]

-- The public theorem supplies a real-root count with multiplicity.
example {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    let P : ℝ[X] := ∑ j ∈ Finset.range (k + 1), C (kPermFixedPointCount n k j : ℝ) * X ^ j
    Multiset.card P.roots = P.natDegree :=
  splits_iff_card_roots.mp (kPermFixedPointPolynomial_real_roots hk hkn)

end MathlibExtTest.Combinatorics.Enumerative.FixedPointsKPermutationsDerangementPolynomial
