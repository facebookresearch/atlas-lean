/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SignConditionNumber
import Mathlib.Tactic.Linarith

/-! # Finite minimum condition number of sign matrices -/

namespace Matrix.SignConditionNumber

open scoped BigOperators

-- The distinguished row is all ones. Every other row changes only its diagonal entry to −1.
private def oneFlip (n : ℕ) (i j : Fin (n + 1)) : Bool := decide (i ≠ 0 ∧ j = i)

private lemma oneFlip_mulVec (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (SignMatrix.realize (oneFlip n) *ᵥ x) i = (∑ j, x j) - (if i = 0 then 0 else 2 * x i) := by
  classical
  change (∑ j, (if oneFlip n i j then (-1 : ℝ) else 1) * x j) = _
  by_cases hi : i = 0
  · simp [oneFlip, hi]
  · have h (j : Fin (n + 1)) : (if oneFlip n i j then (-1 : ℝ) else 1) * x j =
        x j - (if j = i then 2 * x i else 0) := by
      by_cases hji : j = i <;> simp [oneFlip, hi, hji]; ring
    simp [hi, h, Finset.sum_sub_distrib]

private lemma oneFlip_injective (n : ℕ) :
    Function.Injective (Matrix.toEuclideanLin (SignMatrix.realize (oneFlip n))) := by
  intro x y hxy
  have h (i : Fin (n + 1)) := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z i) hxy
  change ∀ i, (SignMatrix.realize (oneFlip n) *ᵥ WithLp.ofLp x) i =
    (SignMatrix.realize (oneFlip n) *ᵥ WithLp.ofLp y) i at h
  simp only [oneFlip_mulVec] at h
  have hsum : (∑ j, x j) = ∑ j, y j := by simpa using h 0
  have he (i : Fin (n + 1)) (hi : i ≠ 0) : x i = y i := by
    have hi' : (∑ j, x j) - 2 * x i = (∑ j, y j) - 2 * y i := by simpa [hi] using h i
    linarith
  apply WithLp.ofLp_injective
  funext i
  by_cases hi : i = 0
  · subst i
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hr : ∑ j : Fin n, x j.succ = ∑ j : Fin n, y j.succ :=
      Finset.sum_congr rfl fun j _ => he _ (Fin.succ_ne_zero j)
    change x 0 + _ = y 0 + _ at hsum
    change x 0 = y 0
    linarith
  · exact he i hi

/-- **The minimum condition number of sign matrices is finite in every positive order.**
For each positive integer $n$, at least one real $n\times n$ sign matrix has finite condition
number, so the minimum of the condition numbers in that order is finite.

Source: B. Alexeev, J. Jasper and D. G. Mixon, *Asymptotically optimal approximate Hadamard
matrices*, [arXiv:2511.14653v2](https://arxiv.org/pdf/2511.14653v2), §1, pp. 1–2, for the
definition and the stronger uniform boundedness result attributed there to Dong and Rudelson.
Finiteness in each order, a consequence of that result, is derived here with an explicit
nonsingular sign matrix. -/
public theorem minimumConditionNumber_lt_top :
    ∀ n : {n : ℕ // 0 < n}, minimumConditionNumber n < ⊤ := by
  rintro ⟨_ | n, hn⟩
  · exact (Nat.not_lt_zero _ hn).elim
  let A : SignMatrix (n + 1) := oneFlip n
  have hσ := (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos
    (Matrix.toEuclideanLin A.realize)).mp (oneFlip_injective n) n (by simp)
  have hmin : minimumConditionNumber ⟨n + 1, hn⟩ ≤ conditionNumber A.realize :=
    Finset.inf'_le _ (Finset.mem_univ A)
  apply hmin.trans_lt
  rw [conditionNumber_eq_ratio_of_smallest_ne_zero _ (by simpa using hσ.ne')]
  exact ENNReal.ofReal_lt_top

end Matrix.SignConditionNumber
