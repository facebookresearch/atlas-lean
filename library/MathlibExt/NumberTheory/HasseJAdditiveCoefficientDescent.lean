/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.LaurentCoeff
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Tactic

/-!
# Additive coefficient descent from a finite window of the j-expansion

## References

* Andrew Sutherland, MIT 18.783, Fall 2025, Lecture 19, Lemma 19.18.
-/

namespace ModularCurve
open Polynomial

private noncomputable abbrev J := coeffEmb ℂ jq

private lemma integral_coeff_power (n : ℕ) (i : ℤ) : ∃ z : ℤ, (J^n).coeff i=z := by
  rw [←map_pow,coeffEmb_coeff,jq_pow,HahnSeries.coeff_single_mul,one_mul]
  by_cases h : i- -(n:ℤ)<0
  · exact ⟨0,by rw [PowerSeries.coeff_coe,ite_eq_left h]; simp⟩
  · let m := (i- -(n:ℤ)).toNat
    have e : i- -(n:ℤ)=(m:ℤ) := (Int.toNat_of_nonneg (le_of_not_gt h)).symm
    refine ⟨PowerSeries.coeff m (jNum^n),?_⟩; rw [e,HahnSeries.ofPowerSeries_apply_coeff]
    change algebraMap ℚ ℂ (PowerSeries.coeff m (jNumQ^n))=_
    rw [jNumQ,←map_pow,PowerSeries.coeff_map]; simp

private lemma leading (P : ℂ[X]) {m : ℕ} (h : P.natDegree ≤ m) :
    (aeval J P).coeff (-(m:ℤ))=P.coeff m := by
  rw [aeval_def,eval₂_eq_sum_range,HahnSeries.coeff_sum,Finset.sum_eq_single m]
  · rw [algebraMap_laurentSeries_eq_single,HahnSeries.coeff_single_zero_mul,←map_pow,
      coeffEmb_coeff,coeff_jq_pow_self,map_one,mul_one]
  · intro i hi hn
    have lt : i<m := lt_of_le_of_ne (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h) hn
    rw [algebraMap_laurentSeries_eq_single,HahnSeries.coeff_single_zero_mul,←map_pow,
      coeffEmb_coeff,coeff_jq_pow_of_lt (by omega),map_zero,mul_zero]
  · intro hn; have lt : P.natDegree<m := by simp only [Finset.mem_range,not_lt] at hn; omega
    rw [algebraMap_laurentSeries_eq_single,HahnSeries.coeff_single_zero_mul,
      coeff_eq_zero_of_natDegree_lt lt,zero_mul]

/-- **A finite Laurent window detects additive coefficient descent for polynomials in j.**
Let $A$ be any additive subgroup of $\mathbb C$, and $P$ a complex polynomial of degree
$d$. All coefficients of $P$ lie in $A$ if and only if the coefficients with exponents
$-d,-d+1,\ldots,0$ of $P(j(q))$ do. The subgroup need not be closed under products.
Here $j(q)$ denotes the normalized integral Laurent expansion with leading term $q^{-1}$.

Source: Andrew Sutherland, [MIT 18.783, Lecture 19](https://math.mit.edu/classes/18.783/2025/LectureNotes19.pdf), Fall 2025, Lemma 19.18, p. 9, gives descent when all expansion coefficients lie in the additive subgroup. The finite window and converse are derived here. -/
public theorem hasse_j_polynomial_additive_coefficient_descent (A : AddSubgroup ℂ) (P : ℂ[X]) :
    (∀ k : ℕ, P.coeff k ∈ A) ↔
      ∀ m ≤ P.natDegree, (aeval (coeffEmb ℂ jq) P).coeff (-(m:ℤ)) ∈ A := by
  have scalar (a : ℂ) (ha : a ∈ A) (n : ℕ) (m : ℤ) :
      (algebraMap ℂ (LaurentSeries ℂ) a * J^n).coeff m ∈ A := by
    rw [algebraMap_laurentSeries_eq_single,HahnSeries.coeff_single_zero_mul]
    obtain ⟨z,h⟩ := integral_coeff_power n m; rw [h,mul_comm,←zsmul_eq_mul]; exact A.zsmul_mem ha z
  constructor
  · intro coeff m _; rw [aeval_def,eval₂_eq_sum_range,HahnSeries.coeff_sum]
    exact A.sum_mem fun n _ => scalar _ (coeff n) n _
  · suffices H : ∀ d : ℕ, ∀ P : ℂ[X], P.natDegree=d →
        (∀ m ≤ d, (aeval J P).coeff (-(m:ℤ)) ∈ A) → ∀ k, P.coeff k ∈ A by
      exact H _ P rfl
    intro d; induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro P hd h k
      rcases lt_trichotomy k d with lt|rfl|gt
      · let Q := P-C (P.coeff d)*X^d
        have lead : P.coeff d ∈ A := leading P hd.le ▸ h d le_rfl
        have subdeg : Q.natDegree<d := by
          rcases eq_or_ne Q 0 with e|e
          · rw [e,natDegree_zero]; omega
          refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans
            (max_le hd.le (natDegree_C_mul_X_pow_le _ _))) ?_
          intro eq; apply e; rw [←leadingCoeff_eq_zero,leadingCoeff,eq]
          simp [Q,coeff_C_mul,coeff_X_pow]
        rw [show P.coeff k=Q.coeff k by simp [Q,coeff_C_mul,coeff_X_pow,lt.ne]]
        apply ih Q.natDegree subdeg Q rfl
        intro m hm
        change (aeval J (P-C (P.coeff d)*X^d)).coeff (-(m:ℤ)) ∈ A
        rw [map_sub,map_mul,aeval_C,map_pow,aeval_X,HahnSeries.coeff_sub]
        exact A.sub_mem (h m (hm.trans subdeg.le)) (scalar _ lead _ _)
      · exact leading P hd.le ▸ h _ le_rfl
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hd gt)]; exact A.zero_mem

end ModularCurve
