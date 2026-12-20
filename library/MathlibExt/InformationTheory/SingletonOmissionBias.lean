/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

private lemma masked_mass {A : Type*} [Fintype A] (p : A → ℝ) {n : ℕ}
    (ok : Fin n → A → Prop) [∀ i, DecidablePred (ok i)] :
    (∑ w : Fin n → A, (∏ i, p (w i)) * (if ∀ i, ok i (w i) then 1 else 0)) =
      ∏ i, ∑ a, if ok i a then p a else 0 := by
  classical
  rw [Fintype.prod_sum]; apply sum_congr rfl; intro w _
  by_cases h : ∀ i, ok i (w i)
  · simp [h]
  · obtain ⟨i,b⟩ := Classical.not_forall.mp h
    rw [ite_eq_right h,mul_zero]; exact (prod_eq_zero (mem_univ i) (by simp [b])).symm

/-- **The expected singleton fraction equals the preceding sample size's missing mass.**
For iid draws from a finite alphabet, count the sample positions whose symbol occurs exactly
once. At size $n+1$, the expected fraction of such positions equals the expected probability
of an unseen symbol after $n$ observations. As an estimate of the missing mass at its own
sample size it is biased upward by exactly $\sum_a p_a^2(1-p_a)^n$. The identities include
zero-probability letters and the empty initial sample.

Sources: the identities are due to I. J. Good, "The population frequencies of species and the
estimation of population parameters", *Biometrika* 40 (1953) (not read; unverified). The
exact-bias form is D. McAllester and R. E. Schapire, "On the Convergence Rate of Good-Turing
Estimators", COLT 2000, Theorem 1 with $k = 0$ and its proof (not read; unverified). See also
Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, Exercise VI.10(a), p. 665, on the forward divergence risk of the empirical
distribution, for which unobserved positive-mass symbols matter.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem singleton_omission_bias {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (pn : ∑ a, p a = 1) (n : ℕ) :
    let E := fun {k : ℕ} (f : (Fin k → A) → ℝ) => ∑ w, (∏ i, p (w i)) * f w
    let miss := fun {k : ℕ} (w : Fin k → A) => ∑ a, if ∀ i, w i ≠ a then p a else 0
    let one := fun (w : Fin (n+1) → A) =>
      (∑ i, if ∀ j, j ≠ i → w j ≠ w i then (1 : ℝ) else 0) / ((n : ℝ)+1)
    E one = E (miss (k := n)) ∧
      E one - E (miss (k := n+1)) = ∑ a, p a ^ 2 * (1-p a)^n ∧
      E (miss (k := n+1)) ≤ E one := by
  classical
  intro E miss one
  have avoid (a : A) : (∑ b, if b ≠ a then p b else 0) = 1-p a := by
    have h (b : A) : (if b≠a then p b else 0) = p b - (if b=a then p a else 0) := by
      by_cases e : b=a <;> simp [e]
    simp only [h, sum_sub_distrib,pn]; simp
  have M (k : ℕ) : E (miss (k := k)) = ∑ a, p a * (1-p a)^k := by
    dsimp only [E,miss]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro a _
    have eq (w : Fin k → A) : (∏ i, p (w i)) * (if ∀ i, w i ≠ a then p a else 0) =
        p a * ((∏ i, p (w i)) * (if ∀ i, w i ≠ a then (1:ℝ) else 0)) := by split_ifs <;> ring
    simp_rw [eq]; rw [←mul_sum, masked_mass p (fun (_ : Fin k) b => b ≠ a)]
    simp only [avoid,prod_const,card_univ,Fintype.card_fin]
  let ok := fun (i : Fin (n+1)) (a : A) (j : Fin (n+1)) b => if j=i then b=a else b≠a
  have single (i : Fin (n+1)) (a : A) :
      (∑ w : Fin (n+1) → A, (∏ j, p (w j)) * (if ∀ j, ok i a j (w j) then 1 else 0)) =
        p a * (1-p a)^n := by
    rw [masked_mass p (ok i a)]
    have localSum (j : Fin (n+1)) : (∑ b, if ok i a j b then p b else 0) =
        if j=i then p a else 1-p a := by
      by_cases h : j=i
      · simp [ok,h]
      · simp only [ok,ite_eq_right h]; exact avoid a
    simp_rw [localSum]; rw [←mul_prod_erase _ _ (mem_univ i)]
    simp only [ite_true]; congr 1
    calc
      _ = ∏ _j ∈ (univ : Finset (Fin (n+1))).erase i, (1-p a) := by
        apply prod_congr rfl; intro j hj; rw [ite_eq_right (ne_of_mem_erase hj)]
      _ = _ := by simp
  have parts (w : Fin (n+1) → A) (i : Fin (n+1)) :
      (if ∀ j, j ≠ i → w j ≠ w i then (1:ℝ) else 0) =
        ∑ a, if ∀ j, ok i a j (w j) then 1 else 0 := by
    rw [sum_eq_single (w i)]
    · have e : (∀ j, ok i (w i) j (w j)) ↔ ∀ j, j ≠ i → w j ≠ w i := by
        constructor
        · intro h j hj; simpa [ok,hj] using h j
        · intro h j; by_cases hj : j=i <;> simp [ok,hj,h]
      by_cases h : ∀ j, j ≠ i → w j ≠ w i
      · exact (ite_eq_left h).trans (ite_eq_left (e.mpr h)).symm
      · exact (ite_eq_right h).trans (ite_eq_right (mt e.mp h)).symm
    · intro b _ ne; apply ite_eq_right; intro h; have eq : w i = b := by simpa [ok] using h i
      exact ne eq.symm
    · simp
  have val : E one = ∑ a, p a * (1-p a)^n := by
    dsimp only [E,one]; simp_rw [←mul_div_assoc, parts, mul_sum]; rw [←sum_div, sum_comm]
    have summand (i : Fin (n+1)) : (∑ w : Fin (n+1) → A, ∑ a,
        (∏ j,p (w j))*(if ∀ j, ok i a j (w j) then 1 else 0)) = ∑ a,p a*(1-p a)^n := by
      rw [sum_comm]; simp only [single]
    simp only [summand,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]; field_simp
  have diff : E one - E (miss (k := n+1)) = ∑ a, p a^2 * (1-p a)^n := by
    rw [val,M,←sum_sub_distrib]; apply sum_congr rfl; intro a _; rw [pow_succ]; ring
  refine ⟨val.trans (M n).symm, diff, sub_nonneg.mp ?_⟩
  rw [diff]; apply sum_nonneg; intro a _
  have le1 : p a ≤ 1 := (single_le_sum (fun b _ => hp b) (mem_univ a)).trans_eq pn
  exact mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr le1) _)

end InformationTheory
