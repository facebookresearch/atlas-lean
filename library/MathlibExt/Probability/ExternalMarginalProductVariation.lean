/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Binary independence repair under an external marginal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, variation distance and the absolute-difference formula, p. 169. Vadhan gives the half-norm
formula on a finite alphabet. The external-marginal product fit and its complete optimality test
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ExternalMarginalProductVariation
open Finset

/-- **Twice the distance to a product with its first marginal prescribed.**
The old two masses in row $i$ are $u_i,v_i$. The target row has mass $w_i$, with the same
binary success probability $t$ used in every row. For normalized tables the displayed
sum is the numerator of the total variation distance before division by two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, variation distance and the absolute-difference formula, p. 169. Vadhan gives a half-norm
description of statistical difference. The externally weighted product-fit loss is defined here.
-/
noncomputable def cost {I : Type*} [Fintype I] (w u v : I → ℝ) (t : ℝ) :=
  ∑ i,(|u i-w i*t|+|v i-w i*(1-t)|)

private theorem step (z x t : ℝ) (le : x ≤ t) :
    |t-z|-|x-z|=t-x-2*min (t-x) (max 0 (z-x)) := by
  simp only [abs_eq_max_neg,max_def,min_def]; split_ifs <;> linarith

private theorem side {J : Type*} [Fintype J] (w z : J → ℝ) (nw : ∀ i, 0 ≤ w i)
    (x B : ℝ) (xb : x ≤ B) :
    (∀ t,x ≤ t → t ≤ B → (∑ i,w i*|x-z i|) ≤ ∑ i,w i*|t-z i|) ↔
      x=B ∨ 2*(∑ i,if x < z i then w i else 0) ≤ ∑ i,w i := by
  classical
  let R := ∑ i,if x < z i then w i else 0
  have changeL t (le : x ≤ t) : (∑ i,w i*|t-z i|)-(∑ i,w i*|x-z i|)=
      (t-x)*(∑ i,w i)-2*∑ i,w i*min (t-x) (max 0 (z i-x)) := by
    rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    linear_combination w i*step (z i) x t le
  have upper t (le : x ≤ t) : (∑ i,w i*min (t-x) (max 0 (z i-x))) ≤ (t-x)*R := by
    dsimp [R]; rw [mul_sum]; apply sum_le_sum; intro i _; by_cases h : x < z i
    · rw [ite_eq_left h,mul_comm (t-x)]; exact mul_le_mul_of_nonneg_left (min_le_left ..) (nw i)
    · simp [h,max_eq_left (sub_nonpos.mpr (le_of_not_gt h)),min_eq_right (sub_nonneg.mpr le)]
  constructor
  · intro best; by_cases e : x=B; · exact Or.inl e
    right; let S := insert B ((univ.image z).filter (fun a ↦ x < a));
    let t := S.min' (insert_nonempty ..)
    have mem : t∈S := min'_mem ..
    have lt : x < t := by rcases mem_insert.mp mem with eq|h
                          · rw [eq]; exact lt_of_le_of_ne xb e
                          · exact (mem_filter.mp h).2
    have cap : t ≤ B := min'_le _ _ (mem_insert_self ..)
    have exactSum : (∑ i,w i*min (t-x) (max 0 (z i-x)))=(t-x)*R := by
      dsimp [R]; rw [mul_sum]; apply sum_congr rfl; intro i _; by_cases h : x < z i
      · have l : t ≤ z i := min'_le _ _
          (mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),h⟩))
        rw [ite_eq_left h,max_eq_right (sub_nonneg.mpr h.le),min_eq_left (by linarith)]; ring
      · simp [h,max_eq_left (sub_nonpos.mpr (le_of_not_gt h)),min_eq_right (sub_nonneg.mpr lt.le)]
    have v := changeL t lt.le; rw [exactSum] at v
    by_contra! bad; change (∑ i,w i) < 2*R at bad
    nlinarith only [v,best t lt.le cap,mul_pos (sub_pos.mpr lt) (sub_pos.mpr bad)]
  · rintro (eq|bound) t le cap
    · have h : t=x := by linarith
      rw [h]
    · have c := changeL t le; have b := upper t le; change 2*R ≤ ∑ i,w i at bound
      nlinarith only [c,b,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr bound)]

/-- **A constrained weighted-median test gives every optimal independent binary fit.**
For a finite input alphabet with positive prescribed row masses, give each of the two
residual locations in a row its prescribed row weight. A candidate bias in the unit interval
minimizes the loss precisely when neither allowed direction has more than half the endpoint
weight strictly ahead of it. Tied residuals are not counted in either open half. The formula
below also gives the exact excess from any upward displacement, not only its initial slope.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, variation distance and the absolute-difference formula, p. 169. Vadhan expresses
variation as a finite sum of absolute discrepancies. The independent-response fit with a new
input marginal and its endpoint test are proved here. -/
theorem optimal {I : Type*} [Fintype I] (u v w : I → ℝ) (pos : ∀ i, 0 < w i) (x : ℝ)
    (unit : x ∈ Set.Icc (0 : ℝ) 1) :
    let m := fun i : I × Bool ↦ w i.1
    let z := fun i : I × Bool ↦ if i.2 then u i.1/w i.1 else 1-v i.1/w i.1
    ((∀ t∈Set.Icc (0:ℝ) 1,cost w u v x ≤ cost w u v t) ↔
      (x=1 ∨ 2*(∑ i,if x < z i then m i else 0) ≤ ∑ i,m i) ∧
      (x=0 ∨ 2*(∑ i,if z i < x then m i else 0) ≤ ∑ i,m i)) ∧
      ∀ t,x ≤ t → cost w u v t-cost w u v x=(t-x)*(∑ i,m i)-
        2*(∑ i,m i*min (t-x) (max 0 (z i-x))) := by
  classical
  intro m z
  have rep t : cost w u v t=∑ i,m i*|t-z i| := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]; apply sum_congr rfl; intro i _
    dsimp [z,m]
    have mult (t : ℝ) : w i*|t|=|w i*t| := by rw [abs_mul,abs_of_pos (pos i)]
    rw [mult,mult]; congr 1
    · apply abs_eq_abs.mpr; right; field_simp [(pos i).ne']; ring
    · apply abs_eq_abs.mpr; left; field_simp [(pos i).ne']; ring
  have up := side m z (fun i ↦ (pos i.1).le) x 1 unit.2
  have down := side m (fun i ↦ -z i) (fun i ↦ (pos i.1).le) (-x) 0 (by linarith [unit.1])
  have refl t : (∑ i,m i*|(-t)- -z i|)=cost w u v t := by
    rw [rep]; apply sum_congr rfl; intro i _
    rw [show -t- -z i= -(t-z i) by ring,abs_neg]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; constructor
    · apply up.mp; intro t le cap; rw [← rep,← rep]; exact h t ⟨unit.1.trans le,cap⟩
    · have lower := down.mp (by
        intro t le cap; rw [refl,← neg_neg t,refl]; exact h _ ⟨by linarith,by linarith [unit.2]⟩)
      simpa using lower
  · rintro ⟨a,b⟩ t ht; rcases le_total x t with le|le
    · simpa only [← rep] using up.mpr a t le ht.2
    · have c := down.mpr (by simpa using b) (-t) (by linarith) (by linarith [ht.1])
      simpa only [refl] using c
  · intro t le; rw [rep,rep,← sum_sub_distrib,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; linear_combination m i*step (z i) x t le

end MathlibExt.Probability.ExternalMarginalProductVariation
