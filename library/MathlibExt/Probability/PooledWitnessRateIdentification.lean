/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Relative witness rates from aggregate tagged counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, tagged witnesses for approximate counting, pp. 29–30. Vadhan uses tagged satisfying
assignments and selects a first witness. Proportional rate-based ownership and identifiability
from aggregate masses are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PooledWitnessRateIdentification
open Finset
variable {I R : Type*} [DecidableEq I] [Fintype I] [Fintype R]

/-- **Aggregate witness mass.** Each object $r$ chooses a witness in its nonempty
menu with probabilities proportional to the supplied positive rates. The pooled value is the
expected total: add each object's mass times its probability of choosing this witness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, tagged witnesses for approximate counting, pp. 29–30. Vadhan uses tagged assignments in
approximate counting. This rate-based randomized allocation is defined here. -/
noncomputable def pooled (S : R → Finset I) (m : R → ℝ) (w : I → ℝ) (i : I) :=
  ∑ r,if i∈S r then m r*w i/(∑ j ∈ S r,w j) else 0

/-- **Aggregate shares recover relative rates on every active menu.** For finitely
many nonempty witness menus with nonnegative object masses, compare two strictly positive
rate tables. Pairing their pooled share differences with the pointwise rate ratios yields
a sum of nonnegative within-menu squared deviations. In particular the totals at all
individual witnesses coincide exactly when the ratio is constant on every positive-mass
menu. Overlapping active menus force their constants to agree. Rates on isolated witnesses
are not identified by these totals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, tagged witnesses for approximate counting, pp. 29–30. Vadhan counts through tagged
witnesses. The proportional allocation, squared-deviation identity and exact inverse criterion
for pooled totals are proved here. -/
theorem identify (S : R → Finset I) (ne : ∀ r, (S r).Nonempty) (m : R → ℝ)
    (mn : ∀ r, 0 ≤ m r) (w v : I → ℝ) (wp : ∀ i, 0 < w i) (vp : ∀ i, 0 < v i) :
    let a := fun i ↦ w i/v i; let W := fun r ↦ ∑ i ∈ S r,w i; let V := fun r ↦ ∑ i ∈ S r,v i
    let mu := fun r ↦ W r/V r
    (∑ i,a i*(pooled S m w i-pooled S m v i))=
      ∑ r,m r/W r*(∑ i ∈ S r,v i*(a i-mu r)^2) ∧
      (pooled S m w=pooled S m v ↔ ∀ r,0 < m r → ∀ i ∈ S r,∀ j ∈ S r,a i=a j) := by
  classical
  intro a W V mu; have pw r : 0 < W r := sum_pos (fun i _ ↦ wp i) (ne r)
  have pv r : 0 < V r := sum_pos (fun i _ ↦ vp i) (ne r)
  have wa i : a i*v i=w i := div_mul_cancel₀ _ (vp i).ne'
  have me r : mu r*V r=W r := div_mul_cancel₀ _ (pv r).ne'
  let atom := fun (r : R) i ↦ a i*(m r*w i/W r-m r*v i/V r)
  have one r : (∑ i ∈ S r,atom r i)=m r/W r*(∑ i ∈ S r,v i*(a i-mu r)^2) := by
    let e := fun i ↦ m r/W r*mu r*(w i-mu r*v i)
    have cells i : atom r i=m r/W r*(v i*(a i-mu r)^2)+e i := by
      dsimp [atom,e,mu]; rw [← wa i]; field_simp [(pw r).ne',(pv r).ne']; ring
    have ez : (∑ i ∈ S r,e i)=0 := by
      dsimp only [e]; rw [← mul_sum,sum_sub_distrib,← mul_sum]
      change _*(W r-mu r*V r)=0; rw [me,sub_self,mul_zero]
    simp_rw [cells,sum_add_distrib,← mul_sum,ez,add_zero]
  have pair : (∑ i,a i*(pooled S m w i-pooled S m v i))=
       ∑ r,m r/W r*(∑ i ∈ S r,v i*(a i-mu r)^2) := by
    dsimp [pooled]; simp_rw [← sum_sub_distrib,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro r _
    have c i : a i*((if i∈S r then m r*w i/W r else 0)-(if i∈S r then m r*v i/V r else 0))=
        if i∈S r then atom r i else 0 := by by_cases h : i∈S r <;> simp [atom,h]
    change (∑ i,a i*((if i∈S r then m r*w i/W r else 0)-(if i∈S r then m r*v i/V r else 0)))=_
    simp_rw [c]; rw [sum_ite_mem,univ_inter,← mul_sum]; exact one r
  refine ⟨pair,?_⟩; constructor
  · intro eq; rw [eq] at pair; simp only [sub_self,mul_zero,sum_const_zero] at pair
    have nn r : 0≤∑ i ∈ S r,v i*(a i-mu r)^2 :=
      sum_nonneg (fun i _ ↦ mul_nonneg (vp i).le (sq_nonneg _))
    have z r := (sum_eq_zero_iff_of_nonneg (fun r _ ↦
      mul_nonneg (div_nonneg (mn r) (pw r).le) (nn r))).mp pair.symm r (mem_univ r)
    intro r pos i hi j hj
    have total := (mul_eq_zero.mp (z r)).resolve_left (div_pos pos (pw r)).ne'
    have all t (h : t∈S r) : a t=mu r := by
      have hit := (sum_eq_zero_iff_of_nonneg (fun i _ ↦
        mul_nonneg (vp i).le (sq_nonneg (a i-mu r)))).mp total t h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hit).resolve_left (vp t).ne'))
    exact (all i hi).trans (all j hj).symm
  · intro same; funext i; dsimp [pooled]; apply sum_congr rfl; intro r _
    by_cases h : i∈S r; swap; · simp [h]
    simp only [ite_eq_left h]; by_cases z : m r=0; · simp [z]
    have pos := lt_of_le_of_ne (mn r) (Ne.symm z)
    have scale : W r=a i*V r := by
      dsimp [W,V]; rw [mul_sum]; apply sum_congr rfl; intro j hj; rw [same r pos i h j hj,wa]
    change m r*w i/W r=m r*v i/V r; have ai : a i≠0 := (div_pos (wp i) (vp i)).ne'
    rw [scale,← wa i]; field_simp [ai,(pv r).ne']

end MathlibExt.Probability.PooledWitnessRateIdentification
