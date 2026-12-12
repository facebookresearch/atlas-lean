/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Flattening a source under fixed stratum retention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, collision probability and capped atoms, pp. 171–173; §6.4, Problem 6.7, conditional
sources, p. 206. Vadhan defines entropy measures and uses bounds on atom masses. The stratum
retention constraints and optimal excess-mass profile are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.StratifiedRetentionCapProfile
open Finset Set
variable {I R : Type*} [Fintype I] [Fintype R]

/-- **Excess mass above a common atom threshold.** On a retained table, sum the
part of each unnormalized cell mass strictly above the given level. At fixed strictly positive
total retention, normalizing merely rescales thresholds and the answer by known constants.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, collision probability and capped atoms, pp. 171–173; §6.4, Problem 6.7, conditional
sources, p. 206. Vadhan measures source quality using bounds on atom probabilities. This
retention objective is defined here. -/
noncomputable def excess (x : R → I → ℝ) (t : ℝ) := ∑ r,∑ i,max (x r i-t) 0

/-- **Stratified capping minimizes all excesses and collision mass.** From a finite
nonnegative cell table independently prescribe the total to retain in each row, between zero
and the original row mass. Retained atoms may be reduced arbitrarily but never increased.
There are row caps for which the clipped table meets every total and simultaneously minimizes
the excess above every common real threshold. The squared-mass difference is a squared
distance plus an explicit nonnegative price for removing mass from cells below their cap.
Thus only this table minimizes squared mass, although the choice of cap need not be unique
on a fully retained row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, collision probability and capped atoms, pp. 171–173; §6.4, Problem 6.7, conditional
sources, p. 206. Vadhan discusses atom bounds and collision probability, and asks about
conditional source laws. The retention problem and both simultaneous optimality criteria are
proved here. -/
theorem flatten (p : R → I → ℝ) (nn : ∀ r i, 0 ≤ p r i) (b : R → ℝ)
    (budget : ∀ r, b r ∈ Icc (0 : ℝ) (∑ i, p r i)) :
    let ok := fun x : R → I → ℝ ↦ ∀ r,(∀ i,x r i∈Icc (0:ℝ) (p r i)) ∧ (∑ i,x r i)=b r
    let cp := fun x : R → I → ℝ ↦ ∑ r,∑ i,(x r i)^2
    ∃ c : R → ℝ,let q := fun r i ↦ min (p r i) (c r)
      (∀ r,0 ≤ c r) ∧ ok q ∧ ∀ x,ok x → (∀ t,excess q t ≤ excess x t) ∧
        cp x-cp q=(∑ r,∑ i,(x r i-q r i)^2)+2*∑ r,∑ i,max (c r-p r i) 0*(p r i-x r i) ∧
        cp q ≤ cp x ∧ (cp x=cp q ↔ x=q) := by
  classical
  intro ok cp
  have each r : ∃ c : ℝ,0 ≤ c ∧ (∑ i,min (p r i) c)=b r := by
    let M := ∑ i,p r i; let f := fun c : ℝ ↦ ∑ i,min (p r i) c
    have up i : p r i ≤ M := single_le_sum (fun i _ ↦ nn r i) (mem_univ _)
    have h := intermediate_value_Icc (show 0 ≤ M from sum_nonneg (fun i _ ↦ nn r i)) (f := f)
      (continuousOn_finsetSum _ (fun i _ ↦ by fun_prop))
    have zero : f 0=0 := by dsimp [f]; simp only [min_eq_right (nn r _),sum_const_zero]
    have endp : f M=M := by dsimp only [f]; simp only [min_eq_left (up _)]; rfl
    obtain ⟨c,hc,eq⟩ := h (show b r∈Icc (f 0) (f M) by rw [zero,endp]; exact budget r)
    exact ⟨c,hc.1,eq⟩
  choose c cn mass using each; let q := fun r i ↦ min (p r i) (c r)
  have good : ok q := fun r ↦ ⟨fun i ↦ ⟨le_min (nn _ _) (cn _),min_le_left ..⟩,mass r⟩
  refine ⟨c,cn,good,?_⟩; intro x hx
  have part r t : (∑ i,max (q r i-t) 0)≤∑ i,max (x r i-t) 0 := by
    by_cases h : c r ≤ t
    · have e i : max (q r i-t) 0=0 := max_eq_right (sub_nonpos.mpr ((min_le_right ..).trans h))
      simp only [e,sum_const_zero]; exact sum_nonneg (fun i _ ↦ le_max_right _ _)
    · have ht := (le_of_not_ge h)
      have id (a : ℝ) : max (a-t) 0=a-min a t := by
        rcases le_total a t with l|l <;> simp [l,sub_nonneg]
      simp_rw [id,sum_sub_distrib]; rw [(good r).2,(hx r).2]; apply sub_le_sub_left
      apply sum_le_sum; intro i _; dsimp [q]; rw [min_assoc,min_eq_right ht]
      exact min_le_min_right t ((hx r).1 i).2
  have row r : (∑ i,(x r i)^2)-(∑ i,(q r i)^2)=(∑ i,(x r i-q r i)^2)+
      2*∑ i,max (c r-p r i) 0*(p r i-x r i) := by
    have cell i : (x r i)^2-(q r i)^2=(x r i-q r i)^2+
        2*(max (c r-p r i) 0*(p r i-x r i))+(2*c r)*(x r i-q r i) := by
      dsimp [q]; rcases le_total (p r i) (c r) with l|l
      · rw [min_eq_left l,max_eq_left (sub_nonneg.mpr l)]; ring
      · rw [min_eq_right l,max_eq_right (sub_nonpos.mpr l)]; ring
    have zero : (∑ i,(x r i-q r i))=0 := by rw [sum_sub_distrib,(hx r).2,(good r).2,sub_self]
    rw [← sum_sub_distrib]; simp_rw [cell,sum_add_distrib,← mul_sum,zero,mul_zero,add_zero]
  have eq : cp x-cp q=(∑ r,∑ i,(x r i-q r i)^2)+2*∑ r,∑ i,max (c r-p r i) 0*(p r i-x r i) := by
    change (∑ r,∑ i,(x r i)^2)-(∑ r,∑ i,(q r i)^2)=_; rw [← sum_sub_distrib]
    simp_rw [row,sum_add_distrib,← mul_sum]
  have penalty := sum_nonneg (s := univ) (fun r _ ↦ sum_nonneg (s := univ) (fun i _ ↦
    mul_nonneg (le_max_right (c r-p r i) 0) (sub_nonneg.mpr ((hx r).1 i).2)))
  have sq := fun r ↦ sum_nonneg (s := univ) (fun i _ ↦ sq_nonneg (x r i-q r i))
  refine ⟨fun t ↦ sum_le_sum (fun r _ ↦ part r t),eq,by
    linarith only [eq,penalty,sum_nonneg (s := univ) (fun r _ ↦ sq r)],?_⟩
  constructor
  · intro same; rw [same,sub_self] at eq
    have zero : (∑ r,∑ i,(x r i-q r i)^2)=0 := by
      linarith only [eq,penalty,sum_nonneg (s := univ) (fun r _ ↦ sq r)]
    funext r i; have localZ := (sum_eq_zero_iff_of_nonneg (fun r _ ↦ sq r)).mp zero r (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x r i-q r i))).mp localZ i (mem_univ _)))
  · intro same; rw [same]

end MathlibExt.Probability.StratifiedRetentionCapProfile
