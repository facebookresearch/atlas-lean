/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Intersection inventory from block survival variance

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, set designs with bounded intersections, pp. 73–74; §3.5.4, second moments, p.
69. Vadhan discusses small intersections in set designs and expands variances of sums. The
thinning experiment and its finite inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DesignSurvivalVarianceInventory
open Finset Polynomial

/-- **Variance response of a uniform-size block family.** For $1\le j\le d$, the coefficient
$w_{d-j}$ counts ordered pairs with intersection of size $j$, weighted by the product of
their block weights. With independent ground-point retention at rate $t$, their joint survival is
$t^{2d-j}$ while the product of their survivals is $t^{2d}$. Disjoint pairs cancel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, set designs with bounded intersections, pp. 73–74; §3.5.4, second moments, p.
69. Vadhan studies set designs with small intersections. The independent-retention variance curve
is defined here. -/
noncomputable def response (d : ℕ) (w : Fin d → ℝ) (t : ℝ) :=
  ∑ i,w i*(t^(d+i.val)-t^(2*d))

/-- **Variance by union sizes for uniform blocks.** With independent point survival,
a pair of whole-block indicators has covariance equal to the chance their union survives
minus the product of their individual survival probabilities. Grouping the ordered block
pairs by intersection deficit gives the response, even when block weights are signed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, set designs with bounded intersections, pp. 73–74; §3.5.4, second moments, p.
69. Vadhan describes designs of fixed block size and sums of covariance terms. This
block-survival grouping is proved here. -/
theorem group {A I : Type*} [Fintype I] [DecidableEq A] (B : I → Finset A) (w : I → ℝ)
    (d : ℕ) (sz : ∀ i, (B i).card = d) (t : ℝ) :
    let h := fun i j ↦ d-(B i∩B j).card
    let W := fun k : Fin d ↦ ∑ i,∑ j,if h i j=k.val then w i*w j else 0
    (∑ i,∑ j,w i*w j*(t^(B i∪B j).card-t^(2*d)))=response d W t := by
  classical
  intro h W
  have atPair i j : w i*w j*(t^(B i∪B j).card-t^(2*d))=
      ∑ k : Fin d,(if h i j=k.val then w i*w j else 0)*(t^(d+k.val)-t^(2*d)) := by
    have le : (B i∩B j).card ≤ d := (card_le_card inter_subset_left).trans_eq (sz i)
    have e := card_union_add_card_inter (B i) (B j); rw [sz,sz] at e
    have exp : (B i∪B j).card=d+h i j := by dsimp [h]; omega
    rw [exp]; by_cases below : h i j < d
    · let K : Fin d := ⟨h i j,below⟩
      rw [sum_eq_single_of_mem K (mem_univ K)]; · simp [K]
      intro k _ ne; simp [show h i j≠k.val by rintro z; exact ne (Fin.ext z.symm)]
    · have eq : h i j=d := by dsimp [h] at *; omega
      rw [eq,← two_mul d,sub_self,mul_zero]; symm; apply sum_eq_zero
      intro k _; rw [ite_eq_right k.isLt.ne.symm,zero_mul]
  simp_rw [atPair]; simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset (Fin d)))]
  dsimp only [response,W]; simp only [sum_mul]

/-- **Positive intersections are identifiable from $d$ interior retention rates.**
Index the positive intersections by their deficit $i=d-j$, so $i$ runs from zero through
$d-1$. After normalization the variance has degree no greater than $d$ and vanishes
at one. Two inventories have identical variances at $d$ different interior settings
exactly when every positive-intersection coefficient agrees. For equal-size finite blocks
the pair exponents in this response are their union sizes. The coefficient at intersection
zero is absent; its value is determined separately if total ordered pair weight is known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, set designs with bounded intersections, pp. 73–74; §3.5.4, second moments, p.
69. Vadhan bounds pair intersections in designs and expands second moments of sums. The finite
inverse from masked block-weight variance is proved here. -/
theorem identify {A : Type*} [DecidableEq A] (d : ℕ) (u v : Fin d → ℝ) (S : Finset ℝ)
    (size : S.card = d) (rates : ∀ z ∈ S, z ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ U V : Finset A,U.card=d → V.card=d → (U∪V).card=d+(d-(U∩V).card)) ∧
      ((∀ t∈S,response d u t=response d v t) ↔ u=v) := by
  classical
  let P := fun w : Fin d → ℝ ↦ ∑ i,C (w i)*(X^i.val-X^d)
  have degree (w : Fin d → ℝ) : (P w).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le; intro i _; by_cases z : w i=0
    · simp [z]
    · rw [natDegree_C_mul z]; apply (natDegree_sub_le _ _).trans; simp [i.isLt.le]
  have eval (w : Fin d → ℝ) t : response d w t=t^d*(P w).eval t := by
    dsimp only [response,P]; rw [eval_finsetSum,mul_sum]; apply sum_congr rfl; intro i _
    simp only [eval_mul,eval_C,eval_sub,eval_pow,eval_X,pow_add,show 2*d=d+d by omega]; ring
  have one (w : Fin d → ℝ) : (P w).eval 1=0 := by simp [P,eval_finsetSum]
  have coeff (w : Fin d → ℝ) (j : Fin d) : (P w).coeff j.val=w j := by
    dsimp [P]; rw [finsetSum_coeff]
    simp only [coeff_C_mul,coeff_sub,coeff_X_pow,ite_eq_right j.isLt.ne,sub_zero]
    have cell i : w i*(if j.val=i.val then 1 else 0)=if j=i then w i else 0 := by
      by_cases eq : j=i; · simp [eq]
      simp [eq,show ¬j.val=i.val by intro h; exact eq (Fin.ext h)]
    simp_rw [cell]; simp
  refine ⟨?_,⟨?_,?_⟩⟩
  · intro U V hu hv; have h := card_union_add_card_inter U V
    have le := card_le_card (inter_subset_left (s₂ := V) (s₁ := U)); omega
  · intro data; let T := insert 1 S; have notMem : (1:ℝ)∉S := fun h ↦ (rates 1 h).2.false
    have eq : P u=P v := Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun t : T ↦ t.val)
      Subtype.val_injective (fun t ↦ by
        rcases mem_insert.mp t.2 with e|h
        · rw [e,one,one]
        · have z := data t h; rw [eval,eval] at z
          exact mul_left_cancel₀ (pow_ne_zero _ (rates _ h).1.ne') z)
      (by rw [Fintype.card_coe,card_insert_of_notMem notMem,size]
          exact Nat.lt_succ_of_le (max_le (degree _) (degree _)))
    funext j; rw [← coeff u j,eq,coeff]
  · rintro rfl _ _; rfl

end MathlibExt.Combinatorics.DesignSurvivalVarianceInventory
