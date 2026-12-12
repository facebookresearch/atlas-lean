/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Discrepancy.Counting
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Cut increments when a vertex changes sides in priority order

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, randomized vertex labels and cut edges, pp. 31–32. Vadhan scores cut edges under random
labels. The priority insertion experiment and the gain covariance for two weightings are proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PriorityCutInsertionFluctuations
open Finset
variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- **Cut gain when a vertex enters in priority order.** Each neighbor still
waiting contributes its edge weight, while each earlier neighbor removes its weight from
the cut. The Boolean flag says the neighbor is earlier than the pivot. Weights may be signed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, randomized vertex labels and cut edges, pp. 31–32. Vadhan scores cuts by crossing edges.
This priority-order gain uses the signed sum of `MathlibExt.Combinatorics.Discrepancy`. -/
noncomputable def gain (w : I → ℝ) (before : Ω → I → Bool) (s : Ω) : ℝ := by
  classical
  exact MathlibExt.Combinatorics.Discrepancy.signSum univ
    (univ.filter (fun i => before s i = false)) w

omit [Fintype Ω] in
private lemma gain_eq (w : I → ℝ) (before : Ω → I → Bool) (s : Ω) :
    gain w before s = ∑ i, w i * (if before s i then -1 else 1) := by
  classical
  unfold gain MathlibExt.Combinatorics.Discrepancy.signSum
  refine sum_congr rfl fun i _ => ?_
  cases h : before s i <;> simp [h]

/-- **Covariance of two weighted gains at the same insertion.** For a fixed pivot,
each neighbor precedes it with probability one half, and the pivot lies between each two
distinct neighbors with probability one third, as in a uniform ordering. There is no condition
on unrelated comparisons. Both gains have mean zero. Three times their covariance is the
product of the two weighted degrees plus twice their incident inner product. Two gains agree
almost surely exactly when their edge weights agree at every neighbor. The statement includes
zero-mass orders and signed weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, randomized vertex labels and cut edges, pp. 31–32. Vadhan sums crossing-edge
contributions for random cuts. These priority insertion moments and the fluctuation equality
criterion are proved here. -/
theorem moments (t : Ω → ℝ) (nn : ∀ s, 0 ≤ t s) (unit : (∑ s, t s) = 1)
    (b : Ω → I → Bool) (half : ∀ i, (∑ s, if b s i then t s else 0) = 1 / 2)
    (third : ∀ i j, i ≠ j → (∑ s, if b s i ≠ b s j then t s else 0) = 1 / 3) :
    (∀ w : I → ℝ,(∑ s,t s*gain w b s)=0) ∧
      (∀ w v : I → ℝ,3*(∑ s,t s*(gain w b s*gain v b s))=
        (∑ i,w i)*(∑ i,v i)+2*(∑ i,w i*v i)) ∧
      ∀ w v : I → ℝ,(∀ s,0 < t s → gain w b s=gain v b s) ↔ w=v := by
  classical
  let z := fun s i ↦ if b s i then (-1:ℝ) else 1
  have first i : (∑ s,t s*z s i)=0 := by
    have cell s : t s*z s i=t s-2*(if b s i then t s else 0) := by
      dsimp [z]; cases b s i <;> norm_num; ring
    simp_rw [cell,sum_sub_distrib,← mul_sum,unit,half]; norm_num
  have second i j : 3*(∑ s,t s*(z s i*z s j))=1+(if i=j then 2 else 0) := by
    by_cases eq : i=j
    · subst j; have cell s : t s*(z s i*z s i)=t s := by dsimp [z]; cases b s i <;> norm_num
      simp_rw [cell,unit]; norm_num
    · have cell s : t s*(z s i*z s j)=t s-2*(if b s i≠b s j then t s else 0) := by
        dsimp [z]; cases b s i <;> cases b s j <;> norm_num <;> ring
      simp_rw [cell,sum_sub_distrib,← mul_sum,unit,third _ _ eq]; norm_num [eq]
  have mean (w : I → ℝ) : (∑ s,t s*gain w b s)=0 := by
    simp_rw [gain_eq]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_eq_zero; intro i _
    have e := first i; dsimp [z] at e
    simp_rw [mul_left_comm (t _) (w i)]; rw [← mul_sum,e,mul_zero]
  have cov (w v : I → ℝ) : 3*(∑ s,t s*(gain w b s*gain v b s))=
      (∑ i,w i)*(∑ i,v i)+2*(∑ i,w i*v i) := by
    have expand s : t s*(gain w b s*gain v b s)=∑ i,∑ j,(w i*v j)*(t s*(z s i*z s j)) := by
      simp_rw [gain_eq]; dsimp [z]
      simp only [sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; ring
    simp_rw [expand]; rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset I))]
    rw [mul_sum]; apply Eq.trans _ (show (∑ i,∑ j,w i*v j*(1+(if i=j then 2 else 0)))=_ by
      simp only [mul_add,mul_one,sum_add_distrib, mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,
        ← mul_sum,← sum_mul]; ring)
    apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro j _
    rw [← mul_sum,mul_left_comm,second]
  refine ⟨mean,cov,?_⟩; intro w v; constructor
  · intro eq; let d := fun i ↦ w i-v i
    have delta s : gain d b s=gain w b s-gain v b s := by
      simp_rw [gain_eq]; dsimp [d]; simp_rw [sub_mul,sum_sub_distrib]
    have zero : (∑ s,t s*(gain d b s*gain d b s))=0 := by
      apply sum_eq_zero; intro s _; rcases (nn s).eq_or_lt with e|e
      · rw [← e,zero_mul]
      · rw [delta,eq s e,sub_self,mul_zero,mul_zero]
    have pos := sum_nonneg (s := univ) (fun i _ ↦ mul_self_nonneg (d i)); have cc := cov d d
    rw [zero,mul_zero] at cc
    have sq : (∑ i,d i*d i)=0 := by nlinarith only [cc,pos,sq_nonneg (∑ i,d i)]
    funext i; exact sub_eq_zero.mp (mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg (d j))).mp sq i (mem_univ i)))
  · rintro rfl _ _; rfl

end MathlibExt.Combinatorics.PriorityCutInsertionFluctuations
