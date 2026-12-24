/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Union counts from thinned witnesses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and its clause-assignment representation, pp. 29–30. Vadhan counts satisfying
assignments using clause-assignment pairs. The independent clause-thinning experiment, estimator
and exact risk are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ClauseThinningUnionEstimator
open Finset
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

/-- **Corrected union indicator from independently retained witnesses.** Given a
finite witness set and a retain-or-drop report for every clause, report one minus the
product of a factor for each witness: $1-1/p$ if retained, and one otherwise. Thus only
the number of retained witnesses is needed. The inclusion probability must be positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and its clause-assignment representation, pp. 29–30. Vadhan represents a
satisfying assignment through its satisfied clauses. The thinned-witness score is defined here.
-/
noncomputable def score (p : ℝ) (S : Finset I) (x : I → Bool) : ℝ :=
  1-∏ i,if i ∈ S ∧ x i=true then 1-1/p else 1

/-- **Exact union-estimation risk under clause thinning.** Retain each of finitely
many clauses independently with common probability $0<p\le1$. Each assignment has a
fixed witness set, and may have any real weight. The weighted sum of corrected scores is unbiased
for the total weight of assignments with a witness. Its variance sums contributions only
from pairs of assignments with the same nonempty witness set. A signature of size $k$
contributes $((1-p)/p)^k$ times the square of its total assignment weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and its clause-assignment representation, pp. 29–30. Vadhan samples
clause-assignment pairs to estimate a DNF count. The clause-thinning estimator and covariance
formula are proved here. -/
theorem risk (p : ℝ) (pos : 0 < p) (hp : p ≤ 1) (S : X → Finset I) (w : X → ℝ) :
    let mass := fun x : I → Bool ↦ ∏ i,if x i then p else 1-p
    let E := fun f : (I → Bool) → ℝ ↦ ∑ x,mass x*f x
    let est := fun x ↦ ∑ a,w a*score p (S a) x
    let target := ∑ a,if (S a).Nonempty then w a else 0
    (∀ x,0 ≤ mass x) ∧ E est=target ∧ E (fun x ↦ (est x-target)^2)=
      ∑ a,∑ b,if S a=S b ∧ (S a).Nonempty then w a*w b*((1-p)/p)^(S a).card else 0 := by
  classical
  intro mass E est target
  let r := fun b : Bool ↦ if b then p else 1-p
  let v := fun (S : Finset I) i (b : Bool) ↦ if i ∈ S ∧ b=true then 1-1/p else 1
  let M := fun S (x : I → Bool) ↦ ∏ i,v S i (x i)
  have factor (f : I → Bool → ℝ) : E (fun x ↦ ∏ i,f i (x i))=∏ i,∑ b,r b*f i b := by
    change (∑ x : I → Bool,(∏ i,r (x i))*(∏ i,f i (x i)))=_
    simp_rw [← prod_mul_distrib]; rw [Fintype.prod_sum]
  have unit : (∑ x,mass x)=1 := by
    have f := factor (fun _ _ ↦ 1); simpa [E,r,Fintype.sum_bool] using f
  have avg (A : Finset I) : E (M A)=if A.Nonempty then 0 else 1 := by
    dsimp only [M]; rw [factor]; have pt i : (∑ b,r b*v A i b)=if i ∈ A then 0 else 1 := by
      rw [Fintype.sum_bool]; by_cases h : i ∈ A <;> simp [r,v,h]; field_simp; ring
    simp_rw [pt]; by_cases h : A.Nonempty
    · rw [ite_eq_left h]; obtain ⟨i,hi⟩ := h; exact prod_eq_zero (mem_univ i) (ite_eq_left hi)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have cross (A B : Finset I) : E (fun x ↦ M A x*M B x)=
      if A=B then ((1-p)/p)^A.card else 0 := by
    dsimp only [M]; simp_rw [← prod_mul_distrib]; rw [factor (fun i b ↦ v A i b*v B i b)]
    have row i : (∑ b,r b*(v A i b*v B i b))=if i ∈ A then
        (if i ∈ B then (1-p)/p else 0) else (if i ∈ B then 0 else 1) := by
      rw [Fintype.sum_bool]; by_cases a : i ∈ A <;> by_cases b : i ∈ B <;>
        simp [r,v,a,b] <;> field_simp <;> ring
    simp_rw [row]; by_cases eq : A=B
    · subst B; rw [ite_eq_left rfl]
      have same i : (if i ∈ A then (if i ∈ A then (1-p)/p else 0) else
          (if i ∈ A then 0 else 1))=if i ∈ A then (1-p)/p else 1 := by split_ifs <;> rfl
      simp_rw [same]; simp [div_pow]
    · rw [ite_eq_right eq]; obtain ⟨i,h⟩ : ∃ i,¬(i ∈ A ↔ i ∈ B) :=
        not_forall.mp (fun all ↦ eq (ext all))
      exact prod_eq_zero (mem_univ i) (by split_ifs <;> tauto)
  let hit := fun a ↦ if (S a).Nonempty then (1:ℝ) else 0
  let err := fun a x ↦ if (S a).Nonempty then -M (S a) x else 0
  have split a x : score p (S a) x=hit a+err a x := by
    dsimp only [score,hit,err,M,v]; by_cases h : (S a).Nonempty
    · simp [h,sub_eq_add_neg]
    · simp [not_nonempty_iff_eq_empty.mp h]
  have bias a : E (err a)=0 := by
    dsimp only [err]; by_cases h : (S a).Nonempty
    · simp only [h,ite_true,E,mul_neg,sum_neg_distrib]; change -E (M (S a))=_; rw [avg]; simp [h]
    · simp [h,E]
  have cov a b : E (fun x ↦ err a x*err b x)=if S a=S b ∧ (S a).Nonempty
      then ((1-p)/p)^(S a).card else 0 := by
    by_cases a0 : (S a).Nonempty
    · by_cases b0 : (S b).Nonempty
      · simpa only [err,a0,b0,ite_true,neg_mul_neg,and_true] using cross (S a) (S b)
      · have ne : S a ≠ S b := fun h ↦ b0 (h ▸ a0)
        simp [err,a0,b0,ne,E]
    · simp [err,a0,E]
  have centered x : est x-target=∑ a,w a*err a x := by
    dsimp [est,target]; simp_rw [split,mul_add,sum_add_distrib]
    have pt a : w a*hit a=(if (S a).Nonempty then w a else 0) := by simp [hit,mul_ite]
    simp_rw [pt]; ring
  have sumRule (g : X → (I → Bool) → ℝ) : E (fun x ↦ ∑ a,w a*g a x)=∑ a,w a*E (g a) := by
    dsimp only [E]; simp_rw [mul_sum]; rw [sum_comm]
    simp only [mul_left_comm (mass _) (w _) _,← mul_sum]
  refine ⟨fun x ↦ prod_nonneg (fun i _ ↦ by split_ifs <;> linarith),?_,?_⟩
  · have eq x : est x=target+∑ a,w a*err a x := by linarith [centered x]
    dsimp only [E]; simp_rw [eq,mul_add,sum_add_distrib,← sum_mul,unit,one_mul]
    change target+E (fun x ↦ ∑ a,w a*err a x)=_; rw [sumRule]; simp [bias]
  · have pt x : (est x-target)^2=∑ a,w a*(∑ b,w b*(err a x*err b x)) := by
      rw [centered,sq,sum_mul]; apply sum_congr rfl; intro a _
      simp_rw [mul_sum]; apply sum_congr rfl
      intro b _; ring
    simp_rw [pt]; rw [sumRule]; apply sum_congr rfl; intro a _; rw [sumRule,mul_sum]
    apply sum_congr rfl; intro b _; rw [cov]; split_ifs <;> ring

end MathlibExt.Combinatorics.ClauseThinningUnionEstimator
