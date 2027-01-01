/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **One- and two-control wins bound a two-case win, with a sharp survival-profile deficit.**
Use ranks $0,\ldots,n$ with $n\ge1$. Rank $i$ beats exactly the control slots $j<i$ among
$0,\ldots,n-1$. Draw case ranks independently from the same rank law, independently of the
uniform control draws. Observe the chance of a case beating one control and of beating two
independent controls. Match these
reads to a mixture of uniform ranks and a fair endpoint pair. Among all rank laws
matching both, this mixture alone minimizes the chance that two independent cases
beat the *same* control. The excess probability equals mean squared survival error.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses independent product sampling. The sharp
lower bound for two-case rank wins is proved here. -/
theorem cross_rank_minimum_frontier (n : ℕ) (pn : 0 < n) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    let q := fun i : Fin (n+1) => a/(n+1)+(if i=0 then (1-a)/2 else 0)+
      (if i=Fin.last n then (1-a)/2 else 0)
    let S := fun (p : Fin (n+1) → ℝ) (j : Fin n) => ∑ i,if j.val < i.val then p i else 0
    let M := fun (p : Fin (n+1) → ℝ) (k : ℕ) => ∑ i,p i*((i.val:ℝ)/n)^k
    let W := fun p => (∑ j,(S p j)^2)/(n:ℝ)
    (∀ i,0≤q i) ∧ (∑ i,q i)=1 ∧ ∀ p : Fin (n+1) → ℝ,(∑ i,p i)=1 →
      M p 1=M q 1 → M p 2=M q 2 →
        W p-W q=(∑ j,(S p j-S q j)^2)/n ∧ (W p=W q ↔ p=q) := by
  classical
  intro q S M W; have pos : 0<(n:ℝ) := by exact_mod_cast pn
  have norm : ∑ i,q i=1 := by
    dsimp only [q]; simp [sum_add_distrib,nsmul_eq_mul]; field_simp; ring
  have surv (j : Fin n) : S q j=(1-a)/2+a*((n:ℝ)-j.val)/(n+1) := by
    have seteq : (univ.filter fun i : Fin (n+1) => j.val < i.val)=Ioi j.castSucc := by
      ext i; simp; rfl
    have card : ((Ioi j.castSucc).card:ℝ)=(n:ℝ)-j.val := by
      rw [Fin.card_Ioi]; change ((n+1-1-j.val:ℕ):ℝ)=_
      rw [Nat.add_sub_cancel,Nat.cast_sub j.isLt.le]
    dsimp only [S,q]; simp_rw [ite_add_zero]; rw [sum_add_distrib,sum_add_distrib]
    simp only [←sum_filter,seteq,sum_const,nsmul_eq_mul]; rw [card]
    have zero : (0:Fin (n+1))∉Ioi j.castSucc := by simp
    have last : Fin.last n∈Ioi j.castSucc := mem_Ioi.mpr j.castSucc_lt_last
    have emp : ((Ioi j.castSucc).filter fun i => i=0)=∅ := by ext i; simp; grind
    have single : ((Ioi j.castSucc).filter fun i => i=Fin.last n)={Fin.last n} := by
      ext i; simp; grind
    rw [emp,single,card_empty,card_singleton]; push_cast; ring
  have prefixSum (i : Fin (n+1)) (f : ℕ → ℝ) :
      (∑ j : Fin n,if j.val < i.val then f j.val else 0)=∑ j∈range i.val,f j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val then f j else 0) n,←sum_filter]
    congr 1; ext j; simp; omega
  have lin (v : Fin (n+1) → ℝ) (f : ℕ → ℝ) :
      ∑ j : Fin n,S v j*f j.val=∑ i,v i*(∑ j∈range i.val,f j) := by
    dsimp only [S]; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [←prefixSum i f,mul_sum]; apply sum_congr rfl; intro j _; split_ifs <;> ring
  have sq (k : ℕ) : (∑ j∈range k,(2*(j:ℝ)+1))=(k:ℝ)^2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  refine ⟨fun i => by
    dsimp only [q]; split_ifs <;>
      nlinarith [div_nonneg ha.1 (show 0≤(n:ℝ)+1 by positivity),ha.2],norm,?_⟩
  intro p total m1 m2; let u := fun (j : Fin n) => S p j-S q j
  have conv (v : Fin (n+1) → ℝ) k : (∑ i,v i*(i.val:ℝ)^k)=M v k*(n:ℝ)^k := by
    dsimp only [M]; rw [sum_mul]; apply sum_congr rfl; intro i _; rw [div_pow]; field_simp
  have zero : ∑ j,u j=0 := by
    have l := lin p (fun _ => 1); have r := lin q (fun _ => 1)
    simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at l r
    dsimp only [u]; rw [sum_sub_distrib,l,r]
    have h := (conv p 1).trans (by rw [m1,←conv]); simpa using sub_eq_zero.mpr h
  have wt : ∑ j,u j*(2*(j.val:ℝ)+1)=0 := by
    have l := lin p (fun j => 2*(j:ℝ)+1); have r := lin q (fun j => 2*(j:ℝ)+1)
    simp_rw [sq] at l r
    dsimp only [u]; simp_rw [sub_mul,sum_sub_distrib]; rw [l,r,conv,conv,m2]; ring
  have ortho : ∑ j,u j*S q j=0 := by
    have id j : u j*S q j=(((1-a)/2+a*((n:ℝ)+1/2)/(n+1))*u j)-
        (a/(2*(n+1)))*(u j*(2*(j.val:ℝ)+1)) := by rw [surv]; field_simp; ring
    simp_rw [id]; rw [sum_sub_distrib,←mul_sum,←mul_sum,zero,wt]; ring
  have eq : W p-W q=(∑ j,(u j)^2)/n := by
    dsimp only [W]; rw [←sub_div,←sum_sub_distrib]
    have id j : (S p j)^2-(S q j)^2=(u j)^2+2*(u j*S q j) := by
      dsimp [u]; ring
    simp_rw [id]; rw [sum_add_distrib,←mul_sum,ortho]; ring
  refine ⟨eq,⟨?_,?_⟩⟩
  · intro tie; rw [tie,sub_self] at eq; have z := (div_eq_zero_iff.mp eq.symm).resolve_right pos.ne'
    have all j : u j=0 := sq_eq_zero_iff.mp (le_antisymm
      ((single_le_sum (fun i _ => sq_nonneg (u i)) (mem_univ j)).trans_eq z) (sq_nonneg _))
    let tail := fun (v : Fin (n+1) → ℝ) (i : ℕ) => ∑ j,if i≤j.val then v j else 0
    have same (k : ℕ) : tail p k=tail q k := by
      rcases k with _|k
      · simp [tail,norm,total]
      by_cases h : k<n
      · exact sub_eq_zero.mp (all ⟨k,h⟩)
      · have no (j : Fin (n+1)) : ¬k+1≤j.val := by omega
        simp [tail,no]
    have step (v : Fin (n+1) → ℝ) (i : Fin (n+1)) : tail v i.val=v i+tail v (i.val+1) := by
      have id (j : Fin (n+1)) : (if i.val≤j.val then v j else 0)=
          (if j=i then v j else 0)+(if i.val+1≤j.val then v j else 0) := by
        by_cases e : j=i
        · subst j; simp
        have ne : j.val≠i.val := fun h => e (Fin.ext h)
        rw [ite_eq_right e,zero_add]
        by_cases lo : i.val≤j.val <;> simp [lo,show (i.val+1≤j.val) ↔ i.val≤j.val by omega]
      dsimp only [tail]; simp_rw [id]; rw [sum_add_distrib]; simp
    funext i; have e := same i.val; rw [step,step,same (i.val+1)] at e; linarith only [e]
  · rintro rfl; rfl

end MathlibExt.Probability
