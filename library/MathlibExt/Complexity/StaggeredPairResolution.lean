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

/-- **Staggered pair bins have a sharp quadratic price in fine-grid variation distance.**
Index each half of a $2(n+1)$-site line inward from its nearest endpoint. The two
staggered partitions together observe each endpoint and each consecutive pair sum.
If all bin differences are at most $e$ in magnitude, the fine-grid total variation is
at most $(n+1)(n+2)e/2$. Two disjoint probability laws attain it with variation one,
so neither the constant nor its quadratic growth can be improved.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, asks about variation distance on a finite
law. The sharp amplification for two staggered histogram grids is proved here. -/
theorem staggered_pair_resolution (n : ℕ) :
    let K := ∑ i : Fin (n+1),((i.val:ℝ)+1)
    let ok := fun (a b : Fin (n+1) → ℝ) e => |a 0|≤e ∧ |b 0|≤e ∧
      (∀ i : Fin n,|a i.castSucc+a i.succ|≤e ∧ |b i.castSucc+b i.succ|≤e) ∧
      |a (Fin.last n)+b (Fin.last n)|≤e
    let tv := fun (a b : Fin (n+1) → ℝ) => (∑ i,(|a i|+|b i|))/2
    K=((n:ℝ)+1)*(n+2)/2 ∧ (∀ a b e,ok a b e → tv a b≤K*e) ∧
      ∃ u v : Fin (n+1) → ℝ,(∀ i,0≤u i ∧ 0≤v i ∧ u i*v i=0) ∧ (∑ i,(u i+v i))=1 ∧
        ok (u-v) (v-u) (1/K) ∧ tv (u-v) (v-u)=1 := by
  intro K ok tv
  have sum (m : ℕ) : (∑ i : Fin m,((i.val:ℝ)+1))=(m:ℝ)*(m+1)/2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]; ring
  have eq : K=((n:ℝ)+1)*(n+2)/2 := by dsimp only [K]; rw [sum]; push_cast; ring
  have pos : 0<K := eq ▸ (by positivity)
  have path (a : Fin (n+1) → ℝ) (e : ℝ) (h0 : |a 0|≤e) (h : ∀ i : Fin n,|a i.castSucc+a i.succ|≤e) :
      ∀ i,|a i|≤(i.val+1:ℝ)*e := by
    apply Fin.induction
    · simpa using h0
    · intro i ih; have tri := abs_sub (a i.castSucc+a i.succ) (a i.castSucc)
      rw [add_sub_cancel_left] at tri
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at ih ⊢
      linarith only [tri,h i,ih]
  refine ⟨eq,?_,?_⟩
  · rintro a b e ⟨l,r,adj,_⟩; have L := path a e l fun i => (adj i).1
    have R := path b e r fun i => (adj i).2
    dsimp only [tv,K]; rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),Finset.sum_mul,Finset.sum_mul]
    exact sum_le_sum fun i _ => by linarith only [L i,R i]
  · let f := fun i : Fin (n+1) => ((-1:ℝ)^i.val)*((i.val:ℝ)+1)/K
    let u := fun i => max 0 (f i); let v := fun i => max 0 (-f i)
    have split i : u i-v i=f i ∧ u i+v i=|f i| ∧ u i*v i=0 := by
      dsimp only [u,v]; rcases le_or_gt 0 (f i) with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),abs_of_nonneg h]
        exact ⟨by ring,by ring,by ring⟩
      · rw [max_eq_left h.le,max_eq_right (neg_nonneg.mpr h.le),abs_of_neg h]
        exact ⟨by ring,by ring,by ring⟩
    have amp i : |f i|=((i.val:ℝ)+1)/K := by
      dsimp only [f]
      rw [abs_div,abs_mul,abs_pow]
      norm_num [abs_of_pos pos,abs_of_nonneg (show 0≤(i.val:ℝ)+1 by positivity)]
    have mass : ∑ i,|f i|=1 := by simp_rw [amp]; rw [←sum_div]; exact div_self pos.ne'
    have neg i : v i-u i= -f i := by linarith only [(split i).1]
    have edge (i : Fin n) : |f i.castSucc+f i.succ|=1/K := by
      dsimp only [f,Fin.val_succ,Fin.val_castSucc]; push_cast
      rw [pow_succ,←add_div,show _+_ = -((-1:ℝ)^i.val) by ring,abs_div,abs_neg,abs_pow]
      norm_num [abs_of_pos pos]
    refine ⟨u,v,fun i => ⟨le_max_left _ _,le_max_left _ _,(split i).2.2⟩,?_,?_,?_⟩
    · simpa only [fun i => (split i).2.1] using mass
    · dsimp only [ok,Pi.sub_apply]; simp_rw [fun i => (split i).1,neg]
      have ep : |f 0|=1/K := by simpa using amp 0
      refine ⟨ep.le,by rw [abs_neg]; exact ep.le,fun i => ⟨(edge i).le,?_⟩,?_⟩
      · rw [←neg_add,abs_neg,edge]
      · simp [pos.le]
    · dsimp only [tv,Pi.sub_apply]; simp_rw [fun i => (split i).1,neg,abs_neg]
      rw [sum_add_distrib,mass]; norm_num

end MathlibExt.Probability
