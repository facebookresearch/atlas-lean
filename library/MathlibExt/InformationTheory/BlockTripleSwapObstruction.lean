/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A deficit of labels in one audit block is exactly what can hide a bank-mass swap.**
Two banks contain unequal numbers of labels, with more on the left. Partition both into the same
finite nonempty set of named blocks; each block contains at least one label on each side. Give
each bank its own strictly positive normalized profile. Swap their total masses $x$ and $1-x$,
with $0<x<1$ and $x\ne1/2$, preserving both profiles. Merging one left and one right label
increases the pair-match probability by twice their product, unaffected by the swap. Now read
the increase in triple-match probability for every within-block left/right merger. There exist
profiles hiding the swap from every such read if and only if some block has fewer left labels
than right labels. In every hidden case both profiles are constant with the same per-label value
throughout each block; different blocks need not have the same value.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §1.2, p. 13, defines power sums in the Rényi entropy formula.
Proved here: the exact audit-block size obstruction for third-order collision probes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem block_triple_swap_obstruction {K : Type*} [Fintype K]
    (L R : K → ℕ) (live : ∀ i, 0 < L i ∧ 0 < R i) (size : (∑ i, R i) < ∑ i, L i)
    (x : ℝ) (mass : x ∈ Set.Ioo (0 : ℝ) 1) (skew : x ≠ 1 / 2) :
    let good:=fun (n : K → ℕ) (p : (i : K) → Fin (n i) → ℝ) =>
      (∀ i j,0<p i j) ∧ ∑ i,∑ j,p i j=1
    let t:=fun a b : ℝ => a*b*(a+b)
    let blind:=fun (p : (i : K) → Fin (L i) → ℝ) (q : (i : K) → Fin (R i) → ℝ) =>
      ∀ i j k,t (x*p i j) ((1-x)*q i k)=t ((1-x)*p i j) (x*q i k)
    ((∃ p q,good L p ∧ good R q ∧ blind p q) ↔ ∃ i,L i<R i) ∧
      ∀ p q,good L p → good R q → (blind p q ↔ ∃ a : K → ℝ,∀ i,
        (∀ j,p i j=a i) ∧ ∀ j,q i j=a i) := by
  classical
  intro good t blind
  have localEq u v (up : 0<u) (vp : 0<v) :
      t (x*u) ((1-x)*v)=t ((1-x)*u) (x*v) ↔ u=v := by
    constructor
    · intro h; have nz : x*(1-x)*u*v*(2*x-1)≠0 := mul_ne_zero
        (mul_pos (mul_pos (mul_pos mass.1 (sub_pos.mpr mass.2)) up) vp).ne'
        (by intro e; apply skew; linarith)
      apply mul_left_cancel₀ nz; dsimp only [t] at h; linear_combination h
    · rintro rfl; dsimp only [t]; ring
  have eqv p q (hp : good L p) (hq : good R q) : blind p q ↔ ∃ a : K → ℝ,∀ i,
      (∀ j,p i j=a i) ∧ ∀ j,q i j=a i := by
    constructor
    · intro h
      let l:=fun i => (⟨0,(live i).1⟩ : Fin (L i)); let r:=fun i => (⟨0,(live i).2⟩ : Fin (R i))
      have same i j k := (localEq _ _ (hp.1 i j) (hq.1 i k)).mp (h i j k)
      exact ⟨fun i=>q i (r i),fun i=>⟨fun j=>same i j _,
        fun k=>(same i (l i) k).symm.trans (same i _ _)⟩⟩
    · rintro ⟨a,h⟩ i j k
      exact (localEq _ _ (hp.1 i j) (hq.1 i k)).mpr (((h i).1 j).trans ((h i).2 k).symm)
  refine ⟨?_,eqv⟩; constructor
  · rintro ⟨p,q,hp,hq,h⟩; obtain ⟨a,ha⟩:=(eqv _ _ hp hq).mp h; by_contra! no
    have strict : ∃ i,R i<L i := by
      by_contra! all; exact (not_le.mpr size) (sum_le_sum (fun i _=>all i))
    obtain ⟨i,lt⟩:=strict
    have ap j : 0<a j := ((ha j).1 ⟨0,(live j).1⟩) ▸ hp.1 j ⟨0,(live j).1⟩
    have less : (∑ j,(R j:ℝ)*a j)<∑ j,(L j:ℝ)*a j := sum_lt_sum
      (fun j _=>mul_le_mul_of_nonneg_right (by exact_mod_cast no j) (ap j).le)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_right (by exact_mod_cast lt) (ap i)⟩
    have pl:=hp.2; have pr:=hq.2; simp_rw [fun i j=>(ha i).1 j] at pl
    simp_rw [fun i j=>(ha i).2 j] at pr
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at pl pr
    linarith only [pl,pr,less]
  · rintro ⟨i,lt⟩; let N:ℝ:=∑ j,(L j:ℝ); let M:ℝ:=∑ j,(R j:ℝ)
    have big : M<N := by dsimp only [N,M]; exact_mod_cast size
    let k:=(N-M)/((R i:ℝ)-L i)
    have kp : 0<k := div_pos (sub_pos.mpr big) (sub_pos.mpr (by exact_mod_cast lt))
    have ke : k*((R i:ℝ)-L i)=N-M := div_mul_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast lt.ne'))
    let v:=fun j:K => 1+if j=i then k else 0; let Z:=N+(L i:ℝ)*k
    have zp : 0<Z := by
      dsimp only [Z]; have mp : 0≤M := by dsimp only [M]; positivity
      exact add_pos_of_pos_of_nonneg (mp.trans_lt big) (mul_nonneg (by positivity) kp.le)
    have pr j : 0<v j := by dsimp only [v]; split <;> linarith
    have norm (n:K→ℕ) : (∑ j,(n j:ℝ)*v j)=(∑ j,(n j:ℝ))+(n i:ℝ)*k := by
      simp only [v,mul_add,mul_one,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    have lsum : (∑ j,(L j:ℝ)*v j)=Z := norm L
    have rsum : (∑ j,(R j:ℝ)*v j)=Z := by rw [norm]; change M+_=N+_; linarith only [ke]
    let a:=fun j=>v j/Z
    have use (n:K→ℕ) (h : (∑ j,(n j:ℝ)*v j)=Z) : good n (fun j _=>a j) := by
      refine ⟨fun j _=>div_pos (pr j) zp,?_⟩
      simp only [a,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp_rw [←mul_div_assoc]; rw [←sum_div,h,div_self zp.ne']
    have hl:=use L lsum; have hr:=use R rsum
    exact ⟨_,_,hl,hr,(eqv _ _ hl hr).mpr ⟨a,fun _=>⟨fun _=>rfl,fun _=>rfl⟩⟩⟩

end InformationTheory
