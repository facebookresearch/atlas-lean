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
open Finset Set
open scoped BigOperators

/-- **Two-step state-specific refresh with an exceptional holding probability.**
On a finite set of at least three labels, let $p$ be a strictly positive probability law.
At a step, stay at label $i$ with chance $s_i\in(0,1)$ and otherwise redraw from $p$.
All labels except $e$ use a common hold $c$, with $s_e\ne c$. Can two steps be represented
by one such step with a different common redraw law? Require the candidate redraw law to be
strictly positive and its holds to lie in $[0,1)$. Write $q=\sum_i p_i(1-s_i)$. The representation
exists exactly when $s_e^2(2c+q)\ge(1-s_e)p_e(s_e-c)^2$ at the exceptional site $e$.
Every representation then has the same redraw distribution and holds. In particular
closure under squaring can fail even though all one-step probabilities are positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.26, p. 214, uses a common retention chance and a fresh draw
from the reference law. The square-closure test with one exceptional input retention is proved
here. -/
theorem state_refresh_square_closure {I : Type*} [Fintype I] [DecidableEq I]
    (p s : I → ℝ) (e j k : I) (je : j ≠ e) (ke : k ≠ e) (jk : j ≠ k)
    (pp : ∀ i, 0 < p i) (unit : ∑ i, p i = 1) (hs : ∀ i, s i ∈ Set.Ioo (0 : ℝ) 1)
    (c : ℝ) (exceptional : s e ≠ c) (ordinary : ∀ i, i ≠ e → s i = c) :
    let K := fun u v : I → ℝ => fun i j => (if i=j then v i else 0)+(1-v i)*u j
    let Q := fun i j => ∑ l,K p s i l*K p s l j
    let q := ∑ i,p i*(1-s i); let D := 2*c+q
    let g := fun i => if i=e then (c+s e+q)/D else 1
    let Z := ∑ i,p i*g i; let u := fun i => p i*g i/Z
    let h := fun i => 1-(1-s i)*D*g i*Z
    let fit := fun a b : I → ℝ => (∀ i,0<a i) ∧ (∑ i,a i)=1 ∧ (∀ i,b i∈Set.Ico (0:ℝ) 1) ∧ K a b=Q
    ((∃ a b,fit a b) ↔ (1-s e)*p e*(s e-c)^2≤s e^2*D) ∧ h e < (s e)^2 ∧
      ∀ a b,fit a b ↔ (1-s e)*p e*(s e-c)^2≤s e^2*D ∧ a=u ∧ b=h := by
  classical
  intro K Q q D g Z u h fit
  have pc : 0<c := (ordinary j je) ▸ (hs j).1
  have pq : 0<q := sum_pos (fun i _ => mul_pos (pp i) (sub_pos.mpr (hs i).2)) ⟨e,mem_univ _⟩
  have pd : 0<D := by dsimp only [D]; positivity
  have pg i : 0<g i := by
    dsimp only [g]; split_ifs
    · exact div_pos (add_pos (add_pos pc (hs e).1) pq) pd
    · exact zero_lt_one
  have pz : 0<Z := sum_pos (fun i _ => mul_pos (pp i) (pg i)) ⟨e,mem_univ _⟩
  have pu i : 0<u i := div_pos (mul_pos (pp i) (pg i)) pz
  have sumU : (∑ i,u i)=1 := by dsimp only [u]; rw [←sum_div,div_self pz.ne']
  have box i : h i<1 := by
    dsimp only [h]; linarith only [mul_pos (mul_pos (mul_pos (sub_pos.mpr (hs i).2) pd) (pg i)) pz]
  have form i l : Q i l=(if i=l then s i^2 else 0)+(1-s i)*p l*(s i+s l+q) := by
    have prod t : K p s i t*K p s t l=
        (if i=t then (if t=l then s i^2 else 0)+s i*(1-s i)*p l else 0)+
        (if t=l then (1-s i)*p l*s l else 0)+((1-s i)*p l)*(p t*(1-s t)) := by
      by_cases a : i=t
      · subst t; by_cases b : i=l
        · subst l; simp [K]; ring
        · simp [K,b]; ring
      · by_cases b : t=l
        · subst l; simp [K,a]; ring
        · simp [K,a,b]; ring
    dsimp only [Q]; simp_rw [prod,sum_add_distrib,←mul_sum]; simp [q]; split_ifs <;> ring
  have mass i : (∑ l,Q i l)=1 := by
    have one i : (∑ l,K p s i l)=1 := by dsimp only [K]; rw [sum_add_distrib,←mul_sum,unit]; simp
    dsimp only [Q]; rw [sum_comm]; simp_rw [←mul_sum,one,mul_one,one]
  have mult i l (ne : i≠l) : D*g i*g l=s i+s l+q := by
    by_cases a : i=e <;> by_cases b : l=e
    · exact False.elim (ne (a.trans b.symm))
    · subst i; simp [g,b,ordinary _ b]; field_simp [pd.ne']; ring
    · subst l; simp [g,a,ordinary _ a]; field_simp [pd.ne']
    · simp [g,a,b,ordinary _ a,ordinary _ b,D]; ring
  have off i l (ne : i≠l) : K u h i l=Q i l := by
    rw [form]; simp only [K,ite_eq_right ne,zero_add]; dsimp only [h,u]; rw [←mult i l ne]
    field_simp [pz.ne']; ring
  have full : K u h=Q := by
    funext i l; by_cases ne : i≠l; · exact off i l ne
    obtain rfl := not_not.mp ne
    have row : (∑ l,K u h i l)=1 := by dsimp only [K]; rw [sum_add_distrib,←mul_sum,sumU]; simp
    have eq := row.trans (mass i).symm
    rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ _ (mem_univ i)] at eq
    have rest : (∑ l∈univ.erase i,K u h i l)=∑ l∈univ.erase i,Q i l := sum_congr rfl
      (fun l hl => off i l (Ne.symm (ne_of_mem_erase hl)))
    linarith only [eq,rest]
  have diag i : h i=s i^2+(1-s i)*p i*((2*s i+q)-D*(g i)^2) := by
    have z := congrFun (congrFun full i) i; rw [form] at z; simp only [K,ite_true] at z
    have contribution : (1-h i)*u i=(1-s i)*p i*D*(g i)^2 := by
      dsimp only [h,u]; field_simp [pz.ne']; ring
    rw [contribution] at z; linarith only [z]
  have cost : h e*D=s e^2*D-(1-s e)*p e*(s e-c)^2 := by
    have z := diag e; simp only [g,ite_true] at z
    field_simp [pd.ne'] at z; dsimp only [D] at z ⊢; linear_combination z
  have crit : 0≤h e ↔ (1-s e)*p e*(s e-c)^2≤s e^2*D := by
    rw [←mul_nonneg_iff_of_pos_right pd,cost,sub_nonneg]
  have loss : h e<(s e)^2 := by
    apply (mul_lt_mul_iff_left₀ pd).mp
    rw [cost]; exact sub_lt_self _ (mul_pos (mul_pos (sub_pos.mpr (hs e).2) (pp e))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr exceptional)))
  have eqof a b (ok : fit a b) : a=u ∧ b=h := by
    obtain ⟨pa,one,bnd,eq⟩ := ok; rw [←full] at eq
    have cell i l (ne : i≠l) : (1-b i)*a l=(1-h i)*u l := by
      have z := congrFun (congrFun eq i) l; simpa only [K,ite_eq_right ne,zero_add] using z
    have cross l : a l*u e=u l*a e := by
      by_cases le : l=e; · rw [le,mul_comm]
      have pair (i : I) (ie : i≠e) (il : i≠l) : a l*u e=u l*a e := by
        apply mul_left_cancel₀ (sub_pos.mpr (bnd i).2).ne'
        linear_combination u e*(cell i l il)-u l*(cell i e ie)
      by_cases jl : j=l; · exact pair k ke (jl ▸ jk.symm)
      exact pair j je jl
    have norm := sum_congr (s₁ := univ) rfl (fun i _ => cross i)
    simp only [←sum_mul,one,sumU,one_mul] at norm
    have au : a=u := funext fun i => mul_right_cancel₀ (pu e).ne' (by rw [cross,norm])
    refine ⟨au,funext fun i => ?_⟩; rw [au] at cell
    have same l (il : i≠l) := mul_right_cancel₀ (pu l).ne' (cell i l il)
    by_cases ie : i=e
    · subst i; linarith only [same j je.symm]
    · linarith only [same e ie]
  have characterization a b : fit a b ↔ (1-s e)*p e*(s e-c)^2≤s e^2*D ∧ a=u ∧ b=h := by
    refine ⟨fun ok => ?_,?_⟩
    · obtain ⟨au,bh⟩ := eqof a b ok; exact ⟨crit.mp (bh ▸ (ok.2.2.1 e).1),au,bh⟩
    · rintro ⟨bound,rfl,rfl⟩; refine ⟨pu,sumU,fun i => ⟨?_,box i⟩,full⟩
      by_cases ie : i=e; · subst i; exact crit.mpr bound
      rw [diag]; simp [g,ie,ordinary _ ie,D]; nlinarith only [sq_nonneg c]
  exact ⟨⟨fun ⟨a,b,v⟩ => ((characterization a b).mp v).1,
    fun v => ⟨u,h,(characterization _ _).mpr ⟨v,rfl,rfl⟩⟩⟩,loss,characterization⟩

end MathlibExt.Probability
