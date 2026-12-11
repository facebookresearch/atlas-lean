/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The sharp bounded-score energy at total mass $k+r$ is $k+r^2$.**
For a cube table in $[0,1]$ with a specified sum, write that sum as an integer $k$ plus
$0\le r<1$. The largest sum of squares is $k+r^2$. Equality holds precisely when at most
one entry is interior. The fractional entry, if present, is $r$, and the bound is attained
for every prescribed mass in the feasible range.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for variance identities for two-valued
variables. The finite uniform optimization over all [0,1]-valued scores with a prescribed mean,
its integral rounding correction, and the full equality criterion are proved here rather than
attributed to the exercise. -/
theorem fixed_mean_cube_energy_maximum {n : ℕ} (k : ℕ) (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hk : (k : ℝ) + r ≤ (2 : ℝ) ^ n) :
    let ok := fun f : BoolCube n → ℝ => (∀ x,f x ∈ Set.Icc (0:ℝ) 1) ∧ (∑ x,f x)=(k:ℝ)+r
    let E := fun f : BoolCube n → ℝ => ∑ x,f x^2
    IsGreatest {s : ℝ | ∃ f,ok f ∧ E f=s} ((k:ℝ)+r^2) ∧
      ∀ f,ok f → (E f=(k:ℝ)+r^2 ↔ ∀ x y,f x ∈ Set.Ioo (0:ℝ) 1 → f y ∈ Set.Ioo (0:ℝ) 1 → x=y) := by
  classical
  intro ok E
  have sums (f : BoolCube n → ℝ) (bd : ∀ x,f x ∈ Set.Icc (0:ℝ) 1) (B : Finset (BoolCube n)) :
      ∃ j : ℕ,∃ t ∈ Set.Ico (0:ℝ) 1,(∑ x∈B,f x)=(j:ℝ)+t ∧ (∑ x∈B,f x^2) ≤ (j:ℝ)+t^2 ∧
        (((∑ x∈B,f x^2)=(j:ℝ)+t^2) ↔
          (∀ x∈B,∀ y∈B,f x ∈ Set.Ioo (0:ℝ) 1 → f y ∈ Set.Ioo (0:ℝ) 1 → x=y)) ∧
        ((∀ x∈B,f x=0 ∨ f x=1) ↔ t=0 ∧ (∑ x∈B,f x^2)=(j:ℝ)+t^2) := by
    induction B using Finset.induction_on with
    | empty => exact ⟨0,0,by norm_num,by simp,by simp,by simp,by simp⟩
    | @insert i B miss ih =>
      obtain ⟨j,t,ht,total,le,eq,all⟩ := ih
      let a := f i
      have a0 : 0≤a := (bd i).1; have a1 : a≤1 := (bd i).2
      let carry := if 1≤t+a then 1 else 0
      let u := t+a-(carry:ℕ)
      have cu : u∈Set.Ico (0:ℝ) 1 := by
        dsimp [u,carry]; split_ifs <;> norm_num <;> constructor <;> linarith [ht.1,ht.2]
      have bound : t^2+a^2≤(carry:ℕ)+u^2 := by
        dsimp [u,carry]; split_ifs with h
        · push_cast; nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr a1)]
        · push_cast; nlinarith only [mul_nonneg ht.1 a0]
      have sharp : t^2+a^2=(carry:ℕ)+u^2 ↔ t=0 ∨ a=0 ∨ a=1 := by
        dsimp [u,carry]; split_ifs with h
        · push_cast; have id : (t^2+a^2)-(1+(t+a-1)^2)= -2*((1-t)*(1-a)) := by ring
          constructor
          · intro e; have v : (1-t)*(1-a)=0 := by linarith only [e,id]
            exact Or.inr (Or.inr (by rcases mul_eq_zero.mp v with z|z <;> linarith [ht.2]))
          · rintro (z|z|z) <;> nlinarith [ht.2]
        · push_cast; have id : (t+a)^2-(t^2+a^2)=2*t*a := by ring
          constructor
          · intro e
            have v : t*a=0 := by nlinarith only [e,id]
            rcases mul_eq_zero.mp v with z|z <;> simp [z]
          · rintro (z|z|z) <;> nlinarith [ht.1]
      have split : a^2+(∑ x∈B,f x^2)=(j:ℝ)+carry+u^2 ↔
          (∑ x∈B,f x^2)=(j:ℝ)+t^2 ∧ (t=0 ∨ a=0 ∨ a=1) := by
        rw [←sharp]; constructor
        · intro h; constructor <;> linarith only [le,bound,h]
        · rintro ⟨h,g⟩; linarith only [h,g]
      refine ⟨j+carry,u,cu,?_,?_,?_,?_⟩ <;> rw [sum_insert miss] <;> push_cast
      · dsimp [u]; rw [total]; ring
      · linarith only [le,bound]
      · change a^2+_=_ ↔ _; rw [split]; constructor
        · rintro ⟨hit,z⟩ x hx y hy ix iy; rcases z with t0|a0|a1
          · have endpoints := all.mpr ⟨t0,hit⟩; grind
          · grind [eq.mp hit]
          · grind [eq.mp hit]
        · intro single
          have hit := eq.mpr (fun x hx y hy =>
            single x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
          refine ⟨hit,?_⟩; by_cases ai : f i ∈ Set.Ioo (0:ℝ) 1
          · left; suffices e : ∀ x∈B,f x=0 ∨ f x=1 from (all.mp e).1
            intro x hx; by_contra! h
            have xx := single i (mem_insert_self ..) x (mem_insert_of_mem hx) ai
              (by constructor <;> grind [bd x])
            exact miss (xx ▸ hx)
          · grind
      · simp only [forall_mem_insert]
        change ((a=0 ∨ a=1) ∧ _) ↔ u=0 ∧ a^2+_=_
        rw [split,all]; constructor
        · rintro ⟨az,tz,hit⟩; refine ⟨?_,hit,Or.inl tz⟩
          rcases az with h|h <;> simp [u,carry,tz,h]
        · rintro ⟨uz,hit,which⟩; dsimp only [u,carry] at uz
          split_ifs at uz <;> push_cast at uz <;> grind
  have result f (fit : ok f) : E f ≤ k+r^2 ∧ (E f=k+r^2 ↔
      ∀ x y,f x ∈ Set.Ioo (0:ℝ) 1 → f y ∈ Set.Ioo (0:ℝ) 1 → x=y) := by
    obtain ⟨j,t,ht,total,bound,eq,_⟩ := sums f fit.1 univ
    have h := total.symm.trans fit.2
    have same : j=k := by
      rcases lt_trichotomy j k with l|l|l
      · have gap : (j:ℝ)+1≤k := by exact_mod_cast l
        linarith only [h,gap,ht.2,hr.1]
      · exact l
      · have gap : (k:ℝ)+1≤j := by exact_mod_cast l
        linarith only [h,gap,hr.2,ht.1]
    subst j
    have tr : t=r := by linarith only [h]
    subst t; simpa only [E,mem_univ,true_implies] using And.intro bound eq
  have kn : k≤Fintype.card (BoolCube n) := by
    rw [card_boolCube]; exact_mod_cast (by linarith [hr.1] : (k:ℝ)≤2^n)
  obtain ⟨B,_,size⟩ := exists_subset_card_eq (s := (univ : Finset (BoolCube n))) (by simpa using kn)
  by_cases full : B=univ
  · have kr : (k:ℝ)=(2:ℝ)^n := by
      rw [full] at size; have nat : k=2^n := by simpa using size.symm
      exact_mod_cast nat
    have rz : r=0 := by linarith [hr.1]
    subst r
    exact ⟨⟨⟨fun _ => 1,by simp [ok,kr],by simp [E,kr]⟩,
      fun _ ⟨f,h,e⟩ => e ▸ (result f h).1⟩,fun f h => (result f h).2⟩
  · obtain ⟨z,miss⟩ : ∃ z,z∉B := by by_contra! h; exact full (eq_univ_of_forall h)
    let f := fun x => if x∈B then (1:ℝ) else if x=z then r else 0
    have e x : f x=(if x∈B then (1:ℝ) else 0)+(if x=z then r else 0) := by
      by_cases l : x∈B <;> by_cases h : x=z <;> simp_all [f]
    have fit : ok f := by
      refine ⟨?_,?_⟩
      · intro x; dsimp [f]; split_ifs <;> constructor <;> linarith [hr.1,hr.2]
      · simp_rw [e,sum_add_distrib]; simp [size]
    have one : E f=k+r^2 := (result f fit).2.mpr (by
      intro x y hx hy; dsimp [f] at hx hy; split_ifs at hx hy <;> grind)
    exact ⟨⟨⟨f,fit,one⟩,fun _ ⟨g,h,v⟩ => v ▸ (result g h).1⟩,fun f h => (result f h).2⟩

end BooleanCube
