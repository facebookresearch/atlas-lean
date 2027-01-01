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

/-- **Two normalized match cohorts recover their unseen baseline at three different label sizes.**
On a finite alphabet take a strictly positive label law. In each of two surveys an independent
redraw sometimes replaces a retained copy; report the named label only on matches, with no raw
match fraction. Write $S$ for the sum of squared baseline masses. In effective coordinates its
cohort profile is $p_i+t(p_i^2-Sp_i)$ with $0<t<1/S$. The two unknown survey settings are
strictly ordered within each fit, and both candidate laws have total mass one. If the first
baseline has three distinct masses, equality of both normalized profiles forces equality of the
baselines and both settings. No relationship between the two unrecorded retentions is assumed.
Two distinct masses alone need not identify a baseline.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent draws on a finite space
with positive masses. The normalized lag-cohort identification criterion is proved here. -/
theorem conditional_lagged_collision_inverse {I : Type} [Fintype I] (p P : I → ℝ)
    (hp : ∀ i, 0 < p i) (hP : ∀ i, 0 < P i) (unit : ∑ i, p i = 1)
    (unit' : ∑ i, P i = 1) (x y X Y : ℝ) (sep : ∃ i j k, p i < p j ∧ p j < p k) :
    let S := fun (a : I → ℝ) => ∑ i,(a i)^2
    let v := fun (a : I → ℝ) i => a i*(a i-S a)
    let R := fun a t i => a i+t*v a i
    0<x → x<y → y*S p<1 → 0<X → X<Y → Y*S P<1 →
      ((R p x=R P X ∧ R p y=R P Y) ↔ p=P ∧ x=X ∧ y=Y) := by
  intro S v R px xy ys pX XY YS
  have sz a (nz : ∀ i,0≤a i) (h : ∑ i,a i=1) : 0<S a := by
    by_contra! low; have z := le_antisymm low (sum_nonneg fun i _ => sq_nonneg (a i))
    have all := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).mp z
    have each i : a i=0 := by nlinarith only [all i (mem_univ i)]
    simp [each] at h
  have ps := sz _ (fun i => (hp i).le) unit; have pS := sz _ (fun i => (hP i).le) unit'
  constructor
  · rintro ⟨left,right⟩; let B := (y-x)/(Y-X); let c := x-X*B; let A := 1-c*S p
    have eqB : B*(Y-X)=y-x := div_mul_cancel₀ _ (sub_pos.mpr XY).ne'
    have flow i : v P i=B*v p i := by
      have a := congrFun left i; have b := congrFun right i; dsimp only [R] at a b
      apply mul_right_cancel₀ (sub_pos.mpr XY).ne'; linear_combination a-b-v p i*eqB
    have par i : P i=p i*(A+c*p i) := by
      have a := congrFun left i; dsimp only [R] at a; rw [flow] at a
      dsimp only [A,c,v] at a ⊢; linear_combination -a
    have positive i : 0<A+c*p i := pos_of_mul_pos_right ((par i) ▸ hP i) (hp i).le
    have order i j (l : p i<p j) : P i<P j := by
      have monot a t (n : ∀ i,0<a i) (pt : 0<t) (bound : t*S a<1) (i j : I) :
          R a t i<R a t j ↔ a i<a j := by
        have q : 0<1-t*S a+t*(a i+a j) := add_pos (sub_pos.mpr bound) (mul_pos pt (add_pos (n i)
          (n j)))
        have eq : R a t j-R a t i=(a j-a i)*(1-t*S a+t*(a i+a j)) := by dsimp only [R,v]; ring
        rw [←sub_pos,eq,mul_pos_iff_of_pos_right q,sub_pos]
      apply (monot P Y hP (pX.trans XY) YS i j).mp; rw [←right]
      exact (monot p y hp (px.trans xy) ys i j).mpr l
    have pair i j (l : p i<p j) : 0<A+c*(p i+p j) := by
      apply pos_of_mul_pos_left (b := p j-p i) _ (sub_pos.mpr l).le
      rw [show (A+c*(p i+p j))*(p j-p i)=P j-P i by rw [par j,par i]; ring]
      exact sub_pos.mpr (order i j l)
    let d := A^2-c*S P-B
    let poly := fun t : ℝ => c^2*t^3+2*A*c*t^2+d*t+(B*S p-A*S P)
    have root i : poly (p i)=0 := by
      apply mul_left_cancel₀ (hp i).ne'; have q := flow i; dsimp only [v] at q; rw [par i] at q
      dsimp only [poly,d]; linear_combination q
    have sec i j (ne : p i≠p j) : c^2*((p i)^2+p i*p j+(p j)^2)+2*A*c*(p i+p j)+d=0 := by
      have u := root i; have w := root j; dsimp only [poly] at u w
      exact (mul_eq_zero.mp (show (p i-p j)*(c^2*((p i)^2+p i*p j+(p j)^2)+2*A*c*(p i+p j)+d)=0 by
        linear_combination u-w)).resolve_left (sub_ne_zero.mpr ne)
    obtain ⟨i,j,k,ij,jk⟩ := sep
    have pos : 0<2*A+c*(p i+p j+p k) := by
      by_cases sign : 0≤c
      · nlinarith only [positive i,positive j,mul_nonneg sign (hp k).le]
      · nlinarith only [pair i k (ij.trans jk),pair j k jk,mul_nonpos_of_nonpos_of_nonneg
          (le_of_not_ge sign) (hp k).le]
    have zero := (mul_eq_zero.mp (show (p i-p k)*(c*(2*A+c*(p i+p j+p k)))=0 by
      linear_combination sec i j ij.ne-sec j k jk.ne)).resolve_left (sub_ne_zero.mpr
        (ij.trans jk).ne)
    have cz := (mul_eq_zero.mp zero).resolve_right pos.ne'
    have same : P=p := funext fun l => by simpa [A,cz] using par l
    subst P; have anyv : ∃ l,v p l≠0 := by
      by_contra! no; have u := (mul_eq_zero.mp (no i)).resolve_left (hp i).ne'
      have w := (mul_eq_zero.mp (no j)).resolve_left (hp j).ne'; linarith only [u,w,ij]
    obtain ⟨l,nl⟩ := anyv
    have recover a b (e : R p a=R p b) : a=b := mul_right_cancel₀ nl (add_left_cancel
      (congrFun e l))
    exact ⟨rfl,recover _ _ left,recover _ _ right⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability
