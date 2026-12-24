/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Thresholding the inverse Walsh transform gives the nearest realizable density moments.**
Given arbitrary proposed coefficients, take the positive part of the inverse transform
minus a scalar. Exactly one scalar makes this a density of mean one. Its coefficients
uniquely minimize squared moment error, with excess at least the mean squared distance
of the competing density from the fitted table.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.24, p. 38, asks for a lower bound on squared density norm
under a support constraint. The different problem of projecting arbitrary proposed Walsh moments
onto the set of moments of probability densities is solved here by a unique threshold and a
clipped inverse transform; this projection is not claimed by the exercise. -/
theorem nearest_walsh_probability_moments {n : ℕ} (c : Finset (Fin n) → ℝ) :
    let u := fun x => ∑ S,c S*cubeChi n S x
    let g := fun t x => max (u x-t) 0
    let ok := fun h : BoolCube n → ℝ => (∀ x,0≤h x) ∧ (𝔼 x,h x)=1
    let loss := fun h => ∑ S,(boolFourierCoeff n h S-c S)^2
    ∃ t,ok (g t) ∧ (∀ s,ok (g s) → s=t) ∧ ∀ h,ok h →
      loss (g t)+(𝔼 x,(h x-g t x)^2) ≤ loss h ∧ (loss h=loss (g t) ↔ h=g t) := by
  classical
  intro u g ok loss
  let F := fun t => 𝔼 x,g t x
  obtain ⟨a,_,ha⟩ := exists_min_image univ u univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ u univ_nonempty
  have cont : Continuous F := by simp only [F,expect_eq_sum_div_two_pow,g]; fun_prop
  have lo : 1≤F (u a-1) := by
    apply le_expect univ_nonempty
    intro x _
    exact le_trans (by linarith only [ha x (mem_univ _)] : (1:ℝ)≤u x-(u a-1)) (le_max_left ..)
  have hi : F (u b)=0 := by
    have all x : g (u b) x=0 := max_eq_right (sub_nonpos.mpr (hb x (mem_univ _)))
    simp [F,all]
  obtain ⟨t,_,val⟩ := intermediate_value_Icc' (by linarith only [ha b (mem_univ _)] : u a-1≤u b)
    cont.continuousOn
    (show (1:ℝ)∈Set.Icc (F (u b)) (F (u a-1)) from ⟨by rw [hi]; norm_num,lo⟩)
  have strict s t (lt : s<t) (atT : F t=1) : F t<F s := by
    have ex : ∃ x,0<g t x := by
      by_contra! no
      have eq : F t≤0 := expect_le univ_nonempty (fun x _ => no x); linarith
    obtain ⟨x,hx⟩ := ex
    apply expect_lt_expect (fun z _ => max_le_max_right _ (by linarith : u z-t≤u z-s))
    refine ⟨x,mem_univ _,?_⟩; dsimp only [g] at hx ⊢; rw [lt_max_iff] at hx
    rw [max_eq_left (hx.resolve_right (lt_irrefl _)).le]
    exact lt_of_lt_of_le (by linarith) (le_max_left ..)
  refine ⟨t,⟨fun _ => le_max_right ..,val⟩,?_,?_⟩
  · rintro s ⟨_,vs⟩; change F s=1 at vs; rcases lt_trichotomy s t with l|e|l
    · linarith only [strict s t l val,vs,val]
    · exact e
    · linarith only [strict t s l vs,vs,val]
  · rintro h ⟨pos,unit⟩; have dist k : loss k=𝔼 x,(k x-u x)^2 := by
      rw [expect_sq_eq_sum_boolFourierCoeff_sq]
      simp only [loss,u,boolFourierCoeff_sub,boolFourierCoeff_sum_mul_cubeChi]
    have term x : 0≤(h x-g t x)*(g t x-u x+t) := by
      by_cases v : 0≤u x-t
      · dsimp only [g]; rw [max_eq_left v]; ring_nf; rfl
      · dsimp only [g]; rw [max_eq_right (le_of_lt (lt_of_not_ge v)),sub_zero,zero_sub]
        exact mul_nonneg (pos x) (by linarith)
    have cross : 0≤𝔼 x,(h x-g t x)*(g t x-u x) := by
      have v := expect_nonneg (s := univ) (fun x _ => term x); change (𝔼 x,g t x)=1 at val
      simp_rw [mul_add,expect_add_distrib,←expect_mul,expect_sub_distrib,
        unit,val,sub_self,zero_mul,add_zero] at v; exact v
    have split x : (h x-u x)^2=(g t x-u x)^2+(h x-g t x)^2+2*((h x-g t x)*(g t x-u x)) := by ring
    have gap : loss h=loss (g t)+(𝔼 x,(h x-g t x)^2)+2*(𝔼 x,(h x-g t x)*(g t x-u x)) := by
      rw [dist,dist]; simp_rw [split,expect_add_distrib,←mul_expect]
    refine ⟨by linarith only [gap,cross],⟨?_,fun eq => eq ▸ rfl⟩⟩
    intro eq; have pos := expect_nonneg (s := univ) (fun x _ => sq_nonneg (h x-g t x))
    have z : (𝔼 x,(h x-g t x)^2)=0 := by linarith only [eq,gap,cross,pos]
    funext x
    have e := (expect_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp z x (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)

end BooleanCube
