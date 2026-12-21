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

/-- **A multilinear extension reaches a vertex bound exactly on a maximizing face.**
Let a real table on the sign cube be bounded above by $M$. At sign means $u_i\in[-1,1]$,
its multilinear Walsh extension is the expected table value for independent signs of these
means. The shortfall from $M$ is at least the mass of any vertex times its own shortfall.
Equality with $M$ means that every vertex respecting all deterministic coordinates has value
$M$; in particular at an interior point only a constant table can attain the bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.4, p. 35, which asks for a product-expectation formula for
the real Walsh extension at a point in the closed sign box. The exact deficit from a vertex
upper bound and the characterization of equality on the containing face are proved here,
including fixed endpoint coordinates. -/
theorem multilinear_face_maximum {n : ℕ} (f : BoolCube n → ℝ) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) (M : ℝ) (top : ∀ x, f x ≤ M) :
    let w := fun i (b : Bool) => (1+cubeVal b*u i)/2
    let p := fun x : BoolCube n => ∏ i, w i (x i)
    let F := ∑ S, boolFourierCoeff n f S * ∏ i ∈ S, u i
    let face := fun x : BoolCube n => ∀ i, (u i = 1 → x i = true) ∧ (u i = -1 → x i = false)
    F = ∑ x, p x * f x ∧ (∀ x, p x*(M-f x) ≤ M-F) ∧
      (F=M ↔ ∀ x, face x → f x=M) := by
  classical
  intro w p F face
  have nn i b : 0 ≤ w i b := by cases b <;> simp [w] <;> linarith [(hu i).1,(hu i).2]
  have ps x : 0 ≤ p x := prod_nonneg fun i _ => nn i _
  have one i : (∑ b : Bool,w i b) = 1 := by simp [w]; ring
  have first i : (∑ b : Bool,w i b*cubeVal b)=u i := by simp [w]; ring
  have total : (∑ x,p x)=1 := by dsimp [p]; rw [← Fintype.prod_sum w]; simp_rw [one]; simp
  have support x : 0 < p x ↔ face x := by
    change 0 < (∏ i,w i (x i)) ↔ _
    have single i : 0 < w i (x i) ↔ (u i=1 → x i=true) ∧ (u i= -1 → x i=false) := by
      cases e : x i <;> simp [w] <;> grind [hu i]
    constructor
    · intro pos i; apply (single i).mp; apply lt_of_le_of_ne (nn _ _)
      exact fun h => pos.ne' (prod_eq_zero (mem_univ i) h.symm)
    · intro ok; exact prod_pos fun i _ => (single i).mpr (ok i)
  have moment S : (∑ x,p x*cubeChi n S x)=∏ i ∈ S,u i := by
    let v := fun i b => w i b * (if i ∈ S then cubeVal b else 1)
    have t x : p x*cubeChi n S x = ∏ i,v i (x i) := by
      dsimp only [v,p]; rw [prod_mul_distrib]; simp [cubeChi]
    simp_rw [t]; rw [← Fintype.prod_sum v]
    have z i : (∑ b,v i b)=if i ∈ S then u i else 1 := by
      by_cases h : i∈S
      · simpa only [v,ite_eq_left h] using first i
      · simpa only [v,ite_eq_right h,mul_one] using one i
    simp_rw [z]; simp
  have form : F = ∑ x,p x*f x := by
    have t x : p x*f x = ∑ S, boolFourierCoeff n f S * (p x*cubeChi n S x) := by
      conv_lhs => rw [←sum_boolFourierCoeff_mul_cubeChi f x]
      rw [mul_sum]; apply sum_congr rfl; intro S _; ring
    simp_rw [t]; rw [sum_comm]; simp_rw [←mul_sum,moment]; rfl
  have gap : M-F=∑ x,p x*(M-f x)  := by
    rw [form]; simp_rw [mul_sub,sum_sub_distrib,←sum_mul,total,one_mul]
  have good x := mul_nonneg (ps x) (sub_nonneg.mpr (top x))
  refine ⟨form,fun x => gap ▸ single_le_sum (s := univ) (fun y _ => good y) (mem_univ x),?_⟩
  rw [eq_comm,←sub_eq_zero,gap,sum_eq_zero_iff_of_nonneg fun x _ => good x]
  constructor
  · intro h x ok; exact (sub_eq_zero.mp ((mul_eq_zero.mp (h x (mem_univ _))).resolve_left
      ((support x).mpr ok).ne')).symm
  · intro h x _; rcases (ps x).eq_or_lt with e|pos
    · rw [← e,zero_mul]
    · rw [h x ((support x).mp pos),sub_self,mul_zero]

end BooleanCube
