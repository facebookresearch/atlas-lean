/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

open Classical in
/-- **Biased influences are $\sigma^2$ times pivotal probabilities and, for monotone functions,
$\sigma$ times the degree-one biased Fourier coefficient.**
On $n$ independent signs, let $p\in(0,1)$ be the probability of the negative sign and
write $\sigma=2\sqrt{p(1-p)}$. For any sign-valued response the influence of each bit,
the mean square of its biased derivative, is $\sigma^2$ times the probability that
flipping that bit changes the response.
Summing gives $\sigma^2$ times mean sensitivity, the count of pivotal positions. When
the response is monotone in the signs, each influence is $\sigma$ times its singleton
coefficient against the centered, unit-variance sign.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.45, p. 223. -/
theorem biased_vote_influences {n : ℕ} (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube n → ℝ)
    (sg : ∀ x, f x = 1 ∨ f x = -1) :
    let w := fun b : Bool => if b then 1-(p:ℝ) else (p:ℝ)
    let E := fun h : BoolCube n → ℝ => ∑ x, (∏ j, w (x j))*h x
    let σ := sqrt (4*(p:ℝ)*(1-p))
    let D := fun i (x : BoolCube n) =>
      (f (Function.update x i true)-f (Function.update x i false))/2
    let I := fun i => E (fun x => (σ*D i x)^2)
    (∀ i, I i = σ^2*E (fun x => if f (flipCoord x i) ≠ f x then 1 else 0)) ∧
      (∑ i, I i) = σ^2*E (fun x => ((univ.filter fun i => f (flipCoord x i) ≠ f x).card : ℝ)) ∧
      (Monotone f → ∀ i, I i = σ*E (fun x => f x*((cubeVal (x i)-(1-2*(p:ℝ)))/σ))) := by
  classical
  intro w E σ D I
  have pos : 0 < 4*(p:ℝ)*(1-p) :=
    mul_pos (mul_pos (by norm_num) p.property.1) (sub_pos.mpr p.property.2)
  have sp : 0<σ := sqrt_pos.mpr pos
  have ss : σ^2=4*(p:ℝ)*(1-p) := sq_sqrt pos.le
  have setbit (x : BoolCube n) (i : Fin n) :
      (f x = if x i then f (Function.update x i true) else f (Function.update x i false)) ∧
      (f (flipCoord x i) = if x i then f (Function.update x i false)
        else f (Function.update x i true)) := by
    have self := Function.update_eq_self i x
    by_cases h : x i=true
    · rw [h] at self; simp [h,self,flipCoord]
    · have z := Bool.eq_false_iff.mpr h; rw [z] at self; simp [z,self,flipCoord]
  have one i x : D i x^2=if f (flipCoord x i)≠f x then 1 else 0 := by
    rw [(setbit x i).2,(setbit x i).1]; dsimp only [D]
    rcases sg (Function.update x i true) with u|u <;>
      rcases sg (Function.update x i false) with v|v <;>
      by_cases z : x i=true <;> norm_num [u,v,z]
  have first i : I i=σ^2*E (fun x => if f (flipCoord x i)≠f x then 1 else 0) := by
    dsimp only [I,E]; rw [mul_sum]; apply sum_congr rfl; intro x _; rw [mul_pow,one]; ring
  refine ⟨first,?_,?_⟩
  · simp_rw [first]; rw [← mul_sum]; congr 1; dsimp only [E]; rw [sum_comm]; apply sum_congr rfl
    intro x _; rw [← mul_sum,card_filter]; push_cast; rfl
  · intro mono i
    let h (x : BoolCube n) := (∏ j,w (x j))*((σ*D i x)^2-f x*(cubeVal (x i)-(1-2*(p:ℝ))))
    have swap x : h x+h (flipCoord x i)=0 := by
      let R := ∏ j ∈ univ.erase i,w (x j)
      have weight : (∏ j,w (flipCoord x i j))=w (!(x i))*R := by
        rw [← mul_prod_erase _ _ (mem_univ i),flipCoord_apply_self]; congr 1
        apply prod_congr rfl; intro j hj; rw [flipCoord_apply_of_ne _ (ne_of_mem_erase hj)]
      have order : f (Function.update x i false)≤f (Function.update x i true) := by
        apply mono; intro j; by_cases e : j=i <;> simp [e]
      have F : D i (flipCoord x i)=D i x := by simp [D,flipCoord,Function.update_idem]
      have fiber (a b : ℝ) (a1 : a=1 ∨ a= -1) (b1 : b=1 ∨ b= -1) (ord : b≤a) :
          (1-(p:ℝ))*(4*(p:ℝ)*(1-p)*((a-b)/2)^2-a*(1-(1-2*(p:ℝ)))) +
          (p:ℝ)*(4*(p:ℝ)*(1-p)*((a-b)/2)^2-b*(-1-(1-2*(p:ℝ)))) = 0 := by
        rcases a1 with e|e <;> rcases b1 with v|v <;> subst a <;> subst b <;>
          first | exfalso; linarith only [ord] | ring
      have H := fiber _ _ (sg (Function.update x i true)) (sg (Function.update x i false)) order
      dsimp only [h]; rw [weight, ← mul_prod_erase _ _ (mem_univ i),F,flipCoord_apply_self]
      change w (x i)*R*_ + w (!(x i))*R*_ = 0
      rw [(setbit x i).2,(setbit x i).1]; dsimp only [D]; simp only [mul_pow,ss]
      by_cases e : x i=true
      · simp [e,w,cubeVal]; linear_combination R*H
      · have z := Bool.eq_false_iff.mpr e; simp [z,w,cubeVal]; linear_combination R*H
    have Z := sum_congr (s₁ := univ) rfl (fun x _ => swap x)
    rw [sum_add_distrib,sum_comp_flipCoord] at Z; simp only [sum_const_zero] at Z
    have Z' : ∑ x,h x=0 := by linarith
    let X x := (∏ j,w (x j))*(σ*D i x)^2
    let Y (x : BoolCube n) := (∏ j,w (x j))*(f x*(cubeVal (x i)-(1-2*(p:ℝ))))
    have eq x : h x=X x-Y x := by dsimp only [h,X,Y]; ring
    simp_rw [eq,sum_sub_distrib] at Z'; dsimp only [I,E]; rw [mul_sum]
    change (∑ x,X x)=_; rw [sub_eq_zero.mp Z']; apply sum_congr rfl
    intro x _; dsimp only [Y]; field_simp

end BooleanCube
