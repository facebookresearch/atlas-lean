/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Reusing both cross-matchings reduces the squared error of collision estimation.**
Take two iid draws from each of two independent finite sources. A matched estimate averages
$h(x_1,y_1)$ and $h(x_2,y_2)$, while a crossed estimate uses all four pairs. For any target,
its exact squared-risk advantage over matching is one sixteenth of the mean squared rectangle
difference of $h$. It is zero precisely when every positive-mass rectangle has zero difference.
For example, it applies with $X=Y$, the collision kernel $h(x,y)=[x=y]$ and target
$\mu=\sum_x p_x q_x$. Mixing the two matchings equally is optimal among all fixed mixtures of
them. The result also
applies to rectangular alphabets and signed real scores.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.1, pp. 558–560 (estimation under a loss function).
Proved here: the crossed-pair risk identity and its equality criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cross_sample_collision_risk {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (h : X → Y → ℝ) (μ : ℝ) :
    let E := fun (F : X → X → Y → Y → ℝ) => ∑ i, ∑ j, ∑ a, ∑ b, p i*p j*q a*q b*F i j a b
    let A := fun i j a b => (h i a+h j b)/2
    let B := fun i j a b => (h i b+h j a)/2
    let D := fun i j a b => h i a+h j b-h i b-h j a
    let R := fun t : ℝ => E fun i j a b => (t*A i j a b+(1-t)*B i j a b-μ)^2
    let V := E fun i j a b => (D i j a b)^2
    (∀ t : ℝ, R t = R (1/2)+(t-1/2)^2*V/4) ∧ R 1 - R (1/2) = V/16 ∧
      IsLeast (Set.range R) (R (1/2)) ∧
      (R 1=R (1/2) ↔ ∀ i j a b, 0 < p i → 0 < p j → 0 < q a → 0 < q b → D i j a b=0) := by
  classical
  intro E A B D R V
  have flip (f : X → X → Y → Y → ℝ) : E f = E (fun i j a b => f i j b a) := by
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [sum_comm (f:=fun a b => p i*p j*q a*q b*f i j a b)]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring
  have plus (f g : X → X → Y → Y → ℝ) : E (fun i j a b => f i j a b+g i j a b)=E f+E g := by
    dsimp only [E]; simp_rw [mul_add,sum_add_distrib]
  have scale (f : X → X → Y → Y → ℝ) (k : ℝ) : E (fun i j a b => k*f i j a b)=k*E f := by
    dsimp only [E]; simp_rw [mul_left_comm _ k,←mul_sum]
  let F := fun (t : ℝ) i j a b => (t*A i j a b+(1-t)*B i j a b-μ)^2
  have pt t : (fun i j a b => F t i j a b+F t i j b a) = fun i j a b =>
      2*F (1/2) i j a b + ((t-1/2)^2/2)*(D i j a b)^2 := by
    funext i j a b; dsimp [F,A,B,D]; ring
  have eq t : R t = R (1/2)+(t-1/2)^2*V/4 := by
    have e := congrArg E (pt t); rw [plus,plus,scale,scale,←flip (F t)] at e
    change R t + R t = 2*R (1/2)+_*V at e; linarith only [e]
  have non i j a b : 0 ≤ p i*p j*q a*q b*(D i j a b)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (hq a)) (hq b)) (sq_nonneg _)
  have pos : 0 ≤ V := sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun a _ =>
    sum_nonneg fun b _ => non i j a b
  have gain : R 1-R (1/2)=V/16 := by rw [eq 1]; ring
  refine ⟨eq,gain,⟨⟨1/2,rfl⟩,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨t,rfl⟩; rw [eq t]; exact le_add_of_nonneg_right (by positivity)
  · intro same i j a b pi pj qa qb; have z : V=0 := by linarith only [same,gain]
    dsimp only [V,E] at z
    have hl : ∀ i j a, 0 ≤ ∑ b,p i*p j*q a*q b*(D i j a b)^2 :=
      fun i j a => sum_nonneg fun b _ => non i j a b
    have u := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg (fun j _ => sum_nonneg (fun a _ => hl i j a)))).mp z i
      (mem_univ _)
    have v := (sum_eq_zero_iff_of_nonneg
      (fun j _ => sum_nonneg fun a _ => hl i j a)).mp u j (mem_univ _)
    have x := (sum_eq_zero_iff_of_nonneg (fun a _ => hl i j a)).mp v a (mem_univ _)
    have y := (sum_eq_zero_iff_of_nonneg (fun b _ => non i j a b)).mp x b (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp y).resolve_left
      (mul_pos (mul_pos (mul_pos pi pj) qa) qb).ne')
  · intro h; have z : V=0 := by
                  apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _
                  apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
                  rcases (hp i).eq_or_lt with e|pi; · simp [←e]
                  rcases (hp j).eq_or_lt with e|pj; · simp [←e]
                  rcases (hq a).eq_or_lt with e|qa; · simp [←e]
                  rcases (hq b).eq_or_lt with e|qb; · simp [←e]
                  simp [h i j a b pi pj qa qb]
    linarith only [gain,z]

end InformationTheory
