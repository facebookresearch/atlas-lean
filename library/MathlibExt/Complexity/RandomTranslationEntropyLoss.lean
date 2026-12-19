/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Mixing translations loses exactly the average divergence of the translates relative to
the output density.** For a strictly positive cube density $f$ and a shift density $p$
(nonnegative with mean $1$), write $h=p*f$ and $E(u)=\mathbb E[u\log u]$. Then $E(f)-E(h)$ is
the average, under $p$, of $D(f_y\,\|\,h)=\mathbb E_x[f(x\circ y)\log(f(x\circ y)/h(x))]$, the
relative entropy of the translate $f_y=f(\cdot\circ y)$ with respect to $h$. The loss is
nonnegative and is zero precisely when each positive-weight translate equals $h$. For strictly
positive $p$ the loss is zero exactly when $f=1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.26, p. 30, identifies independent addition with density
convolution; Definition 10.49, p. 320, gives the entropy functional. For a strictly positive
input density, the exact averaging loss, its relative-entropy representation and its translation
equality conditions are proved here using natural logarithms. -/
theorem random_translation_entropy_loss {n : ℕ} (f p : BoolCube n → ℝ) (hf : ∀ x, 0 < f x)
    (hp : ∀ x, 0 ≤ p x) (mf : (𝔼 x, f x) = 1) (mp : (𝔼 x, p x) = 1) :
    let h := boolConv p f
    let E := fun u : BoolCube n → ℝ => 𝔼 x,u x*log (u x)
    let D := fun y => 𝔼 x,f (cubeMul x y)*log (f (cubeMul x y)/h x)
    E f-E h=(𝔼 y,p y*D y) ∧ E h ≤ E f ∧
      (E h=E f ↔ ∀ y,0<p y → ∀ x,f (cubeMul x y)=h x) ∧
      ((∀ y,0<p y) → (E h=E f ↔ ∀ x,f x=1)) := by
  classical
  intro h E D
  obtain ⟨j,hj⟩ : ∃ j,0<p j := by
    by_contra! all; have z j := (all j).antisymm (hp j); simp_rw [z] at mp; simp at mp
  have pos x : 0<h x := by
    dsimp only [h,boolConv]; rw [expect_eq_sum_div_two_pow]; apply div_pos _ (by positivity)
    exact (mul_pos hj (hf _)).trans_le
      (single_le_sum (fun y _ => mul_nonneg (hp y) (hf _).le) (mem_univ j))
  have mh : (𝔼 x,h x)=1 := by
    dsimp only [h,boolConv]; rw [expect_comm]
    simp_rw [←mul_expect,expect_comp_cubeMul,mf,mul_one]; exact mp
  let G := fun (u v : ℝ) => u*log (u/v)-u+v
  have nn u v (a : 0<u) (b : 0<v) : 0 ≤ G u v := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos b a)) a.le
    rw [log_div b.ne' a.ne'] at h; dsimp only [G]; rw [log_div a.ne' b.ne']
    have eq : u*(v/u-1)=v-u := by field_simp
    rw [eq] at h; linarith only [h]
  have gz u v (a : 0<u) (b : 0<v) : G u v=0 ↔ u=v := by
    refine ⟨fun z => ?_,fun eq => by simp [eq,G,b.ne']⟩; by_contra ne
    have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos b a)
      (fun e => ne ((div_eq_one_iff_eq a.ne').mp e).symm)) a
    have eq : u*(v/u-1)=v-u := by field_simp
    rw [eq,log_div b.ne' a.ne'] at h; dsimp only [G] at z
    rw [log_div a.ne' b.ne'] at z; linarith only [z,h]
  have rep y : D y=𝔼 x,G (f (cubeMul x y)) (h x) := by
    dsimp only [G,D]; rw [expect_add_distrib,expect_sub_distrib,expect_comp_cubeMul,mh,mf]; ring
  have diverge y : 0 ≤ D y := by rw [rep]; exact expect_nonneg fun x _ => nn _ _ (hf _) (pos _)
  have zero y : D y=0 ↔ ∀ x, f (cubeMul x y)=h x := by
    rw [rep,expect_eq_sum_div_two_pow,div_eq_zero_iff]
    simp only [pow_ne_zero _ (by norm_num : (2:ℝ)≠0),or_false]
    rw [sum_eq_zero_iff_of_nonneg fun x _ => nn _ _ (hf _) (pos _)]; simp [gz _ _ (hf _) (pos _)]
  have loss : (𝔼 y,p y*D y)=E f-E h := by
    have e y x : f (cubeMul x y)*log (f (cubeMul x y)/h x)=
        (fun z => f z*log (f z)) (cubeMul x y)-f (cubeMul x y)*log (h x) := by
      rw [log_div (hf _).ne' (pos _).ne']; ring
    have first y : D y=E f-(𝔼 x,f (cubeMul x y)*log (h x)) := by
      dsimp only [D]; simp_rw [e,expect_sub_distrib]; congr 1
      exact expect_comp_cubeMul (fun z => f z*log (f z)) y
    simp_rw [first,mul_sub,expect_sub_distrib,←expect_mul,mp,one_mul]; congr 1
    simp_rw [mul_expect]; rw [expect_comm]; dsimp only [E,h,boolConv]; simp_rw [expect_mul]
    apply expect_congr rfl; intro x _; apply expect_congr rfl; intro y _; ring
  have criterion : E h=E f ↔ ∀ y,0<p y → ∀ x,f (cubeMul x y)=h x := by
    have z : E h=E f ↔ (𝔼 y,p y*D y)=0 := by rw [loss]; constructor <;> intro h <;> linarith
    rw [z,expect_eq_sum_div_two_pow,div_eq_zero_iff]
    simp only [pow_ne_zero _ (by norm_num : (2:ℝ)≠0),or_false]
    rw [sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hp _) (diverge _)]; constructor
    · intro all y hy; exact (zero y).mp ((mul_eq_zero.mp (all y (mem_univ _))).resolve_left hy.ne')
    · intro h y _; by_cases e : p y=0
      · simp [e]
      · rw [(zero y).mpr (h y (lt_of_le_of_ne (hp y) (Ne.symm e))),mul_zero]
  have non := expect_nonneg (s := univ) (fun y _ => mul_nonneg (hp y) (diverge y))
  refine ⟨loss.symm,by linarith only [loss,non],criterion,?_⟩
  intro all; constructor
  · intro z; let e : BoolCube n := fun _ => true
    have unit y : cubeMul e y=y := by funext i; dsimp [cubeMul,e]; cases y i <;> rfl
    have eq y : f y=h e := by simpa only [unit] using criterion.mp z y (all y) e
    simp_rw [eq,Fintype.expect_const] at mf; exact fun y => (eq y).trans mf
  · intro const; apply criterion.mpr; intro y _ x; simp [h,boolConv,const,mp]

end BooleanCube
