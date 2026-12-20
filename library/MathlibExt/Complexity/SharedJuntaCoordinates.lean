/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **Two juntas have the same inner product after averaging outside their overlap.**
Suppose $f$ and $g$ are real responses on a finite alphabet with independent coordinates of
a full-support probability law $\pi$. The value of $f$ depends only on positions in $I$, and
$g$ depends only on positions in $J$. Replace each response by its mean over fresh inputs
outside $I\cap J$, leaving those common positions fixed. The product of the two new
responses has exactly the same expectation as the original product, including when $I\cap J$
is empty.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Lemma 8.34, p. 217. -/
theorem shared_junta_coordinates {A : Type*} [Fintype A] {n : ℕ} (π : A → Set.Ioc (0 : ℝ) 1)
    (mass : ∑ a, (π a : ℝ) = 1) (I J : Finset (Fin n)) (f g : (Fin n → A) → ℝ)
    (hf : ∀ x y, (∀ i ∈ I, x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i ∈ J, x i = y i) → g x = g y) :
    let w := fun x : Fin n → A => ∏ i,(π (x i):ℝ)
    let mix := fun (x y : Fin n → A) i => if i ∈ I ∩ J then x i else y i
    let proj := fun (h : (Fin n → A) → ℝ) x => ∑ y,w y*h (mix x y)
    (∑ x,w x*(f x*g x))=∑ x,w x*(proj f x*proj g x) := by
  classical
  intro w mix proj
  let W := Fin n → A
  let switch (a : W × W × W) : W × W × W :=
    (fun i => if i∈I∩J then a.1 i else if i∈I then a.2.1 i else a.2.2 i,
     fun i => if i∈I ∧ i∉J then a.1 i else a.2.1 i,
     fun i => if i∉I then a.1 i else a.2.2 i)
  have inv (a) : switch (switch a)=a := by
    rcases a with ⟨x,y,z⟩; apply Prod.ext
    · funext i; by_cases a : i∈I <;> by_cases b : i∈J <;> simp [switch,a,b]
    · apply Prod.ext <;> funext i <;> by_cases a : i∈I <;> by_cases b : i∈J <;> simp [switch,a,b]
  let e : W × W × W ≃ W × W × W := ⟨switch,switch,inv,inv⟩
  let wt (v : W × W × W) := w v.1*w v.2.1*w v.2.2
  have weight v : wt (e v)=wt v := by
    dsimp only [wt,w]; simp only [← prod_mul_distrib]; apply prod_congr rfl; intro i _
    by_cases a : i∈I <;> by_cases b : i∈J <;> simp [e,switch,a,b,mul_comm,mul_assoc]
  have F v : f (e v).1=f (mix v.1 v.2.1) := by
    apply hf; intro i hi; by_cases h : i∈J <;> simp [e,switch,mix,hi,h]
  have G v : g (e v).1=g (mix v.1 v.2.2) := by
    apply hg; intro i hj; by_cases h : i∈I <;> simp [e,switch,mix,h,hj]
  have norm : ∑ x,w x=1 := by
    dsimp only [w]; rw [← Fintype.prod_sum (fun _ : Fin n => fun a => (π a : ℝ))]; simp [mass]
  let H (v : W × W × W) := wt v*(f v.1*g v.1)
  have eq := e.sum_comp H
  have view v : H (e v)=wt v*(f (mix v.1 v.2.1)*g (mix v.1 v.2.2)) := by
    dsimp only [H]; rw [weight,F,G]
  simp_rw [view] at eq; rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  have pull (x y z : W) : wt (x,y,z)*(f (mix x y)*g (mix x z)) =
      w x*((w y*f (mix x y))*(w z*g (mix x z))) := by dsimp only [wt]; ring
  have push (x y z : W) : H (x,y,z)=w x*(f x*g x)*(w y*w z) := by dsimp only [H,wt]; ring
  simp only [Fintype.sum_prod_type,pull,push, ← mul_sum, ← sum_mul,proj] at eq ⊢
  rw [norm] at eq; simpa only [one_mul,mul_one] using eq.symm

end MathlibExt.Complexity
