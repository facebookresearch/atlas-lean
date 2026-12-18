/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private def avg {I : Type*} [Fintype I] (w f : I → ℝ) := ∑ i, w i*f i
private lemma avg_add {I : Type*} [Fintype I] (w f g : I → ℝ) :
    avg w (fun x => f x+g x) = avg w f+avg w g := by simp [avg,mul_add,sum_add_distrib]
private lemma avg_sub {I : Type*} [Fintype I] (w f g : I → ℝ) :
    avg w (fun x => f x-g x) = avg w f-avg w g := by simp [avg,mul_sub,sum_sub_distrib]
private lemma avg_const {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∑ i, w i = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by simp [avg, ← sum_mul,hw]
private lemma avg_left {I : Type*} [Fintype I] (w f : I → ℝ) (c : ℝ) :
    avg w (fun x => c*f x) = c*avg w f := by simp [avg,mul_left_comm, mul_sum]
private lemma avg_right {I : Type*} [Fintype I] (w f : I → ℝ) (c : ℝ) :
    avg w (fun x => f x*c) = avg w f*c := by simp [avg,mul_assoc,sum_mul]
private lemma avg_comm {I J : Type*} [Fintype I] [Fintype J] (u : I → ℝ) (v : J → ℝ)
    (F : I → J → ℝ) : avg u (fun i => avg v (F i)) = avg v (fun j => avg u (fun i => F i j)) := by
  simp only [avg,mul_sum]; rw [sum_comm]; simp only [mul_left_comm]

/-- **Covariance after two independent restrictions of a query.**
Let a query symbol and the remaining input have independent laws on finite alphabets. For
real outputs $f(a,x),g(a,x)$, fix the query in the two functions to independent draws $a,b$.
Average the covariance on the common remaining input. The original covariance equals this
average plus half the expected product $(f(a,x)-f(b,x))(g(a,x)-g(b,x))$. Thus the part
lost by using independent root symbols is an exact mixed difference, not the covariance
of the two same-symbol conditional means. In the weighted sum formula for covariance, the
root weights need only sum to one, and the remaining-input weights may be arbitrary.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Lemma 8.69 and (8.11), p. 233, give the covariance identity with the root
Laplacian correction under a product probability law. The mixed-difference formulation and the
weighted-sum extension not requiring probability weights on the remaining input are proved
here. -/
theorem cross_restriction_covariance {A X : Type*} [Fintype A] [Fintype X]
    (u : A → ℝ) (v : X → ℝ) (hu : ∑ i, u i = 1) (f g : A → X → ℝ) :
    let U := fun h : A → ℝ => ∑ a, u a*h a
    let V := fun h : X → ℝ => ∑ x, v x*h x
    let cov := fun (h k : X → ℝ) => V (fun x => h x*k x)-V h*V k
    U (fun a => V (fun x => f a x*g a x))-U (fun a => V (f a))*U (fun a => V (g a)) =
      U (fun a => U (fun b => cov (f a) (g b))) +
      U (fun a => U (fun b => V (fun x => (f a x-f b x)*(g a x-g b x))))/2 := by
  intro U V cov
  let cross a b := avg v (fun x => f a x*g b x)
  have exp a b : V (fun x => (f a x-f b x)*(g a x-g b x)) =
      cross a a-cross a b-cross b a+cross b b := by
    change avg v _ = _
    simp_rw [sub_mul,mul_sub,avg_sub]; dsimp [cross]; ring
  have swap := avg_comm u u cross
  change avg u (fun a => cross a a) - avg u (fun a => V (f a))*avg u (fun b => V (g b)) = _
  simp_rw [exp]; change _ = avg u (fun a => avg u (fun b => cross a b-V (f a)*V (g b))) +
    avg u (fun a => avg u (fun b => cross a a-cross a b-cross b a+cross b b))/2
  simp only [avg_sub,avg_add,avg_const u hu,avg_left,avg_right]; linarith only [swap]

end MathlibExt.Complexity
