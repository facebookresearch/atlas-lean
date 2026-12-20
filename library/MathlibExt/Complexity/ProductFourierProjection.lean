/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **Observing selected coordinates projects a product Fourier expansion.**
Take $n$ independent draws from a full-support probability law on a finite alphabet.
Choose a real orthonormal Fourier basis on the alphabet whose distinguished element is
constant one, and the corresponding product basis on words. Given a real response $f$
and a coordinate set $J$, keep the observed symbols on $J$ and redraw the others. Its
conditional mean is the sum of the Fourier terms whose nonconstant positions all lie in
$J$. This identity holds pointwise, including for the empty set of observations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.19, pp. 212–213. -/
theorem product_fourier_projection {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → Set.Ioc (0 : ℝ) 1) (b : B → A → ℝ) (o : B) (ho : ∀ a, b o a = 1)
    (orth : ∀ i j, (∑ a, (p a : ℝ) * b i a * b j a) = if i = j then 1 else 0)
    (n : ℕ) (basis : Module.Basis (Fin n → B) ℝ ((Fin n → A) → ℝ))
    (prodBasis : ∀ v x, basis v x = ∏ i, b (v i) (x i)) (f : (Fin n → A) → ℝ)
    (J : Finset (Fin n)) (x : Fin n → A) :
    let c := fun v : Fin n → B => ∑ y : Fin n → A, f y * ∏ i,(p (y i):ℝ)*b (v i) (y i)
    (∑ y : Fin n → A,(∏ i,(p (y i):ℝ))*f (fun i => if i∈J then x i else y i)) =
      ∑ v with (∀ i,v i≠o → i∈J),c v*∏ i,b (v i) (x i) := by
  classical
  intro c; let χ (v : Fin n → B) (y : Fin n → A) := ∏ i,b (v i) (y i)
  let w (y : Fin n → A) := ∏ i,(p (y i):ℝ)
  have mass : (∑ a,(p a:ℝ))=1 := by simpa [ho] using orth o o
  have mean j : (∑ a,(p a:ℝ)*b j a) = if j=o then 1 else 0 := by simpa [ho] using orth j o
  have expand y : (∑ v,basis.repr f v * χ v y)=f y := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,prodBasis,χ] using
      congrFun (basis.sum_repr f) y
  have pp u v : (∑ y : Fin n → A,χ u y*(∏ i,(p (y i):ℝ)*b (v i) (y i))) = if u=v then 1 else 0 := by
    have E i : (∑ a,b (u i) a*((p a:ℝ)*b (v i) a))=if u i=v i then 1 else 0 := by
      convert orth (u i) (v i) using 1; apply sum_congr rfl; intros; ring
    dsimp only [χ]; simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => b (u i) a*((p a:ℝ)*b (v i) a))]; simp_rw [E]
    by_cases e : u=v
    · simp [e]
    · obtain ⟨i,ne⟩ := Function.ne_iff.mp e
      rw [prod_eq_zero (mem_univ i) (ite_eq_right ne),ite_eq_right e]
  have cf v : c v=basis.repr f v := by
    dsimp only [c]; conv_lhs => enter [2,y,1]; rw [← expand y]
    simp only [sum_mul,mul_assoc]; rw [sum_comm]; simp_rw [← mul_sum,pp]; simp [mul_ite]
  let mix (y : Fin n → A) i := if i∈J then x i else y i
  have diag v : (∑ y,w y*χ v (mix y))=if (∀ i,v i≠o → i∈J) then χ v x else 0 := by
    dsimp only [w,χ,mix]; simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => (p a:ℝ)*b (v i) (if i∈J then x i else a))]
    by_cases good : ∀ i,v i≠o → i∈J
    · rw [ite_eq_left good]; apply prod_congr rfl; intro i _; by_cases h : i∈J
      · simp [h, ← sum_mul,mass]
      · have z : v i=o := by_contra fun ne => h (good i ne)
        simp [h,z,ho,mass]
    · rw [ite_eq_right good]; push Not at good; obtain ⟨i,ne,out⟩ := good
      apply prod_eq_zero (mem_univ i); simpa [out,ne] using mean (v i)
  change (∑ y,w y*f (mix y))=_; conv_lhs => enter [2,y,2]; rw [← expand (mix y)]
  simp only [mul_sum]; rw [sum_comm,sum_filter]; apply sum_congr rfl; intro v _
  have E y : w y*(basis.repr f v*χ v (mix y))=basis.repr f v*(w y*χ v (mix y)) := by ring
  simp_rw [E, ← mul_sum,diag,cf]; split_ifs <;> simp [χ]

end MathlibExt.Complexity
