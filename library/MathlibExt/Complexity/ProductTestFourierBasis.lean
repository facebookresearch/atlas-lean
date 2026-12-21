/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

/-- **An alphabet Fourier basis gives a Fourier basis on words.**
On a finite alphabet with a positive probability law, choose a real orthonormal basis
of symbol functions with a distinguished constant-one vector. On length-$n$ words with
independent symbols, taking one factor of that basis per position gives a basis of all
real word functions. The all-constant index represents one, and distinct multi-indices
are orthogonal with unit squared norm under the product law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.13, p. 210. -/
theorem product_test_fourier_basis {A B : Type*} [Fintype A] [Finite B] [DecidableEq B]
    (p : A → Set.Ioc (0 : ℝ) 1) (b : Module.Basis B ℝ (A → ℝ)) (o : B) (unit : ∀ a, b o a = 1)
    (orth : ∀ j k, (∑ a, (p a : ℝ) * b j a * b k a) = if j = k then 1 else 0) (n : ℕ) :
    ∃ F : Module.Basis (Fin n → B) ℝ ((Fin n → A) → ℝ),
      (∀ v x, F v x = ∏ i, b (v i) (x i)) ∧ (∀ x, F (fun _ => o) x = 1) ∧
      ∀ u v, (∑ x : Fin n → A, (∏ i, (p (x i) : ℝ)) * F u x * F v x) =
        if u = v then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite B
  let φ (v : Fin n → B) (x : Fin n → A) := ∏ i,b (v i) (x i)
  let w (x : Fin n → A) := ∏ i,(p (x i):ℝ)
  have pair u v : (∑ x,w x*φ u x*φ v x)=if u=v then 1 else 0 := by
    dsimp only [w,φ]; simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => (p a:ℝ)*b (u i) a*b (v i) a)]; simp_rw [orth]
    by_cases h : u=v
    · simp [h]
    · obtain ⟨i,t⟩ := Function.ne_iff.mp h
      rw [prod_eq_zero (mem_univ i) (ite_eq_right t),ite_eq_right h]
  have li : LinearIndependent ℝ φ := by
    apply Fintype.linearIndependent_iff.mpr; intro c h v
    have atx x : (∑ u,c u*φ u x)=0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun h x
    have sum : (∑ x, w x*(∑ u,c u*φ u x)*φ v x)=0 := by simp_rw [atx]; simp
    simp only [mul_sum,sum_mul] at sum; rw [sum_comm] at sum
    have fac u x : w x*(c u*φ u x)*φ v x=c u*(w x*φ u x*φ v x) := by ring
    simp_rw [fac, ← mul_sum,pair] at sum; simpa [mul_ite] using sum
  have size : Fintype.card B=Fintype.card A := (Module.finrank_eq_card_basis b).symm.trans
    (Module.finrank_fintype_fun_eq_card ℝ)
  have dim : Fintype.card (Fin n → B) = Module.finrank ℝ ((Fin n → A) → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fun,size]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' φ li dim,?_,?_,?_⟩
  · intro v x; simp only [coe_basisOfLinearIndependentOfCardEqFinrank',φ]
  · intro x; simp [φ,unit]
  · simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using pair

end MathlibExt.Complexity
