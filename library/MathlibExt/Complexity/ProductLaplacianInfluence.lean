/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators

open Classical in
/-- **Fourier support measures each coordinate's contribution on a product alphabet.**
For independent symbols with a common full-support law on a finite alphabet, take a real
response in a product Fourier basis with a distinguished constant factor. Subtract its
average after redrawing position $i$ to get its coordinate Laplacian. This retains just
the basis terms nonconstant at $i$. The influence, the mean product of the Laplacian and
the response, sums their squared coefficients. In total influence each square therefore
occurs once for each nonconstant position in its index.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.23, p. 213. -/
theorem product_laplacian_influence {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (n : ℕ) (p : A → Set.Ioc (0 : ℝ) 1) (mass : (∑ a, (p a : ℝ)) = 1) (o : B) (φ : B → A → ℝ)
    (unit : ∀ a, φ o a = 1) (center : ∀ j, j ≠ o → (∑ a, (p a : ℝ) * φ j a) = 0)
    (F : Module.Basis (Fin n → B) ℝ ((Fin n → A) → ℝ))
    (tensor : ∀ v x, F v x = ∏ i, φ (v i) (x i))
    (fourier : ∀ g v, F.repr g v = ∑ x : Fin n → A, (∏ i, (p (x i) : ℝ)) * g x * F v x)
    (f : (Fin n → A) → ℝ) :
    let c := fun v => F.repr f v
    let L := fun i x => f x - ∑ a, (p a : ℝ) * f (Function.update x i a)
    let I := fun i => ∑ x : Fin n → A, (∏ j, (p (x j) : ℝ)) * f x * L i x
    (∀ i x, L i x = ∑ v with v i ≠ o, c v * F v x) ∧
      (∀ i, I i = ∑ v with v i ≠ o, c v ^ 2) ∧
      (∑ i, I i) = ∑ v, ((univ.filter fun j => v j ≠ o).card : ℝ) * c v ^ 2 := by
  classical
  intro c L I
  have expand x : (∑ v,c v*F v x)=f x := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c] using congrFun (F.sum_repr f) x
  have redraw (i : Fin n) (v : Fin n → B) (x : Fin n → A) :
      (∑ a,(p a:ℝ)*F v (Function.update x i a))=if v i=o then F v x else 0 := by
    let R := ∏ j ∈ univ.erase i,φ (v j) (x j)
    have prod a : F v (Function.update x i a)=φ (v i) a*R := by
      rw [tensor, ← mul_prod_erase _ _ (mem_univ i),Function.update_self]; congr 1
      apply prod_congr rfl; intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
    simp_rw [prod, ← mul_assoc, ← sum_mul]; by_cases z : v i=o
    · rw [ite_eq_left z,tensor, ← mul_prod_erase _ _ (mem_univ i)]; simp [z,unit,mass,R]
    · simp [z,center _ z]
  have lap i x : L i x=∑ v with v i≠o,c v*F v x := by
    dsimp only [L]; conv_lhs => enter [2,2,a,2]; rw [← expand]
    simp only [mul_sum]; rw [sum_comm]; have fac v a :
        (p a:ℝ)*(c v*F v (Function.update x i a))=
          c v*((p a:ℝ)*F v (Function.update x i a)) := by ring
    simp_rw [fac, ← mul_sum,redraw]; rw [← expand x, ← sum_sub_distrib,sum_filter]
    apply sum_congr rfl; intro v _; by_cases z : v i=o <;> simp [z]
  have energy i : I i=∑ v with v i≠o,c v^2 := by
    dsimp only [I]; simp_rw [lap,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro v _
    have fac x : (∏ j,(p (x j):ℝ))*f x*(c v*F v x)=c v*((∏ j,(p (x j):ℝ))*f x*F v x) := by ring
    simp_rw [fac, ← mul_sum, ← fourier]; ring
  refine ⟨lap,energy,?_⟩; simp_rw [energy,sum_filter]; rw [sum_comm]; apply sum_congr rfl
  intro v _; rw [← sum_filter,sum_const,nsmul_eq_mul]

end MathlibExt.Complexity
