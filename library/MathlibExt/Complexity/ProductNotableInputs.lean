/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **Few coordinates have large stable influence on a product alphabet.**
Take independent draws from a full-support law on a finite alphabet. Expand a real
response of variance at most one in a product Fourier basis, with zero index denoting
the constant in each position. At noise retention $1-\delta$, a term with $k$ nonconstant
positions contributes $(1-\delta)^{k-1}$ times its squared coefficient to each of those
positions. If $0<\delta<1$ and $0<e\le1$, at most $1/(\delta e)$ positions receive a
sum of at least $e$. The variance is expressed as the mass of the nonconstant terms.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.31 and Definition 8.30, p. 215. -/
theorem product_notable_inputs {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (n : ℕ) (p : A → Set.Ioc (0 : ℝ) 1) (o : B)
    (basis : {φ : Module.Basis B ℝ (A → ℝ) // (∀ t, φ o t = 1) ∧
      ∀ j k, (∑ t, (p t : ℝ) * φ j t * φ k t) = if j = k then 1 else 0})
    (f : (Fin n → A) → ℝ)
    (δ : Set.Ioo (0 : ℝ) 1) (e : Set.Ioc (0 : ℝ) 1) :
    let c (v : Fin n → B) := ∑ x : Fin n → A, f x * ∏ i, (p (x i) : ℝ) * basis.val (v i) (x i)
    let S := fun v : Fin n → B => univ.filter fun i => v i ≠ o
    let I := fun i => ∑ v with i ∈ S v, (1-(δ:ℝ))^((S v).card-1) * c v^2
    (∑ v with (S v).Nonempty, c v^2) ≤ 1 →
      ((univ.filter fun i => (e:ℝ) ≤ I i).card : ℝ) ≤ 1/((δ:ℝ)*e) := by
  classical
  intro c S I var; let r := 1-(δ:ℝ)
  have rn : 0 ≤ r := sub_nonneg.mpr δ.property.2.le
  have ro : r ≤ 1 := by dsimp [r]; linarith [δ.property.1]
  have w (k : ℕ) : (k:ℝ)*r^(k-1)*(δ:ℝ) ≤ 1 := by
    have bound : (∑ _j ∈ range k,r^(k-1)) ≤ ∑ j ∈ range k,r^j := by
      apply sum_le_sum; intro j hj
      exact pow_le_pow_of_le_one rn ro (by have := mem_range.mp hj; omega)
    simp only [sum_const,card_range,nsmul_eq_mul] at bound
    have a := mul_le_mul_of_nonneg_right bound δ.property.1.le
    have geom := geom_sum_mul r k
    have diff : r-1= -(δ:ℝ) := by dsimp only [r]; ring
    rw [diff] at geom; nlinarith only [a,geom,pow_nonneg rn k]
  let t v := r^((S v).card-1)*c v^2
  have energy : (∑ i,I i)*(δ:ℝ) ≤ 1 := by
    change (∑ i, ∑ v with i∈S v,t v)*(δ:ℝ)≤1
    simp_rw [sum_filter]; rw [sum_comm,sum_mul]; apply LE.le.trans _ var
    rw [sum_filter]; apply sum_le_sum; intro v _
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    by_cases ne : (S v).Nonempty
    · rw [ite_eq_left ne]; dsimp only [t]
      nlinarith only [mul_le_mul_of_nonneg_right (w (S v).card) (sq_nonneg (c v))]
    · simp [not_nonempty_iff_eq_empty.mp ne]
  let J := univ.filter fun i => (e:ℝ)≤I i
  have non i : 0≤I i := sum_nonneg fun v _ => mul_nonneg (pow_nonneg rn _) (sq_nonneg _)
  have charge : (J.card:ℝ)*e ≤ ∑ i,I i := by
    calc _ = ∑ _i ∈ J,(e:ℝ) := by simp
         _ ≤ ∑ i ∈ J,I i := sum_le_sum fun i hi => (mem_filter.mp hi).2
         _ ≤ ∑ i,I i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => non i)
  apply (le_div_iff₀ (mul_pos δ.property.1 e.property.1)).mpr
  change (J.card:ℝ)*((δ:ℝ)*e)≤1
  nlinarith only [energy,mul_le_mul_of_nonneg_right charge δ.property.1.le]

end MathlibExt.Complexity
