/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Matrix Real

/-- **Fisher matrix, inverse and determinant for categorical probabilities.**
Use a finite index set of free coordinates $p_i>0$ and give the remaining category mass
$r=1-\sum_i p_i>0$. Let $J$ be the matrix of expected products of log-probability derivatives
with respect to the free coordinates. Then $J_{ij}=\mathbf1_{i=j}/p_i+1/r$, its inverse has
entries $\mathbf1_{i=j}p_i-p_i p_j$, and its determinant is the reciprocal of the product of
all category probabilities, including $r$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.6, Example 2.6, (2.37)–(2.39), p. 40.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem categorical_fisher_matrix {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i < 1) :
    let r := 1-∑ i, p i
    let mass := fun x : Option J => x.elim r p
    let dir := fun (x : Option J) i => x.elim (-1:ℝ) (fun j => if i=j then 1 else 0)
    let score := fun x i => deriv (fun t : ℝ => log (mass x+t*dir x i)) 0
    let F : Matrix J J ℝ := of fun i j => ∑ x, mass x*score x i*score x j
    F = of (fun i j => (if i=j then (p i)⁻¹ else 0)+r⁻¹) ∧
      F⁻¹ = of (fun i j => (if i=j then p i else 0)-p i*p j) ∧ F.det = (r*∏ i, p i)⁻¹ := by
  intro r mass dir score F
  have r0 : 0 < r := sub_pos.mpr hs
  have m0 (x : Option J) : 0 < mass x := by cases x <;> first | exact r0 | apply hp
  have sc x i : score x i = dir x i/mass x := by
    have h := (((hasDerivAt_id (0:ℝ)).mul_const (dir x i)).const_add (mass x)).log
      (by simpa using (m0 x).ne')
    simpa [score] using h.deriv
  let A : Matrix J J ℝ := of fun i j => (if i=j then (p i)⁻¹ else 0)+r⁻¹
  let B : Matrix J J ℝ := of fun i j => (if i=j then p i else 0)-p i*p j
  have ea : F = A := by
    ext i j; change (∑ x, mass x*score x i*score x j) = _
    simp_rw [sc]; rw [Fintype.sum_option]; dsimp [mass,dir,A,Option.elim]
    have single (x : J) : p x*((if i=x then 1 else 0)/p x)*((if j=x then 1 else 0)/p x) =
        if i=x then (if j=i then (p i)⁻¹ else 0) else 0 := by
      by_cases h : i=x <;> by_cases k : j=x <;> simp_all [one_div,(hp _).ne']
    simp_rw [single]; by_cases h : i=j <;> simp [h,eq_comm] <;> field_simp; ring
  have eb : A*B = 1 := by
    ext i j; rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ k, ((if i=k then (p i)⁻¹ else 0)+r⁻¹)*B k j) = _
    simp only [add_mul,sum_add_distrib,← mul_sum,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    change (p i)⁻¹*B i j+r⁻¹*(∑ k, B k j) = _
    have col : ∑ k, B k j = p j-(∑ k, p k)*p j := by simp [B,sum_sub_distrib,← sum_mul]
    rw [col,show (∑ k, p k)=1-r by dsimp [r]; ring]; dsimp only [B,of_apply]
    by_cases ij : i=j
    · subst j; simp only [ite_true]; field_simp [(hp i).ne',r0.ne']; ring
    · simp only [ij,ite_false]; field_simp [(hp i).ne',r0.ne']; ring
  let u := fun i => p i/r
  let U := replicateCol Unit u * replicateRow Unit (fun _ : J => (1:ℝ))
  have fact : A = diagonal (fun i => (p i)⁻¹)*(1+U) := by
    ext i j; rw [diagonal_mul,Matrix.add_apply,Matrix.one_apply]
    change _ = _*((if i=j then 1 else 0)+∑ k : Unit, u i*1)
    dsimp only [A,of_apply,u]
    simp only [sum_const,card_univ,Fintype.card_unit,nsmul_eq_mul,Nat.cast_one,one_mul,mul_one]
    by_cases ij : i=j
    · subst j; simp only [ite_true]; field_simp [(hp i).ne',r0.ne']
    · simp only [ij,ite_false]; field_simp [(hp i).ne',r0.ne']; ring
  refine ⟨ea,ea ▸ inv_eq_right_inv eb,?_⟩
  rw [ea,fact,det_mul,det_diagonal,det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct,one_mul,u,← sum_div,prod_inv_distrib,_root_.mul_inv_rev]
  have e : 1+(∑ i, p i)/r=r⁻¹ := by field_simp; dsimp [r]; ring
  rw [e]

end InformationTheory
