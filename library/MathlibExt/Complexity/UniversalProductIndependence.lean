/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset MvPolynomial
open scoped BigOperators

private theorem multiBound {n : ℕ} (f : BoolCube n → Bool) i :
    (multilinearExtension f).degreeOf i≤1 := by
  classical
  apply (degreeOf_sum_le ..).trans; apply Finset.sup_le; intro x _
  apply (degreeOf_C_mul_le ..).trans; apply (degreeOf_prod_le ..).trans
  have b j : (if x j then (X j : MvPolynomial (Fin n) ℝ) else 1-X j).degreeOf i ≤
      if i=j then 1 else 0 := by
    by_cases bit : x j=true
    · rw [ite_eq_left bit,degreeOf_X]
    · rw [ite_eq_right bit]; apply (degreeOf_sub_le ..).trans; simp [degreeOf_X,degreeOf_one]
  exact (sum_le_sum (fun j _ => b j)).trans (by simp)

private theorem cubeUnique {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) (a : ∀ i, P.degreeOf i ≤ 1)
    (b : ∀ i, Q.degreeOf i ≤ 1) (e : ∀ x : BoolCube n,eval (fun i => if x i then 1 else 0) P=
      eval (fun i => if x i then 1 else 0) Q) : P=Q := by
  classical
  by_contra ne
  let g := P-Q; have ng : g≠0 := sub_ne_zero.mpr ne
  obtain ⟨m,hm,top⟩ := g.support.exists_mem_eq_sup (support_nonempty.mpr ng) (fun s => s.sum (fun _
    k => k))
  have h := combinatorial_nullstellensatz_exists_eval_ne_zero g m (mem_support_iff.mp hm)
    (show g.totalDegree=m.degree from top) (fun _ => ({0,1}:Finset ℝ)) (fun i => by
      have u := (monomial_le_degreeOf i hm).trans ((degreeOf_sub_le i P Q).trans (max_le (a i) (b
        i)))
      norm_num; omega)
  obtain ⟨z,hz,no⟩ := h; let x := fun i => decide (z i=1)
  have id : (fun i => if x i then (1:ℝ) else 0)=z := by
    funext i
    have v : z i=0 ∨ z i=1 := by simpa only [mem_insert,mem_singleton] using hz i
    rcases v with v|v <;> simp [x,v]
  exact no (by dsimp only [g]; rw [map_sub,sub_eq_zero,←id,e x])

/-- **Independence at all product biases is equivalent to disjoint active variables.**
On finitely many independent bits, let the success chance of each bit vary separately
through $(0,1)$. Two Boolean events have factorizing probabilities for every such vector
exactly when no variable occurs with positive individual degree in both multilinear
probability polynomials. The polynomials evaluate at the bias vector to the event
probabilities; the condition does not follow from independence at a single bias.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.4, p. 35, asks for the independent-input expectation of a
multilinear extension. The universal independence criterion for two bit events is proved here. -/
theorem universal_product_independence {n : ℕ} (f g : BoolCube n → Bool) :
    let P := multilinearExtension f; let Q := multilinearExtension g
    let H := multilinearExtension (fun x => f x && g x)
    ((∀ p : Fin n → ℝ,(∀ i,p i∈Set.Ioo (0:ℝ) 1) → eval p H=eval p P*eval p Q) ↔
      ∀ i,P.degreeOf i=0 ∨ Q.degreeOf i=0) ∧
      ((∀ i,P.degreeOf i=0 ∨ Q.degreeOf i=0) → ∀ p : Fin n → ℝ,eval p H=eval p P*eval p Q) := by
  classical
  intro P Q H
  have points (x : BoolCube n) : eval (fun i => if x i then 1 else 0) H=
      eval (fun i => if x i then 1 else 0) (P*Q) := by
    simp only [P,Q,H,map_mul,eval_multilinearExtension]; cases f x <;> cases g x <;> norm_num
  have build (dis : ∀ i,P.degreeOf i=0 ∨ Q.degreeOf i=0) : H=P*Q := by
    apply cubeUnique _ _ (multiBound _) _ points; intro i; apply (degreeOf_mul_le ..).trans
    rcases dis i with e|e
    · rw [e,zero_add]; exact multiBound _ _
    · rw [e,add_zero]; exact multiBound _ _
  have all (dis : ∀ i,P.degreeOf i=0 ∨ Q.degreeOf i=0) p : eval p H=eval p P*eval p Q := by
    rw [build dis,map_mul]
  refine ⟨⟨?_,fun d p _ => all d p⟩,all⟩; intro h
  have id : H=P*Q := MvPolynomial.funext_set (fun _ => Set.Ioo (0:ℝ) 1)
    (fun _ => Set.Ioo_infinite (by norm_num)) (fun p hp => by rw [map_mul]; exact h p (fun i => hp
      i (by simp)))
  intro i; by_cases p : P=0; · simp [p]
  by_cases q : Q=0; · simp [q]
  have small : H.degreeOf i≤1 := multiBound _ i
  rw [id,degreeOf_mul_eq p q] at small; omega

end BooleanCube
