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
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private lemma local_delta {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : A → ℝ) (b : Module.Basis B ℝ (A → ℝ))
    (orth : ∀ i j, (∑ x, p x * b i x * b j x) = if i = j then 1 else 0) (x y : A) :
    (∑ i,p y*b i y*b i x) = if y=x then 1 else 0 := by
  classical
  let f (z : A) : ℝ := if y=z then 1 else 0
  have exp z : (∑ i,b.repr f i*b i z)=f z := by simpa using congrFun (b.sum_repr f) z
  have co i : (∑ z,p z*f z*b i z) = b.repr f i := by
    conv_lhs => enter [2,z]; rw [← exp z]
    simp_rw [mul_sum,sum_mul]; rw [sum_comm]; calc _ = ∑ j,b.repr f j*(∑ z,p z*b j z*b i z) := by
                                                      apply sum_congr rfl; intro j _; rw [mul_sum]
                                                      apply sum_congr rfl; intros; ring
                                                 _ = _ := by simp_rw [orth]; simp [mul_ite]
  have dir i : p y*b i y = b.repr f i := by simpa [f,mul_ite,ite_mul] using co i
  simpa only [dir] using exp x

open Classical in
/-- **Fourier degree characterizes sums of finite-alphabet juntas.**
Take independent inputs on a finite nonempty alphabet, each with the same positive
probabilities summing to one. Choose a real orthonormal basis of one-symbol functions
for the weighted inner product (orthonormality with the constant basis vector already
normalizes the weights), indexed by a finite set with one distinguished index for the constant one.
A real table on $n$ symbols is a finite sum of terms each depending on at most $k$ positions
if and only if every product Fourier coefficient with more than $k$ nonconstant factors
vanishes. A coefficient is the product-law mean of the table times that basis product.
This degree-bound formulation includes the zero table and $n=0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Definition 8.32 and Proposition 8.33, p. 215, identify junta-sum degree with
maximum Fourier support size for nonzero functions; Corollary 8.20, p. 213, gives vanishing
outside the variables of a junta. The degree-bound equivalence including the zero table and
empty input is proved here. -/
theorem finite_alphabet_junta_degree {A B : Type} [Fintype A] [Finite B] [Nonempty A]
    (p : A → ℝ)
    (b : Module.Basis B ℝ (A → ℝ)) (zero : B) (unit : ∀ a, b zero a = 1)
    (orth : ∀ i j, (∑ x, p x * b i x * b j x) = if i = j then 1 else 0)
    (n k : ℕ) (f : (Fin n → A) → ℝ) :
    let U := fun α : Fin n → B => univ.filter fun i => α i≠zero
    let c := fun (g : (Fin n → A) → ℝ) (α : Fin n → B) =>
      ∑ x : Fin n → A, g x * ∏ i, p (x i)*b (α i) (x i)
    (∀ α, k<(U α).card → c f α=0) ↔
      ∃ (m : ℕ) (S : Fin m → Finset (Fin n)) (g : Fin m → (Fin n → A) → ℝ),
        (∀ t, (S t).card≤k) ∧ (∀ t x y, (∀ i ∈ S t,x i=y i) → g t x=g t y) ∧
        ∀ x, f x=∑ t,g t x := by
  classical
  let _ := Fintype.ofFinite B
  intro U c
  let Φ (α : Fin n → B) (x : Fin n → A) := ∏ i,b (α i) (x i)
  have expand x : (∑ α,c f α*Φ α x)=f x := by
    dsimp only [c,Φ]; simp_rw [sum_mul]; rw [sum_comm]
    have factor (z : Fin n → A) : (∑ α : Fin n → B,
        (f z*∏ i,p (z i)*b (α i) (z i)) * ∏ i,b (α i) (x i)) = if z=x then f z else 0 := by
      simp_rw [mul_assoc, ← prod_mul_distrib, ← mul_sum,
        ← Fintype.prod_sum (fun i j => p (z i)*b j (z i)*b j (x i)),local_delta p b orth]
      by_cases e : z=x
      · simp [e]
      · obtain ⟨i,h⟩ := Function.ne_iff.mp e
        rw [prod_eq_zero (mem_univ i) (ite_eq_right h)]; simp [e]
    simp_rw [factor]; simp
  constructor
  · intro van; let F := univ.filter fun α : Fin n → B => (U α).card ≤ k
    let e := F.equivFin.symm
    refine ⟨F.card,fun t => U (e t),fun t x => c f (e t)*Φ (e t) x,
      fun t => (mem_filter.mp (e t).property).2,?_,?_⟩
    · intro t x y agree; apply congrArg (c f (e t) * ·); apply prod_congr rfl; intro i _
      by_cases hi : (e t).val i=zero
      · simp [hi,unit]
      · rw [agree i (by simp [U,hi])]
    · intro x; change f x = ∑ t,c f (e t)*Φ (e t) x
      rw [e.sum_comp (fun α : F => c f α*Φ α x),Finset.sum_coe_sort F (fun α => c f α*Φ α x)]
      exact (expand x).symm.trans
        (sum_subset (subset_univ F) (fun α _ h => by simp [van α (by simpa [F] using h)])).symm
  · rintro ⟨m,S,g,bound,dep,repr⟩ α tooBig
    dsimp only [c]; simp_rw [repr,sum_mul]; rw [sum_comm]; apply sum_eq_zero; intro t _
    obtain ⟨i,hi,off⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (bound t) tooBig)
    let e := Equiv.piSplitAt i (fun _ : Fin n => A)
    let z (w : {j : Fin n // j≠i} → A) := e.symm (Classical.arbitrary A,w)
    have cancel : (∑ a,p a*b (α i) a)=0 := by
      have h := orth (α i) zero; simpa [unit,(mem_filter.mp hi).2] using h
    rw [← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]; apply sum_eq_zero; intro w _
    have row a : g t (e.symm (a,w)) * (∏ j,p ((e.symm (a,w)) j)*b (α j) ((e.symm (a,w)) j)) =
        (g t (z w) * ∏ j ∈ univ.erase i,p (z w j)*b (α j) (z w j))*(p a*b (α i) a) := by
      have agree j (ne : j≠i) : e.symm (a,w) j=z w j := by simp [e,z,Equiv.piSplitAt,ne]
      have yes := dep t (e.symm (a,w)) (z w) fun j hj => agree j (ne_of_mem_of_not_mem hj off)
      rw [yes, ← mul_prod_erase univ _ (mem_univ i)]
      have atI : e.symm (a,w) i=a := by simp [e,Equiv.piSplitAt]
      rw [atI]
      have same := prod_congr (s₁ := univ.erase i) rfl fun j hj =>
        congrArg (fun u => p u*b (α j) u) (agree j (mem_erase.mp hj).1)
      rw [same]; ring
    simp_rw [row, ← mul_sum,cancel,mul_zero]

end MathlibExt.Complexity
