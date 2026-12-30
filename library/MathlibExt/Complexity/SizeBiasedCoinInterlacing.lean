/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset
open scoped BigOperators

/-- **Strict interlacing of Bernoulli parameters after removing a size-biased success.**
For a sum of $n+1$ independent bits with strictly increasing probabilities in $(0,1)$,
weight each count by its size, normalize and subtract one. The new count has the law
of a sum of $n$ independent bits: its generating polynomial is a product of normalized
linear factors with success probabilities strictly inside the consecutive original
gaps. The normalizer is the sum of the original probabilities.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, asks about products of unequal interior bit laws.
The size-biased count factorization and strict interlacing are proved here. -/
theorem size_biased_coin_interlacing (n : ℕ) (p : Fin (n + 1) → ℝ) (inc : StrictMono p)
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    let F : ℝ → ℝ[X] := fun u => C u*X+C (1-u)
    let P := ∏ i,F (p i)
    P.derivative.eval 1=∑ i,p i ∧ ∃ q : Fin n → ℝ,
      (∀ i,p i.castSucc<q i ∧ q i<p i.succ) ∧
      P.derivative=C (∑ i,p i)*∏ i,F (q i) := by
  classical
  intro F P
  have ev a t : (F a).eval t=a*t+(1-a) := by simp [F]
  have norm : P.derivative.eval 1=∑ i,p i := by
    dsimp only [P]; rw [derivative_prod_finset,eval_finsetSum]; apply sum_congr rfl
    intro i _; simp [F,eval_prod]
  refine ⟨norm,?_⟩
  let r := fun i => 1-(p i)⁻¹
  have root i : P.eval (r i)=0 := by
    dsimp only [P]; rw [eval_prod]; apply prod_eq_zero (mem_univ i)
    rw [ev]; dsimp only [r]; field_simp [(hp i).1.ne']; ring
  have ord : StrictMono r := fun i j ij => sub_lt_sub_left (inv_lt_inv₀ (hp j).1 (hp i).1 |>.mpr
    (inc ij)) _
  have neg i : r i<0 := by dsimp only [r]; have := one_lt_inv_iff₀.mpr (hp i); linarith
  have gap (i : Fin n) : ∃ z∈Set.Ioo (r i.castSucc) (r i.succ), P.derivative.eval z=0 := by
    obtain ⟨z,hz,der⟩ := exists_deriv_eq_zero (ord Fin.castSucc_lt_succ) P.continuousOn
      ((root i.castSucc).trans (root i.succ).symm)
    exact ⟨z,hz,by simpa only [P.deriv] using der⟩
  choose z hz dz using gap
  let q := fun i => (1-z i)⁻¹
  have den i : 0<1-z i := by linarith only [(hz i).2,neg i.succ]
  have convert' i : (1-r i)⁻¹=p i := by simp [r]
  have qo i : p i.castSucc<q i ∧ q i<p i.succ := by
    rw [←convert' i.castSucc,←convert' i.succ]; constructor
    · apply (inv_lt_inv₀ (by linarith only [neg i.castSucc]) (den i)).mpr; linarith only [(hz i).1]
    · apply (inv_lt_inv₀ (den i) (by linarith only [neg i.succ])).mpr; linarith only [(hz i).2]
  refine ⟨q,qo,?_⟩
  have iz : StrictMono z := by
    intro i j ij
    exact (hz i).2.trans_le ((ord.monotone (show i.succ≤j.castSucc from ij)).trans (hz j).1.le)
  let T := univ.image z; have not1 : (1:ℝ)∉T := by
    rintro h; obtain ⟨i,_,e⟩ := mem_image.mp h; linarith only [e,(hz i).2,neg i.succ]
  have sz : (insert 1 T).card=n+1 := by
    rw [card_insert_of_notMem not1,card_image_of_injective _ iz.injective]; simp
  have fd (a : ℝ) : (F a).natDegree≤1 := by
    apply (natDegree_add_le ..).trans; apply max_le
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le a 1
    · simp
  have prodDeg {m} (b : Fin m → ℝ) : (∏ i,F (b i)).natDegree≤m :=
    (natDegree_prod_le ..).trans (by simpa using sum_le_sum (s := univ) (fun i _ => fd (b i)))
  apply eq_of_degrees_lt_of_eval_finset_eq (insert 1 T)
  · apply degree_le_natDegree.trans_lt; rw [sz]; exact_mod_cast (show P.derivative.natDegree<n+1 by
      have h := natDegree_derivative_le P; have b := prodDeg p; change P.natDegree≤n+1 at b; omega)
  · apply degree_le_natDegree.trans_lt; rw [sz]
    exact_mod_cast (show (C (∑ i,p i)*∏ i,F (q i)).natDegree<n+1 by
      exact ((natDegree_C_mul_le ..).trans (prodDeg q)).trans_lt (Nat.lt_succ_self n))
  · intro t ht; rcases mem_insert.mp ht with h|h
    · subst t; rw [norm,eval_mul,eval_C,eval_prod]; simp [ev]
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have zz : (F (q i)).eval (z i)=0 := by rw [ev]; dsimp only [q]; field_simp [(den i).ne']; ring
      rw [dz,eval_mul,eval_prod,prod_eq_zero (mem_univ i) zz,mul_zero]

end MathlibExt.Probability
