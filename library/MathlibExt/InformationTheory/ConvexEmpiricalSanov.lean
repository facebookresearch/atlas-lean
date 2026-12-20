/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi

namespace InformationTheory

open Finset Real Set

/-- **A convex set of types satisfies a Sanov upper bound without a polynomial factor.**
Draw $n>0$ independent symbols from a strictly positive law $p$ on a finite alphabet. For any
collection of words whose empirical probability vectors belong to a convex set $C$, its
probability is at most $\exp(-nL)$ if every probability vector $q\in C$ satisfies
$D(q\Vert p)\ge L$. The divergence uses natural logarithms, with zero-mass terms set to zero.
No topological closure or limiting blocklength is needed. The collection may be empty and
need not include every word whose type lies in $C$. Its probability is also at most one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.23(b,c), p. 335, asks for the finite-block bound
for the full empirical event of a convex set. The positive-reference version in nats for any
subcollection and any common divergence lower bound is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem convex_empirical_sanov {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ) (hn : 0 < n)
    (p : X → ℝ) (hp : ∀ x, 0 < p x) (pn : ∑ x, p x = 1) (A : Finset (Fin n → X))
    (C : Set (X → ℝ)) (hc : Convex ℝ C) (L : ℝ) :
    let f := fun (w : Fin n → X) (x : X) => (∑ i, if w i = x then (1:ℝ) else 0) / n
    (∀ w ∈ A, f w ∈ C) → (∀ q ∈ C, (∀ x, 0 ≤ q x) → (∑ x, q x) = 1 →
      L ≤ ∑ x, q x * log (q x / p x)) →
      (∑ w ∈ A, ∏ i, p (w i)) ≤ min 1 (exp (-(n:ℝ) * L)) := by
  classical
  intro f inside lower
  apply le_min
  · have norm : (∑ w : Fin n → X,∏ i,p (w i))=1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) x => p x)];simp [pn]
    rw [← norm];exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg fun i _ => (hp _).le)
  rcases A.eq_empty_or_nonempty with h|ha
  · simp [h,(exp_pos _).le]
  let P := fun w : Fin n → X => ∏ i,p (w i)
  let M := ∑ w ∈ A,P w
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have pp w : 0<P w := prod_pos (fun _ _ => hp _)
  have mp : 0<M := sum_pos (fun _ _ => pp _) ha
  let a := fun w => P w/M
  have ap w : 0<a w := div_pos (pp w) mp
  have an : (∑ w ∈ A,a w)=1 := by dsimp [a]; rw [← sum_div]; exact div_self mp.ne'
  let q := fun x => ∑ w ∈ A,a w*f w x
  have fn w : (∑ x,f w x)=1 := by
    dsimp only [f]; rw [← sum_div,sum_comm]; simp [np.ne']
  have non w x : 0≤f w x := by
    dsimp only [f]; exact div_nonneg (sum_nonneg fun j _ => by split <;> norm_num) np.le
  have qn : (∑ x,q x)=1 := by dsimp only [q]; rw [sum_comm]; simp_rw [← mul_sum,fn,mul_one,an]
  have qp x : 0≤q x := sum_nonneg fun w _ => mul_nonneg (ap w).le (non w x)
  have mem : q ∈ C := by
    have h := hc.sum_mem (t := A) (w := a) (z := f) (fun w _ => (ap w).le) an inside
    have eq : (∑ w ∈ A,a w • f w)=q := by funext x;rw [Finset.sum_apply];rfl
    rwa [eq] at h
  have present w (hw : w ∈ A) i : 0<q (w i) := by
    have e := single_le_sum (s := univ) (f := fun j : Fin n => if w j=w i then (1:ℝ) else 0)
      (fun j _ => by positivity) (mem_univ i)
    have fp : 0<f w (w i) :=
      div_pos (by simpa only [ite_true] using (lt_of_lt_of_le (by simp) e)) np
    exact (mul_pos (ap _) fp).trans_le (single_le_sum (s := A)
      (fun j _ => mul_nonneg (ap j).le (non j _)) hw)
  let g := fun x => log (q x/p x)
  let T := fun w : Fin n → X => ∑ i,g (w i)
  have atom w : T w=(n:ℝ)*∑ x,f w x*g x := by
    dsimp only [T,f]; simp_rw [div_mul_eq_mul_div,← sum_div]; rw [mul_div_cancel₀ _ np.ne']
    simp_rw [sum_mul]; rw [sum_comm]; simp [ite_mul]
  have mean : (∑ w ∈ A,a w*T w)=(n:ℝ)*∑ x,q x*g x := by
    simp_rw [atom]; dsimp only [q]; simp_rw [sum_mul, mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro w _; apply sum_congr rfl;intro i _;ring
  have tilted w (hw : w ∈ A) : P w*exp (T w)=∏ i,q (w i) := by
    dsimp only [P,T,g]; rw [exp_sum,← prod_mul_distrib]; apply prod_congr rfl; intro i _
    rw [exp_log (div_pos (present w hw i) (hp _))]; field_simp [(hp _).ne']
  have all : (∑ w : Fin n → X,∏ i,q (w i))=1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => q x)]; simp [qn]
  have jensen := convexOn_exp.map_sum_le (t := A) (w := a) (p := T)
    (fun w _ => (ap w).le) an (fun _ _ => mem_univ _)
  simp only [smul_eq_mul,mean] at jensen
  have ub : (∑ w ∈ A,a w*exp (T w))≤1/M := by
    dsimp only [a]; simp_rw [div_mul_eq_mul_div,← sum_div]
    apply div_le_div_of_nonneg_right _ mp.le; rw [← all]
    apply le_trans (le_of_eq (sum_congr rfl tilted))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => prod_nonneg fun i _ => qp _)
  have ll := lower q mem qp qn
  have bd := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ll np.le)).trans (jensen.trans ub)
  rw [neg_mul,exp_neg]; apply (le_inv_comm₀ mp (exp_pos _)).mpr; simpa [one_div] using bd

end InformationTheory
