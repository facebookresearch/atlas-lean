/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Finset

private lemma layers (x L : ℕ) (h : x ≤ L) : (x : ℝ) = ∑ k ∈ range L, if k < x then 1 else 0 := by
  rw [sum_boole]; have eq : (range L).filter (fun k => k < x) = range x := by
    ext k; simp only [mem_filter,mem_range]; omega
  rw [eq,card_range]

/-- **Exact average maximum-likelihood decoding success for an iid random codebook.**
Suppose a finite channel has probabilities $W_{xy}/L$, with integer scores and a common
positive denominator $L$. Draw $m>0$ code letters independently from $p$, allowing repeats.
For each output and integer threshold $k<L$, let $F_y(k)$ be the probability under $p$ of
a score at most $k$. The mean optimal success under equiprobable messages is the sum over
$y,k$ of $1-F_y(k)^m$, divided by $mL$. One decoder per book attains the maximum. The
unnormalized numerator counts ties without treating all tied messages as failures.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §18.2, pp. 353–355, gives the maximum-likelihood decoder (18.8) and the
i.i.d. codebook ensemble $c_m \sim P_X$ (p. 355); §18.5, pp. 359–360, bounds the
ensemble-averaged maximum-likelihood error (Theorem 18.8) and discusses ties; §18.7,
pp. 367–369, defines the score $S(C)$ (p. 367), and on p. 369 the proof of Lemma 18.16, applied
in the proof of Theorem 18.15, gives the exact mean (18.24) of the maximum over an i.i.d.
codebook, the identity behind the ensemble mean here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem random_code_maximum_score {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (pn : ∑ x, p x = 1) (W : X → Y → ℕ) (L m : ℕ) (hm : 0 < m)
    (hW : ∀ x y, W x y ≤ L) :
    let wt := fun C : Fin m → X => ∏ i, p (C i)
    let win := fun (C : Fin m → X) (d : Y → Fin m) => ∑ y, W (C (d y)) y
    let F := fun y k => ∑ x, if W x y ≤ k then p x else 0
    ∃ dec : (Fin m → X) → Y → Fin m,
      (∀ C, IsGreatest (Set.range (win C)) (win C (dec C))) ∧
      (∑ C, wt C * (win C (dec C) : ℝ)) = ∑ y, ∑ k ∈ range L, (1 - (F y k)^m) := by
  classical
  intro wt win F
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have pick (C : Fin m → X) y : ∃ i, ∀ j, W (C j) y ≤ W (C i) y := by
    obtain ⟨i,_,h⟩ := exists_max_image (univ : Finset (Fin m)) (fun j => W (C j) y) univ_nonempty
    exact ⟨i,fun j => h j (mem_univ _)⟩
  choose d best using pick
  have norm : ∑ C, wt C = 1 := by
    dsimp only [wt]; rw [←Fintype.prod_sum (fun (_ : Fin m) x => p x)]
    simp only [pn,prod_const_one]
  have cdf (y : Y) (k : ℕ) :
      (∑ C, wt C * (if ∀ i, W (C i) y ≤ k then (1:ℝ) else 0)) = (F y k)^m := by
    have replace (C : Fin m → X) : wt C * (if ∀ i, W (C i) y ≤ k then (1:ℝ) else 0) =
        ∏ i, if W (C i) y ≤ k then p (C i) else 0 := by
      by_cases h : ∀ i, W (C i) y ≤ k
      · simp [wt,h]
      · obtain ⟨j,hj⟩ := Classical.not_forall.mp h
        simp only [ite_eq_right h,mul_zero]; exact (prod_eq_zero (mem_univ j) (by simp [hj])).symm
    simp_rw [replace]; rw [←Fintype.prod_sum (fun (_ : Fin m) x => if W x y ≤ k then p x else 0)]
    simp [F]
  have level (y : Y) (k : ℕ) :
      (∑ C, wt C * (if k < W (C (d C y)) y then (1:ℝ) else 0)) = 1 - (F y k)^m := by
    have atom (C : Fin m → X) : wt C * (if k < W (C (d C y)) y then (1:ℝ) else 0) =
        wt C - wt C * (if ∀ i, W (C i) y ≤ k then (1:ℝ) else 0) := by
      by_cases h : k < W (C (d C y)) y
      · have no : ¬∀ i, W (C i) y ≤ k := fun hh => h.not_ge (hh _); simp [h,no]
      · have yes : ∀ i, W (C i) y ≤ k := fun i => (best C y i).trans (le_of_not_gt h); simp [h,yes]
    simp_rw [atom]; rw [sum_sub_distrib,norm,cdf]
  refine ⟨d, fun C => ⟨⟨d C,rfl⟩,?_⟩, ?_⟩
  · rintro _ ⟨g,rfl⟩; exact sum_le_sum fun y _ => best C y (g y)
  · dsimp only [win]; simp only [Nat.cast_sum, mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro y _
    simp_rw [layers (W _ y) L (hW _ y), mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun k _ => level y k

end InformationTheory
