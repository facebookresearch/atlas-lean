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

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma factor {s : ℕ} {D : Fin s → Type*} [∀ j, Fintype (D j)] (f : ∀ j, D j → ℝ) :
    (𝔼 x : ∀ j, D j, ∏ j, f j (x j)) = ∏ j, 𝔼 v, f j v := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_pi,Nat.cast_prod,prod_div_distrib,
    ← Fintype.prod_sum]
private lemma atom (n : ℕ) (f : BoolCube n → ℝ) (a b : ℝ) (z : BoolCube n)
    (hz : f z = a) (other : ∀ x, x ≠ z → f x = b) :
    (𝔼 x, f x) = b + (a-b)/(2:ℝ)^n := by
  have eq x : f x = b + (if x=z then a-b else 0) := by by_cases h : x=z <;> simp [h,hz,other]
  simp only [eq,expect_add_distrib,Fintype.expect_const]; congr 1
  rw [Fintype.expect_eq_sum_div_card]; simp [BoolCube]

/-- **Error of predicting a read-once DNF from partly seen terms.**
In term $j$ of a disjoint-term monotone DNF, observe $k_j$ bits and hide $l_j$ bits, all
independent and fair. Given the observed blocks $x$, let $P(x)$ be the product of
$1-2^{-l_j}$ over blocks whose observed bits are all true. This is the conditional
probability of a false output. The smallest prediction error using only $x$ is
$\mathbb E_x\min(P(x),1-P(x))$. Writing $a_j=2^{-k_j}$ and $b_j=2^{-l_j}$, this minimum
is at least $\prod_j(1-a_j b_j)-\prod_j(1-2a_j b_j+a_j b_j^2)$. Empty blocks and an empty
set of terms are allowed; the empty conjunction is true and the empty disjunction false.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Propositions 4.12–4.14, pp. 96–97, discuss tribes; Exercise 4.15, p. 109,
asks for an asymptotic junta-distance obstruction and suggests using conditional variance. The
finite error calculation for arbitrary observed block sizes is proved here. -/
theorem unseen_bits_read_once_dnf {s : ℕ} (k l : Fin s → ℕ) :
    let X := ∀ j, BoolCube (k j)
    let Y := ∀ j, BoolCube (l j)
    let g := fun (x : X) (y : Y) => decide (∃ j, x j = (fun _ => true) ∧ y j = (fun _ => true))
    let a := fun j => 1/(2:ℝ)^(k j); let b := fun j => 1/(2:ℝ)^(l j)
    let P := fun x : X => ∏ j, if x j = (fun _ => true) then 1-b j else 1
    let risk := fun h : X → Bool => 𝔼 x, 𝔼 y, if h x ≠ g x y then (1:ℝ) else 0
    let opt := 𝔼 x, min (P x) (1-P x)
    (∀ h, opt ≤ risk h) ∧ (∃ h, risk h=opt) ∧
      (∏ j, (1-a j*b j)) - ∏ j, (1-2*a j*b j+a j*b j^2) ≤ opt := by
  classical
  intro X Y g a b p risk opt
  let blockProb (j : Fin s) (x : BoolCube (k j)) := if x = (fun _ => true) then 1-b j else 1
  have prob x : (𝔼 y : Y, if g x y=false then (1:ℝ) else 0) = p x := by
    let avoid j (y : BoolCube (l j)) : ℝ :=
      if x j = (fun _ => true) ∧ y=(fun _ => true) then 0 else 1
    have eq y : (if g x y=false then (1:ℝ) else 0) = ∏ j, avoid j (y j) := by
      by_cases ok : ∃ j, x j=(fun _ => true) ∧ y j=(fun _ => true)
      · obtain ⟨j,h⟩ := ok
        rw [prod_eq_zero (f := fun i => avoid i (y i)) (mem_univ j) (by simp [avoid,h])]
        simp [g,show ∃ i, x i=(fun _ => true) ∧ y i=(fun _ => true) from ⟨j,h⟩]
      · simp [g,avoid,not_exists.mp ok]
    simp_rw [eq]; rw [factor]; apply prod_congr rfl; intro j _
    by_cases z : x j=(fun _ => true)
    · rw [ite_eq_left z,atom _ _ 0 1 (fun _ => true) (by simp [avoid,z]) (by
        intro v h; simp [avoid,z,h])]; dsimp [b]; ring
    · simp [avoid,z]
  have fail (h : X → Bool) (x : X) : (𝔼 y : Y, if h x ≠ g x y then (1:ℝ) else 0) =
      if h x then p x else 1-p x := by
    cases e : h x
    · have pt y : (if false ≠ g x y then (1:ℝ) else 0) = 1-(if g x y=false then 1 else 0) := by
        cases g x y <;> norm_num
      simp_rw [pt,expect_sub_distrib,Fintype.expect_const,prob]; rfl
    · have pt (y : Y) : (if true ≠ g x y then (1:ℝ) else 0) =
          (if g x y=false then 1 else 0) := by cases g x y <;> norm_num
      simp_rw [pt,prob]; rfl
  have moments j : (𝔼 z, blockProb j z) = 1-a j*b j ∧
      (𝔼 z, (blockProb j z)^2) = 1-2*a j*b j+a j*b j^2 := by
    constructor
    · rw [atom _ _ (1-b j) 1 (fun _ => true) (by simp [blockProb]) (by
        intro v h; simp [blockProb,h])]
      dsimp [a]; ring
    · rw [atom _ _ ((1-b j)^2) 1 (fun _ => true) (by simp [blockProb])
        (by
        intro v h; simp [blockProb,h])]
      dsimp [a]; ring
  refine ⟨fun h => expect_le_expect (fun x _ => by rw [fail]; split <;> simp),?_,?_⟩
  · refine ⟨fun x => decide (p x ≤ 1-p x),?_⟩; apply expect_congr rfl; intro x _
    rw [fail (fun x => decide (p x ≤ 1-p x)) x]; by_cases le : p x ≤ 1-p x <;> simp [le,min_def]
  · have p1 : (𝔼 x, p x) = ∏ j, (1-a j*b j) :=
      (factor blockProb).trans (prod_congr rfl fun j _ => (moments j).1)
    have p2 : (𝔼 x, p x^2) = ∏ j, (1-2*a j*b j+a j*b j^2) := by
      change (𝔼 x : X, (∏ j, blockProb j (x j))^2) = _; simp_rw [← prod_pow]
      rw [factor (fun j z => blockProb j z^2)]
      exact prod_congr rfl fun j _ => (moments j).2
    rw [← p1, ← p2, ← expect_sub_distrib]; apply expect_le_expect; intro x _
    have lo : 0 ≤ p x := by rw [← prob]; exact expect_nonneg fun _ _ => by split <;> norm_num
    have hi : p x ≤ 1 := by
      rw [← prob x]; exact expect_le univ_nonempty fun _ _ => by split <;> norm_num
    apply le_min <;> nlinarith [sq_nonneg (p x),sq_nonneg (1-p x)]

end BooleanCube
