/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Fixed-volume sign rounding assigns its positive labels to the largest scores.**
Let $f$ be a real-valued score on the uniform Boolean $n$-cube. For a set $A$ of inputs, put
$+1$ on $A$ and $-1$ elsewhere, and let $J(A)$ be the mean of $(f(x) - \text{sign}_A(x))^2$
over the cube. For every set $A$,
$J(A) = \mathbb E[f^2] + 1 + 2\mathbb E[f] - 4\sum_{x \in A} f(x)/2^n$.
For every integer $k$ with $0 \le k \le 2^n$, some set of size $k$ minimizes $J$ among sets of
size $k$, and a set $A$ of size $k$ is such a minimizer if and only if $f(y) \le f(x)$ for
every $x \in A$ and every $y \notin A$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.34, p. 89, asks about random-threshold rounding of an
approximate real score to signs. The constrained problem minimizing squared error at an exactly
specified number of positive labels, with the complete boundary tie criterion, is proved here
and is not the claim of the exercise. -/
theorem fixed_volume_sign_rounding {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ) (hk : k ≤ 2 ^ n) :
    let sign := fun (A : Finset (BoolCube n)) x => if x∈A then (1:ℝ) else -1
    let J := fun A => 𝔼 x,(f x-sign A x)^2
    let opt := fun A : Finset (BoolCube n) => A.card=k ∧
      ∀ B : Finset (BoolCube n),B.card=k → J A ≤ J B
    (∀ A,J A=(𝔼 x,f x^2)+1+2*(𝔼 x,f x)-4*(∑ x∈A,f x)/(2:ℝ)^n) ∧ (∃ A,opt A) ∧
      ∀ A : Finset (BoolCube n),A.card=k → (opt A ↔ ∀ x∈A,∀ y∉A,f y ≤ f x) := by
  classical
  intro sign J opt
  have val A : J A=(𝔼 x,f x^2)+1+2*(𝔼 x,f x)-4*(∑ x∈A,f x)/(2:ℝ)^n := by
    have e x : (f x-sign A x)^2=f x^2+1+2*f x-4*(if x∈A then f x else 0) := by
      dsimp [sign]; split_ifs <;> ring
    dsimp only [J]
    simp_rw [e,expect_sub_distrib,expect_add_distrib,←mul_expect,Fintype.expect_const]
    rw [expect_eq_sum_div_two_pow (fun x => if x∈A then f x else 0),sum_ite_mem,univ_inter]; ring
  have cmp A B : J A ≤ J B ↔ (∑ x∈B,f x) ≤ ∑ x∈A,f x := by
    rw [val,val]; have h : 0<(2:ℝ)^n := by positivity
    rw [sub_le_sub_iff_left,div_le_div_iff_of_pos_right h,
      mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<4)]
  let choices := (univ : Finset (BoolCube n)).powersetCard k
  have ne : choices.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨A,ha,min⟩ := exists_min_image choices J ne
  have mem B : B∈choices ↔ B.card=k := by
      simp [choices]
  refine ⟨val,⟨A,(mem A).mp ha,fun B h => min B ((mem B).mpr h)⟩,?_⟩
  intro A size; constructor
  · intro best x hx y hy; let B := insert y (A.erase x)
    have ny : y∉A.erase x := fun h => hy (mem_of_mem_erase h)
    have card : B.card=k := by
      simp [B,ny,card_erase_of_mem hx,←size]; have := card_pos.mpr ⟨x,hx⟩; omega
    have e := (cmp A B).mp (best.2 B card); dsimp only [B] at e; rw [sum_insert ny] at e
    linarith only [e,sum_erase_add A f hx]
  · intro ranks; refine ⟨size,?_⟩; intro B bk; apply (cmp A B).mpr
    let e := Finset.equivOfCardEq (card_sdiff_comm (bk.trans size.symm) : (B \ A).card=(A \ B).card)
    have diff : (∑ y∈B \ A,f y) ≤ ∑ x∈A \ B,f x := by
      rw [←sum_attach (B \ A),←sum_attach (A \ B),attach_eq_univ,attach_eq_univ]
      calc _ ≤ ∑ y : ↥(B \ A),f (e y).val := sum_le_sum fun y _ =>
             ranks _ (mem_sdiff.mp (e y).property).1 _ (mem_sdiff.mp y.property).2
           _ = _ := e.sum_comp (fun x => f x.val)
    have l := sum_inter_add_sum_sdiff A B f; have r := sum_inter_add_sum_sdiff B A f
    rw [inter_comm B A] at r
    linarith only [l,r,diff]

end BooleanCube
