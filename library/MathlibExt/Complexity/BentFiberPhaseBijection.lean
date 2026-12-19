/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A parity on each fiber gives a bent table exactly when its frequency labels are bijective.**
Let $L$ assign a coordinate subset to each point of the $n$-cube and let $g$ be a function on
the cube with $|g(y)|=1$ for every $y$. For coordinate subsets $A,B$ let
$H(A,B)=\mathbb E_y\,\mathbb E_x\,g(y)\chi_{L(y)}(x)\chi_A(x)\chi_B(y)$, the product Walsh
coefficient of the table $g(y)\chi_{L(y)}(x)$, with $x,y$ independent uniform sign vectors and
$\chi_B$ the product of the signs in $B$. Then
$H(A,B)=2^{-n}\sum_{y:L(y)=A}g(y)\chi_B(y)$ for all $A,B$; $|H(A,B)|=2^{-n}$ for all $A,B$
exactly when $L$ is bijective; and if $y$ is the only point with label $L(y)$, then
$H(L(y),B)=2^{-n}g(y)\chi_B(y)$ for every $B$, whatever the other fibres are.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.18, p. 165, asks for bentness after permuting the second
input of the binary inner-product sign and twisting by a sign on that input. The exact
coefficient at the inverse label, and the converse for an arbitrary frequency labeling, are
proved here. -/
theorem bent_fiber_phase_bijection {n : ℕ} (L : BoolCube n → Finset (Fin n)) (g : BoolCube n → ℝ)
    (hg : ∀ y, |g y| = 1) :
    let H := fun (A B : Finset (Fin n)) => 𝔼 y,𝔼 x : BoolCube n,
      g y*cubeChi n (L y) x*(cubeChi n A x*cubeChi n B y)
    (∀ A B,H A B=(∑ y with L y=A,g y*cubeChi n B y)/(2:ℝ)^n) ∧
      ((∀ A B,|H A B|=1/(2:ℝ)^n) ↔ Function.Bijective L) ∧
      ∀ y,(∀ z,L z=L y → z=y) → ∀ B,H (L y) B=g y*cubeChi n B y/(2:ℝ)^n := by
  classical
  intro H
  have formula A B : H A B=(∑ y with L y=A,g y*cubeChi n B y)/(2:ℝ)^n := by
    have row y : (𝔼 x : BoolCube n,g y*cubeChi n (L y) x*(cubeChi n A x*cubeChi n B y))=
        if L y=A then g y*cubeChi n B y else 0 := by
      have e x : g y*cubeChi n (L y) x*(cubeChi n A x*cubeChi n B y)=
          (g y*cubeChi n B y)*(cubeChi n (L y) x*cubeChi n A x) := by ring
      simp_rw [e,←mul_expect,←boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi]
      split_ifs <;> ring
    dsimp only [H]; simp_rw [row]; rw [expect_eq_sum_div_two_pow,sum_filter]
  have atY y (single : ∀ z,L z=L y → z=y) B : H (L y) B=g y*cubeChi n B y/(2:ℝ)^n := by
    rw [formula]; congr 1; apply sum_eq_single y
    · intro z hz ne; exact False.elim (ne (single z (mem_filter.mp hz).2))
    · simp
  refine ⟨formula,⟨?_,?_⟩,atY⟩
  · intro flat; apply (Fintype.bijective_iff_surjective_and_card L).mpr; refine ⟨?_,by simp⟩
    intro A; by_contra! empty; have e := flat A ∅; rw [formula] at e
    have z : (univ.filter fun y => L y=A)=∅ := filter_eq_empty_iff.mpr (fun y _ => empty y)
    rw [z,sum_empty,zero_div,abs_zero] at e; exact (by positivity : (1:ℝ)/(2:ℝ)^n ≠ 0) e.symm
  · rintro ⟨inj,surj⟩ A B; obtain ⟨y,rfl⟩ := surj A
    rw [atY y (fun z h => inj h),abs_div,abs_mul,hg]
    rcases cubeChi_eq_one_or_neg_one B y with h|h <;> simp [h]

end BooleanCube
