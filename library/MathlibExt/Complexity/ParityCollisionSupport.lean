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

private lemma collision {n : ℕ} {I : Type*} [Fintype I] [Nonempty I] (G : I → BoolCube n) :
    let q := 𝔼 a,𝔼 b, if G a=G b then (1:ℝ) else 0
    1 ≤ ((univ.image G).card:ℝ)*q := by
  classical
  intro q; let F := univ.image G
  let p x := 𝔼 a, if G a=x then (1:ℝ) else 0
  have mass : ∑ x ∈ F,p x=1 := by
    dsimp [p]; rw [← expect_sum_comm]; simp [F]
  have energy : ∑ x ∈ F,p x^2=q := by
    change (∑ x ∈ F,(𝔼 a,if G a=x then (1:ℝ) else 0)^2) = _
    simp only [sq,Finset.expect_mul_expect, ← expect_sum_comm]; apply expect_congr rfl; intro a _
    apply expect_congr rfl; intro b _; simp [F,mul_ite,eq_comm]
  have cs := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) p
  simpa [mass,energy,F] using cs

open Classical in
/-- **Pairwise parity bias bounds the effective support of a generator.**
Let a finite nonempty uniform seed produce an $n$-bit sign word. Select $L>0$ distinct
parity masks such that for each pair of different masks the absolute expected product of
their signs is at most $\varepsilon$, with $\varepsilon\ge0$. If $p$ is the probability
that two independent outputs coincide and $s$ is the number of distinct output words,
then $Lp\le1+(L-1)\varepsilon^2$ and $L\le s(1+(L-1)\varepsilon^2)$. Repeated outputs
count according to their actual frequencies. In particular an exactly orthogonal family
needs at least $L$ distinct outputs, even if many seeds give identical words.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 1.5 and Proposition 1.8, pp. 24–25, give uniform parity
orthogonality and coefficients; Theorem 6.30, pp. 153–154, constructs small-bias multisets.
The quantitative collision and distinct-support bounds for the specified nearly orthogonal
parity family are proved here. -/
theorem parity_collision_support {n : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (G : I → BoolCube n) (F : Finset (Finset (Fin n))) (non : F.Nonempty) (ε : ℝ) (ep : 0 ≤ ε)
    (bias : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → |𝔼 i, cubeChi n S (G i) * cubeChi n T (G i)| ≤ ε) :
    let q := 𝔼 a,𝔼 b, if G a=G b then (1:ℝ) else 0
    (F.card:ℝ)*q ≤ 1+(F.card-1:ℝ)*ε^2 ∧
      (F.card:ℝ) ≤ (univ.image G).card*(1+(F.card-1:ℝ)*ε^2) := by
  classical
  intro q; let χ S a := cubeChi n S (G a)
  let D a b := ∑ S ∈ F,χ S a*χ S b
  have lower a b : (F.card:ℝ)^2*(if G a=G b then 1 else 0) ≤ D a b^2 := by
    split_ifs with eq
    · simp [D,χ,eq]
    · simp [sq_nonneg]
  have upper S (hs : S ∈ F) : (∑ T ∈ F,(𝔼 i,χ S i*χ T i)^2) ≤ 1+((F.card:ℝ)-1)*ε^2 := by
    rw [← add_sum_erase F _ hs]; have eq i : χ S i*χ S i=1 := cubeChi_mul_self ..
    simp only [eq,Fintype.expect_const,one_pow]; apply add_le_add_right
    calc _ ≤ ∑ _T ∈ F.erase S,ε^2 := by
               apply sum_le_sum; intro T ht
               have h := bias S hs T (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm
               simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ep).mpr h
         _ = _ := by simp [card_erase_of_mem hs,Nat.cast_sub non.card_pos]
  have gram a b : D a b^2 = ∑ S ∈ F,∑ T ∈ F,(χ S a*χ T a)*(χ S b*χ T b) := by
    dsimp [D]; rw [sq,sum_mul]; simp_rw [mul_sum]; apply sum_congr rfl; intro S _
    apply sum_congr rfl; intro T _; ring
  have avg := expect_le_expect (s := univ) fun a _ =>
    expect_le_expect (s := univ) fun b _ => lower a b
  simp only [gram, ← mul_expect,expect_sum_comm, ← expect_mul, ← sq] at avg
  have ub := sum_le_sum upper
  rw [sum_const,nsmul_eq_mul] at ub
  have Fp : 0 < (F.card:ℝ) := by exact_mod_cast non.card_pos
  have bound : (F.card:ℝ)*q ≤ 1+((F.card:ℝ)-1)*ε^2 := by
    apply le_of_mul_le_mul_left _ Fp; change (F.card:ℝ)^2*q ≤ _ at avg
    nlinarith only [avg,ub]
  have lo := collision G; change 1 ≤ ((univ.image G).card:ℝ)*q at lo
  exact ⟨bound,by nlinarith only [mul_le_mul_of_nonneg_left lo Fp.le,
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (univ.image G).card)]⟩

end BooleanCube
