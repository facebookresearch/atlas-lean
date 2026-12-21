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
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Sparse BLR offsets need an affine soundness conclusion.**
Choose any set $A$ of second probes in the $n$-bit sign cube and let $d$ be its relative
size. There is a sign table at uniform distance exactly $d$ from the constant $-1$ such
that, for *every* offset $y$ in $A$, the three-probe linearity test with uniform first
probe $x$ rejects with probability at most $2d$. This test compares $f(x)f(y)$ with
$f(xy)$, with coordinatewise multiplication. Nevertheless the table has distance at
least $1/2-d$ from every unsigned parity, including the empty parity. The rejection bound
also holds when the offset is drawn using a uniform seed in any nonempty finite seed space
and an arbitrary map into $A$, independently of $x$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, The discussion preceding Theorem 6.44, p. 159, gives a sparse-offset example
explaining the need for affine rather than linear soundness. The per-offset finite rejection
and distance estimates for arbitrary prescribed supports and seed laws are proved here. -/
theorem sparse_offset_blr_obstruction {n : ℕ} (A : Finset (BoolCube n)) :
    let d : ℝ := A.card / (2:ℝ)^n
    ∃ f : BoolCube n → ℝ, (∀ x, f x = 1 ∨ f x = -1) ∧ boolDist f (fun _ => -1) = d ∧
      (∀ S : Finset (Fin n), 1/2-d ≤ boolDist f (cubeChi n S)) ∧
      (∀ y ∈ A, (𝔼 x, if f x * f y = f (cubeMul x y) then (0:ℝ) else 1) ≤ 2*d) ∧
      ∀ {R : Type} [Fintype R] [Nonempty R] (m : R → BoolCube n) (_ : ∀ r, m r ∈ A),
        (𝔼 r, 𝔼 x, if f x * f (m r) = f (cubeMul x (m r)) then (0:ℝ) else 1) ≤ 2*d := by
  classical
  intro d; let mark (x : BoolCube n) : ℝ := if x ∈ A then 1 else 0
  let f (x : BoolCube n) : ℝ := if x ∈ A then 1 else -1
  have den : (𝔼 x, mark x) = d := by rw [expect_eq_sum_div_two_pow]; simp [d,mark]
  have sign x : f x = 1 ∨ f x = -1 := by dsimp [f]; split <;> simp
  have one y (hy : y ∈ A) : (𝔼 x, if f x*f y = f (cubeMul x y) then (0:ℝ) else 1) ≤ 2*d := by
    have pt x : (if f x*f y = f (cubeMul x y) then (0:ℝ) else 1) ≤ mark x + mark (cubeMul x y) := by
      by_cases h : x ∈ A <;> by_cases j : cubeMul x y ∈ A <;> norm_num [f,mark,hy,h,j]
    have h := expect_le_expect (s := univ) fun x _ => pt x
    rw [expect_add_distrib,expect_comp_cubeMul,den] at h; linarith
  refine ⟨f,sign,?_,?_,one,?_⟩
  · rw [← den]; apply expect_congr rfl; intro x _; by_cases h : x ∈ A <;> norm_num [f,mark,h]
  · intro S
    have step x : (if (-1:ℝ) ≠ cubeChi n S x then 1 else 0) ≤
        (if f x ≠ cubeChi n S x then (1:ℝ) else 0) + mark x := by
      by_cases h : x ∈ A <;> rcases cubeChi_eq_one_or_neg_one S x with e|e <;> norm_num [f,mark,h,e]
    have le := expect_le_expect (s := univ) fun x _ => step x
    rw [expect_add_distrib,den] at le
    change boolDist (fun _ => -1) (cubeChi n S) ≤ boolDist f (cubeChi n S) + d at le
    rw [boolDist_cubeChi_eq (fun _ => Or.inr rfl),boolFourierCoeff_const] at le
    split at le <;> linarith
  · intro R _ _ m valid; exact expect_le univ_nonempty fun r _ => one (m r) (valid r)

end BooleanCube
