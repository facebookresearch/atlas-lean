/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Support projection in the ER-SpUD objective

The part of a vector supported on the constraint's nonzero coordinates can affect only
columns meeting those coordinates.
-/

@[expose] public section

namespace Cslib.MachineLearning.MatrixFactorization.ERSpUD

open Finset Matrix

open Classical in
/-- **Deterministic support-projection bound for the ER-SpUD objective.**
Let $n,p$ be positive integers, $X$ a real $n$ by $p$ matrix, and $b,z$ real vectors of
length $n$ with $b^T z=1$. Let $J=\{i\mid b_i\ne0\}$ and let $S$ consist of the
columns of $X$ with a nonzero entry in some row in $J$. Keep the entries of $z$ on $J$
and set the others to zero to obtain $z_0$. Put $z_1=z-z_0$. Then

$$
\|z^T X\|_1 \ge \|z_0^T X\|_1 + \|z_1^T X\|_1 - 2\|z_1^T X_S\|_1.
$$

Each norm sums the absolute values of the entries. The last sum runs over the columns
in $S$ and is zero when $S$ is empty. Positivity of the dimensions and the constraint
$b^T z=1$ specify the optimization problem. The inequality itself does not need them.

Source: D. A. Spielman, H. Wang, and J. Wright, “Exact Recovery of Sparsely-Used Dictionaries,”
Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23,
published proceedings version, Section 7, equation (6), p. 37.9.
https://proceedings.mlr.press/v23/spielman12.html (not read; unverified). -/
lemma support_projection_bound {n p : ℕ} (_hn : 0 < n) (_hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) (b z : Fin n → ℝ) (_hb : b ⬝ᵥ z = 1) :
    let J := Function.support b
    let S := univ.filter fun j => ∃ i ∈ J, X i j ≠ 0
    let z₀ := J.indicator z
    let z₁ := z - z₀
    (∑ j, |(z ᵥ* X) j|) ≥ (∑ j, |(z₀ ᵥ* X) j|) + (∑ j, |(z₁ ᵥ* X) j|) -
      2 * (∑ j ∈ S, |(z₁ ᵥ* X) j|) := by
  intro J S z₀ z₁
  have hzero (j : Fin p) (hj : j ∉ S) : (z₀ ᵥ* X) j = 0 := by
    rw [vecMul_apply_eq_sum]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ J
    · have hx : X i j = 0 := by
        by_contra h
        exact hj (mem_filter.mpr ⟨mem_univ _, i, hi, h⟩)
      rw [hx, mul_zero]
    · rw [show z₀ i = 0 from Set.indicator_of_notMem hi z, zero_mul]
  have hsplit : z₀ ᵥ* X + z₁ ᵥ* X = z ᵥ* X := by
    rw [← add_vecMul, show z₀ + z₁ = z from add_sub_cancel ..]
  rw [← sum_ite_mem_eq S, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← hsplit, Pi.add_apply]
  split
  · rw [two_mul, ← sub_sub, add_sub_cancel_right]
    exact abs_sub_abs_le_abs_add _ _
  · rename_i hj
    simp [hzero j hj]

end Cslib.MachineLearning.MatrixFactorization.ERSpUD
