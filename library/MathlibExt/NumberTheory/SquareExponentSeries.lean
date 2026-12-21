/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.NumberTheory.Real.IrrationalOfIntLinearForms
import Mathlib.Tactic.LinearCombination

/-!
# Irrationality of square-exponent reciprocal power series

## References

* C. Elsner and Y. Tachiya, [*Algebraic independence results for values of Jacobi theta-constants*](https://arxiv.org/pdf/1609.03660v1#page=2),
  §1, p. 2, definition of the third theta-constant and Theorem A.
-/

open Finset Filter
open scoped Topology

/-- **Irrationality of the square-exponent series.** For each integer $b\ge2$, the real number
$\sum_{n\ge1}b^{-n^2}$ is irrational.

Source: C. Elsner and Y. Tachiya, [*Algebraic independence results for values of Jacobi theta-constants*](https://arxiv.org/pdf/1609.03660v1#page=2),
§1, p. 2, definition of $\theta_3$ and Theorem A. The case $q=1/b$ gives the stronger
transcendence of $1+2\sum_{n\ge1}b^{-n^2}$; only irrationality is proved here. -/
public theorem irrational_tsum_inv_pow_square {b : ℕ} (hb : 2 ≤ b) :
    Irrational (∑' j : ℕ, (1 : ℝ) / (b : ℝ) ^ ((j + 1) ^ 2)) := by
  let t := (b : ℝ)⁻¹
  let a (j : ℕ) := (j + 1) ^ 2
  let f (j : ℕ) := t ^ a j
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have ht₀ : 0 < t := inv_pos.mpr (zero_lt_one.trans hb')
  have ht : t < 1 := inv_lt_one_of_one_lt₀ hb'
  have hgeo := summable_geometric_of_lt_one ht₀.le ht
  have hs : Summable f := hgeo.comp_injective (i := a) (by
    intro i j he; dsimp [a] at he; nlinarith)
  let Q (n : ℕ) : ℤ := (b : ℤ) ^ a n
  let P (n : ℕ) : ℤ := ∑ i ∈ range (n + 1), (b : ℤ) ^ (a n - a i)
  suffices Irrational (∑' j, f j) by simpa only [f, t, a, inv_pow, one_div] using this
  have hsum (n : ℕ) : (Q n : ℝ) * (∑ i ∈ range (n + 1), f i) = P n := by
    dsimp only [Q, P]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hle : a i ≤ a n := Nat.pow_le_pow_left (by have := mem_range.mp hi; omega) _
    rw [pow_sub₀ _ (zero_lt_one.trans hb').ne' hle]
    simp [f, t, inv_pow]
  have err (n : ℕ) : (Q n : ℝ) * (∑' j, f j) - P n =
      ∑' j : ℕ, (Q n : ℝ) * f (j + (n + 1)) := by
    rw [tsum_mul_left, ← hsum n]
    linear_combination -(Q n : ℝ) * (hs.sum_add_tsum_nat_add (n + 1))
  have qpos (n : ℕ) : (0 : ℝ) < Q n := by dsimp [Q]; positivity
  have Hpos (n : ℕ) : 0 < (Q n : ℝ) * (∑' j, f j) - P n := by
    rw [err, tsum_mul_left]
    exact mul_pos (qpos n) (((summable_nat_add_iff _).mpr hs).tsum_pos
      (fun _ ↦ (pow_pos ht₀ _).le) 0 (pow_pos ht₀ _))
  apply irrational_of_tendsto_int_linear_forms (q := Q) (p := P)
  · have Hle (n : ℕ) : (Q n : ℝ) * (∑' j, f j) - P n ≤ t ^ n * (1 - t)⁻¹ := by
      rw [err, ← tsum_geometric_of_lt_one ht₀.le ht, ← tsum_mul_left]
      apply Summable.tsum_le_tsum _ (((summable_nat_add_iff _).mpr hs).mul_left _) (hgeo.mul_left _)
      intro j
      have he : n + j ≤ a (j + (n + 1)) - a n := by
        have : a n + (n + j) ≤ a (j + (n + 1)) := by dsimp [a]; nlinarith
        omega
      have he' : a n ≤ a (j + (n + 1)) := Nat.pow_le_pow_left (by omega) _
      have heq : (Q n : ℝ) * f (j + (n + 1)) = t ^ (a (j + (n + 1)) - a n) := by
        rw [pow_sub₀ t ht₀.ne' he']; simp [Q, f, t, inv_pow, mul_comm]
      rw [heq, ← pow_add]
      exact pow_le_pow_of_le_one ht₀.le ht.le he
    simp_rw [abs_of_pos (Hpos _)]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n ↦ (Hpos n).le) Hle
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht₀.le ht).mul_const (1 - t)⁻¹
  · exact fun n ↦ (Hpos n).ne'
