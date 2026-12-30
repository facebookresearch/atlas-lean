/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.BlockSandwich
import Mathlib.Tactic

/-! # Pointwise Bonferroni weights for a finite sieve block -/

namespace MathlibExt.NumberTheory.Brun

open Finset MetaMathlibExt.SemigroupPrimes

/-- **Truncated inclusion–exclusion product.** For a finite set $B$ of indices with real weights
$g_i$, sum $(-1)^{|T|}\prod_{i\in T}g_i$ over subsets $T\subseteq B$ of size at most $k$. -/
public noncomputable abbrev trunc {α : Type*} (B : Finset α) (k : ℕ) (g : α → ℝ) : ℝ :=
  partialProduct B k g

/-- Pulling the signs out of each product gives the signed subset expansion. -/
public theorem trunc_eq_sum {α : Type*} (B : Finset α) (k : ℕ) (g : α → ℝ) :
    trunc B k g = ∑ t ∈ B.powerset with t.card ≤ k, (-1 : ℝ) ^ t.card * ∏ p ∈ t, g p := by
  simp only [trunc, partialProduct, prod_neg]

/-- **Pointwise Bonferroni bounds in one block.** For finite sets $B,H$ and $k\ge0$, the
indicator of $B\cap H=\varnothing$ lies between the inclusion–exclusion products with hit
indicators $1_{p\in H}$ stopped at degrees $2k+1$ and $2k+2$. -/
public theorem trunc_hits_bounds {α : Type*} [DecidableEq α] (B H : Finset α) (k : ℕ) :
    trunc B (2 * k + 1) (fun p ↦ if p ∈ H then 1 else 0) ≤ (if B ∩ H = ∅ then (1 : ℝ) else 0) ∧
    (if B ∩ H = ∅ then (1 : ℝ) else 0) ≤ trunc B (2 * k + 2) (fun p ↦ if p ∈ H then 1 else 0) := by
  let x (p : α) : ℝ := if p ∈ H then 1 else 0
  have hx (p : α) (_ : p ∈ B) : x p ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : p ∈ H <;> simp [x, h]
  have hc (p : α) : 1 - x p = if p ∉ H then 1 else 0 := by
    by_cases h : p ∈ H <;> simp [x, h]
  have hd : density B x = if B ∩ H = ∅ then (1 : ℝ) else 0 := by
    simp only [density, hc, prod_boole, ← disjoint_iff_inter_eq_empty, disjoint_left]
  rw [← hd]
  constructor
  · simpa [pow_add, pow_mul] using (bonferroni B (2 * k + 1) x hx).1
  · simpa [pow_add, pow_mul] using (bonferroni B (2 * k + 2) x hx).1

end MathlibExt.NumberTheory.Brun
