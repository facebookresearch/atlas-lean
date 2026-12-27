/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Complexity.SmallBias

open Finset
open scoped BigOperators

open Matrix
open scoped Matrix

open scoped Classical in
/-- **Column-sum criterion for bounded independence.** For a binary matrix $H$ and a uniformly
sampled word in its row span, every nonempty parity on at most $k$ coordinates is unbiased if
and only if every nonempty sum of at most $k$ columns of $H$ is nonzero. Unbiased means that
the signs of even and odd parity have mean zero, the parity characterization of $k$-wise
independence.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.1, Definitions 6.11 and 6.15, pp. 146–147; §6.3, Proposition 6.31, p.
154. -/
theorem rowSpan_uniform_parity_iff {m n k : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    let A := LinearMap.range H.vecMulLinear
    (∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k →
      (𝔼 z : A, if (∑ j ∈ S, z.val j) = 0 then (1 : ℝ) else -1) = 0) ↔
    ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k → (∑ j ∈ S, H.col j) ≠ 0 := by
  classical
  intro A
  have pull (y : Fin m → ZMod 2) (S : Finset (Fin n)) :
      ∑ j ∈ S, (y ᵥ* H) j = y ⬝ᵥ ∑ j ∈ S, H.col j := by rw [dotProduct_sum]; rfl
  constructor
  · intro h S hS hk vanish
    have allEven (z : A) : (∑ j ∈ S, z.val j) = 0 := by
      obtain ⟨y, hy⟩ := z.property
      rw [← hy, vecMulLinear_apply, pull, vanish, dotProduct_zero]
    have hz := h S hS hk
    simp [allEven] at hz
  · intro h S hS hk
    obtain ⟨i, hi⟩ : ∃ i, (∑ j ∈ S, H.col j) i ≠ 0 := by
      by_contra! allZero
      exact h S hS hk (funext allZero)
    let t : A := ⟨(Pi.single i (1 : ZMod 2)) ᵥ* H, ⟨_, rfl⟩⟩
    have ht : (∑ j ∈ S, t.val j) = 1 := by
      change (∑ j ∈ S, ((Pi.single i (1 : ZMod 2)) ᵥ* H) j) = 1
      rw [pull, single_dotProduct, one_mul]
      exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hi
    let g (z : A) : ℝ := if (∑ j ∈ S, z.val j) = 0 then 1 else -1
    have flip (z : A) : g (z + t) = -g z := by
      change (if (∑ j ∈ S, (z.val j + t.val j)) = 0 then (1 : ℝ) else -1) = -g z
      rw [sum_add_distrib, ht]
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (∑ j ∈ S, z.val j) with e | e <;>
        simp [g, e, show (1 + 1 : ZMod 2) = 0 by decide]
    have cancel := Fintype.expect_equiv (Equiv.addRight t) (fun z => -g z) g
      (fun z => (flip z).symm)
    rw [expect_neg_distrib] at cancel
    change (𝔼 z, g z) = 0
    linarith

end MathlibExt.Complexity.SmallBias
