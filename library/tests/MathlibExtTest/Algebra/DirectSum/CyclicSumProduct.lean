/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DirectSum.CyclicSumProduct

/-! # Tests for finite-support and unrestricted sequences -/

open scoped DirectSum

/-- There is no injection of all binary sequences into the direct sum. -/
example (g : (ℕ → ZMod 2) → (⨁ _ : ℕ, ZMod 2)) : ¬ Function.Injective g := by
  have h := SumProduct.distinguish 2
  have := h.1
  exact fun hg => h.2.1 hg.countable

/-- The constant sequence of ones in the product cannot be a direct-sum element. -/
example (f : ⨁ _ : ℕ, ZMod 3) : ¬ ∀ n, f n = 1 := by
  intro h
  have hf := (SumProduct.distinguish 3).2.2 f
  exact Set.infinite_univ (α := ℕ) (by simpa [h] using hf)

/-- Every finitely supported sequence occurs, without a fixed bound on its support. -/
example {p : ℕ} (g : ℕ → ZMod p) (hg : {n | g n ≠ 0}.Finite) :
    ∃ f : (⨁ _ : ℕ, ZMod p), ∀ n, f n = g n := by
  refine ⟨DirectSum.mk (fun _ : ℕ => ZMod p) hg.toFinset (fun i => g i), fun n => ?_⟩
  by_cases hn : n ∈ hg.toFinset
  · exact DirectSum.mk_apply_of_mem hn
  · rw [DirectSum.mk_apply_of_notMem hn]
    exact Eq.symm (by simpa using hn)

/-- The finite set in the encoding records precisely the nonzero positions. -/
example (f : ⨁ _ : ℕ, ZMod 2) (n : ℕ) :
    n ∈ (DFinsupp.sigmaFinsetFunEquiv f).1 ↔ f n ≠ 0 :=
  DFinsupp.mem_support_iff
