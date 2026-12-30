/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SemigroupPrimes.BlockSandwich

/-! # Comparing the signed subset expansion with the exact product -/

open Finset Function MetaMathlibExt.SemigroupPrimes

example {α : Type*} [DecidableEq α] {J : ℕ} (s : Fin J → Finset α) (K : ℕ)
    (hd : Pairwise (Disjoint on s)) {x : α → ℝ} {C : ℝ}
    (hx : ∀ i, ∀ a ∈ s i, x a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hc : ∀ i, ∑ a ∈ s i, x a ≤ C) :
    |(∑ t ∈ expansion s K none, ∏ a ∈ univ.biUnion t, -x a) - density (univ.biUnion s) x| ≤
      loss C * (1 / 4) ^ K * density (univ.biUnion s) x := by
  obtain ⟨hl, hu⟩ := sandwich s K hd (x := x) fun i a h =>
    ⟨(hx i a h).1, (hx i a h).2.trans (by norm_num)⟩
  rw [← blockTerm_expansion s K hd, blockTerm, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact hu.trans (model_bounds s K hd hx hc).2
