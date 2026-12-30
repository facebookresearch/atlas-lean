/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.LogDecomposition

open Finset Real MathlibExt.NumberTheory.PrimeClosure
open scoped FourierTransform

example {N : ℕ} (hn : 0 < N) {Y : ℝ} (hy : 0 ≤ Y)
    {W : Finset (ℕ × ℕ)} (h : Covers W N N Y) (θ : ℝ) {E : ℝ}
    (he : ∀ m ≤ N, ‖∑ n ∈ rough m Y, (𝐞 (θ * n) : ℂ)‖ ≤ E) :
    ‖primeSum N θ‖ ≤
      log 4 * Y + (Chebyshev.psi N - Chebyshev.theta N) + 2 * log N * E + ‖pairSum W θ‖ := by
  simpa using prime_decomposition hn le_rfl hy h θ he

example {Y : ℝ} {p N : ℕ} (hp : p.Prime) (hn : p ≤ N) :
    p ∈ rough N Y ↔ ⌊Y⌋₊ < p := by
  simp [mem_rough, hp.isRough_iff, hn]
