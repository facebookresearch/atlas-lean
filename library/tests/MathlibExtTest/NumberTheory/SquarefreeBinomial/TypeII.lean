/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.TypeII

open MathlibExt.NumberTheory.SquarefreeBinomial

open Finset

example {M U : ℕ} {Q L : ℝ} {z : ℕ → ℂ} {A : ℕ → ℝ}
    (hz : FactorCancellation (M ^ 2) (2 * M) Q z) (hn : ∀ n, ‖z n‖ ≤ 1)
    (hl : 0 ≤ L) (hl' : 1 + Real.log (2 * (↑(M ^ 2) : ℝ)) ≤ L)
    (hq : 0 < Q) (hu : 2 * Q ^ 2 ≤ U) (hs : ∀ i ≤ U, A i = 0)
    (ha : ∀ i ∈ Icc 1 (2 * M ^ 2), |A i| ≤ L) :
    ‖boxSum (M ^ 2) (Icc 1 (2 * M ^ 2)) A A z‖ ≤ 16 * L ^ 3 * (↑(M ^ 2) : ℝ) / Q :=
  typeII_bound rfl hz hn hl hl' hq hu ha ha (fun i hi => ⟨hs i hi, hs i hi⟩)
