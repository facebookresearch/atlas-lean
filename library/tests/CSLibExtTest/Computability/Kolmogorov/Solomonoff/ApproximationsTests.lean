/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.Solomonoff.Approximations

open Cslib.Solomonoff

open Filter Topology

example (U : Machine Bool) : ∃ c : ℕ → ℕ, Computable c ∧
    (∀ n, (c n : ℝ) / 2 ^ n ≤ prior U [false]) ∧
    Tendsto (fun n => (c n : ℝ) / 2 ^ n) atTop (𝓝 (prior U [false])) := by
  obtain ⟨count, hc, h⟩ := exists_prior_approximation U
  exact ⟨count [false], hc.comp (.const [false]) .id, h _⟩
