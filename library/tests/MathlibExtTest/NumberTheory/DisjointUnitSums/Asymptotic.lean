/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DisjointUnitSums.Asymptotic

/-! # Attainment, the harmonic upper bound, and the limit for the maximum -/

open MathlibExt.NumberTheory.DisjointUnitSums
open MathlibExt.NumberTheory.DisjointUnitSumsCountErdosProblem296Wanted
open Filter Topology

example (N : ℕ) : HasDisjointUnitSums N (maxDisjointUnitSums N) ∧
    (maxDisjointUnitSums N : ℝ) ≤ 1 + Real.log N :=
  ⟨maximum_feasible N,
    (count_le_harmonic (maximum_feasible N)).trans (harmonic_le_one_add_log N)⟩

example : Tendsto (fun N : ℕ => (maxDisjointUnitSums N : ℝ) / Real.log N) atTop (𝓝 1) :=
  maxDisjointUnitSumsAsymptotic_holds
