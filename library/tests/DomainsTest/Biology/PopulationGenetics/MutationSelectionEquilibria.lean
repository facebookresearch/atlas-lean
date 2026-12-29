/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MutationSelectionEquilibria

/-! # Tests for mutation–selection balance with one-way mutation

Concrete parameters: `s = 1/2`, `u = 1/10` (interior haploid equilibrium `4/5`), `s = 1/4`,
`u = 1/2` (mutation stronger than selection), `s = 1` (the degenerate haploid map), and for the
recessive model `s = 1/4`, `u = 1/16` (interior equilibrium `1/2`, mutant frequency `√(1/4)`). -/

namespace DomainsTest.Biology.PopulationGenetics.MutationSelectionEquilibria

open Filter Set Topology Domains.Biology.PopulationGenetics.MutationSelectionEquilibria
open MathlibExt.Biology.PopulationGenetics.MutationSelectionBalance (diploidStep)

/-! ### Haploids -/

-- The interior equilibrium `1 - u / s = 4/5` is a fixed point for `s = 1/2`, `u = 1/10`.
example : haploidStep (1 / 2) (1 / 10) (4 / 5) = 4 / 5 := by norm_num [haploidStep]

-- One generation from `p = 1/2` moves up towards `4/5`: `p' = (9/20) / (3/4) = 3/5`.
example : haploidStep (1 / 2) (1 / 10) (1 / 2) = 3 / 5 := by norm_num [haploidStep]

-- One generation from `p = 1` moves down towards `4/5`: `p' = 9/10`.
example : haploidStep (1 / 2) (1 / 10) 1 = 9 / 10 := by norm_num [haploidStep]

-- Convergence to `4/5` from both sides, nondecreasing from below and nonincreasing from above.
example :
    (Monotone fun t => (haploidStep (1 / 2) (1 / 10))^[t] (1 / 10)) ∧
      Tendsto (fun t => (haploidStep (1 / 2) (1 / 10))^[t] (1 / 10)) atTop (𝓝 (4 / 5)) := by
  obtain ⟨-, -, -, -, -, h, -⟩ :=
    haploid_mutation_selection_balance (s := 1 / 2) (u := 1 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, h⟩ := h (by norm_num)
  obtain ⟨hmono, -, hlim⟩ := h (1 / 10) (by norm_num)
  refine ⟨hmono (by norm_num), ?_⟩
  convert hlim using 2
  norm_num

example :
    (Antitone fun t => (haploidStep (1 / 2) (1 / 10))^[t] 1) ∧
      Tendsto (fun t => (haploidStep (1 / 2) (1 / 10))^[t] 1) atTop (𝓝 (4 / 5)) := by
  obtain ⟨-, -, -, -, -, h, -⟩ :=
    haploid_mutation_selection_balance (s := 1 / 2) (u := 1 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, h⟩ := h (by norm_num)
  obtain ⟨-, hanti, hlim⟩ := h 1 (by norm_num)
  refine ⟨hanti (by norm_num), ?_⟩
  convert hlim using 2
  norm_num

-- `p = 0` is the other fixed point when `s < 1`.
example : haploidStep (1 / 2) (1 / 10) 0 = 0 := by norm_num [haploidStep]

-- Mutation stronger than selection (`s = 1/4 ≤ u = 1/2`): the frequency of `A` falls,
-- here from `1` to `1/2`, and every orbit from `[0, 1]` decreases to `0`.
example : haploidStep (1 / 4) (1 / 2) 1 = 1 / 2 := by norm_num [haploidStep]

example : Tendsto (fun t => (haploidStep (1 / 4) (1 / 2))^[t] 1) atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, -, -, h⟩ :=
    haploid_mutation_selection_balance (s := 1 / 4) (u := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ((h (by norm_num)).2.2 1 (by norm_num)).2

-- The degenerate map `s = 1`: on `(0, 1]` it is constant, equal to `1 - u`, which is `p_e`.
example (u p : ℝ) (hp : p ≠ 0) : haploidStep 1 u p = 1 - u := by
  unfold haploidStep
  have : 1 - (1 - p) * 1 = p := by ring
  rw [this, mul_div_cancel_left₀ _ hp]

-- At `s = 1`, `p = 0` the mean fitness vanishes; the formula then reads `0 / 0`, taken as `0`.
example (u : ℝ) : 1 - (1 - 0) * (1 : ℝ) = 0 ∧ haploidStep 1 u 0 = 0 := by
  norm_num [haploidStep]

/-! ### Recessive mutants -/

-- The interior equilibrium for `s = 1/4`, `u = 1/16` is `1 - √(u / s) = 1/2`.
example : 1 - √((1 / 16 : ℝ) / (1 / 4)) = 1 / 2 := by
  rw [show (1 / 16 : ℝ) / (1 / 4) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : recessiveStep (1 / 4) (1 / 16) (1 / 2) = 1 / 2 := by norm_num [recessiveStep]

-- In terms of the mutant frequency the recursion is the diploid map at heterozygote cost `0`:
-- from `p = 1/2` both give the mutant frequency `1/2` at the equilibrium.
example : 1 - recessiveStep (1 / 4) (1 / 16) (1 / 2) = diploidStep 0 (1 / 4) (1 / 16) (1 / 2) := by
  obtain ⟨-, h, -⟩ :=
    recessive_mutation_selection_balance (s := 1 / 4) (u := 1 / 16) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  convert h (1 / 2) (by norm_num) (Or.inl (by norm_num)) using 2
  norm_num

-- Mutation at least as strong as selection (`s = 1/4 ≤ u = 1/2`): only `p = 0` is fixed.
example : ∀ p ∈ Icc (0 : ℝ) 1, recessiveStep (1 / 4) (1 / 2) p = p ↔ p = 0 := by
  obtain ⟨-, -, -, -, h⟩ :=
    recessive_mutation_selection_balance (s := 1 / 4) (u := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact (h (by norm_num)).2

-- At `s = 1`, `p = 0` every newborn is `aa`: the mean fitness vanishes, and the formula then
-- reads `0 / 0`, taken as `0`.
example (u : ℝ) : 1 - (1 : ℝ) * (1 - 0) ^ 2 = 0 ∧ recessiveStep 1 u 0 = 0 := by
  norm_num [recessiveStep]

end DomainsTest.Biology.PopulationGenetics.MutationSelectionEquilibria
