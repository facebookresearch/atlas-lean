/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Sieve.ShortIntervalCutoff

open MetaMathlibExt.Buchstab

-- Both closed polygons include their common boundary.
example : (23 / 80 : ℝ) ≤ 3 / 10 ∧ (3 / 10 : ℝ) ≤ 1 / 3 ∧
    (3 / 10 : ℝ) ≤ 7 / 20 ∧ (7 / 20 : ℝ) ≤ 1 - 2 * (3 / 10) := by
  apply three_prime_region_iff.mp
  left
  norm_num [min_def]

-- A positive shift of the analytic exponent leaves the final interval length unchanged.
example : (∫ b in ((3 * (524999 / 1000000 : ℝ) - 1) / 2 - 2 * (1 / 1000000))..(1 / 3 : ℝ),
    ∫ a in b..(1 - 2 * b), 1 / (a * b * (1 - a - b))) < 864 / 10000 :=
  three_prime_loss_with_slack (θ := 524999 / 1000000) (ε := 1 / 1000000)
    (by norm_num) (by norm_num) (by norm_num)

example : (∫ b in (23 / 80 : ℝ)..(1 / 3 : ℝ),
    ∫ a in b..(1 - 2 * b), 1 / (a * b * (1 - a - b))) < 864 / 10000 :=
  three_prime_loss_lt (by norm_num) (by norm_num)

-- An exponent accepted by the larger coefficient need not pass the one-fifth bound.
example : let θ : ℝ := 21 / 40
          let u : ℝ := 19 / 40
          let β : ℝ := 33 / 100
          β ≤ min ((3 * θ + 1 - 4 * u) / 2) ((3 + θ - 4 * u) / 2) ∧
          ¬ β ≤ min ((3 * θ + 1 - 4 * u) / 2) ((3 + θ - 4 * u) / 5) := by
  norm_num [min_def]

-- In region D the original grouping can be too large while the complement works.
example : 1 / 2 < (2 / 5 : ℝ) + 11 / 100 ∧
    (1 - (2 / 5 : ℝ) - 13 / 100 - 11 / 100) + 13 / 100 < 1 / 2 := by
  have h := region_D_grouping (a := 2 / 5) (b := 13 / 100) (d := 11 / 100)
    (by norm_num) (by norm_num) (by norm_num [max_def]) (by norm_num)
  exact ⟨by norm_num, h.2.2.resolve_left (by norm_num)⟩
