/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1028LowerBoundMatchHolds
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Tests for the matching lower bound for Erdős Problem 1028

The matching lower bound implies that `H` tends to infinity. The tests obtain an
imbalance bound of at least `100` eventually and exclude every constant upper bound.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/

namespace MathlibExtTest.Combinatorics.ErdosProblem1028LowerBoundMatchHolds

open Filter MathlibExt.Combinatorics.ErdosProblem1028Wanted

private lemma growth : Tendsto (fun n : ℕ => (H n : ℝ)) atTop atTop := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop
  have h := lowerBoundMatch_holds.trans_tendsto_norm_atTop (by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hp)
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using h

example : ∀ᶠ n : ℕ in atTop, 100 ≤ H n := by
  filter_upwards [growth.eventually_ge_atTop (100 : ℝ)] with n hn
  exact_mod_cast hn

example : ¬∃ B : ℕ, ∀ n : ℕ, H n ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := (growth.eventually_ge_atTop ((B + 1 : ℕ) : ℝ)).exists
  have h : B + 1 ≤ H n := by exact_mod_cast hn
  have := hB n
  omega

end MathlibExtTest.Combinatorics.ErdosProblem1028LowerBoundMatchHolds
