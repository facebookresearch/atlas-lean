/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.ErdosProblem1028LinearLowerBoundHolds
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Growth of the imbalance bound in Erdős Problem 1028

Derives that `H` tends to infinity from the eventual linear lower bound.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028.
-/

namespace MathlibExtTest.Combinatorics.ErdosProblem1028LinearLowerBoundHolds

open Filter MathlibExt.Combinatorics.ErdosProblem1028Wanted

private theorem tendsto_H : Tendsto H atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [linearLowerBound_holds, eventually_ge_atTop (4 * k)] with n hn hnk
  have hnk' : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk
  have hk : (k : ℝ) ≤ (H n : ℝ) := by linarith
  exact_mod_cast hk

end MathlibExtTest.Combinatorics.ErdosProblem1028LinearLowerBoundHolds
