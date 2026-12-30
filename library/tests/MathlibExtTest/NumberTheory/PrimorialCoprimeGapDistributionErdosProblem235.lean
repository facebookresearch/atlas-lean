/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimorialCoprimeGapDistributionErdosProblem235
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Nth

/-!
# Tests for the gaps between reduced residues of primorials

The definitions are evaluated at `k = 0`, where there are no residues, and at `k = 3`, where
`N₃ = 30`. The limit law is evaluated at `c = 0` and at its median `c = log 2`, and any limit
function in the statement of Erdős Problem 235 is shown to equal `1 - exp (-c)` on `[0, ∞)`.
-/

namespace MathlibExtTest.NumberTheory.PrimorialCoprimeGapDistributionErdosProblem235

open Filter Topology
open MathlibExt.NumberTheory.PrimorialCoprimeGapDistributionErdosProblem235Wanted

private theorem coprimeResidues_thirty :
    coprimeResidues 30 = [1, 7, 11, 13, 17, 19, 23, 29] := by
  have h : (Finset.Ico 1 30).filter (fun a => Nat.Coprime a 30) =
      {1, 7, 11, 13, 17, 19, 23, 29} := by decide
  rw [coprimeResidues, h]
  exact (Finset.sortedLT_sort _).eq_of_mem_iff (by decide) fun a => by simp

private theorem coprimeGaps_thirty : coprimeGaps 30 = [6, 4, 2, 4, 2, 4, 6] := by
  simp [coprimeGaps, coprimeResidues_thirty]

private theorem firstPrimesProduct_three : firstPrimesProduct 3 = 30 := by
  simp [firstPrimesProduct, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

/-- At `k = 0` there are no residues below `N₀ = 1`, and the proportion is `0`. -/
example (c : ℝ) : gapProportion 0 c = 0 := by
  simp [gapProportion, firstPrimesProduct, coprimeGaps, coprimeResidues]

/-- At `c = 16 / 15` the bound `c N₃ / φ(N₃)` is `4`, attained by three gaps, which count. -/
example : gapProportion 3 (16 / 15) = 5 / 8 := by
  have h : Nat.totient 30 = 8 := by decide
  norm_num [gapProportion, firstPrimesProduct_three, coprimeGaps_thirty, h]

example : Tendsto (fun k => gapProportion k 0) atTop (𝓝 0) := by
  simpa using tendsto_gapProportion le_rfl

example : Tendsto (fun k => gapProportion k (Real.log 2)) atTop (𝓝 (1 / 2)) := by
  convert tendsto_gapProportion (Real.log_nonneg one_le_two) using 2
  rw [Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- The statement of Erdős Problem 235, with its definition unfolded. -/
example : ∃ F : ℝ → ℝ, ContinuousOn F (Set.Ici 0) ∧
    ∀ c : ℝ, 0 ≤ c → Tendsto (fun k => gapProportion k c) atTop (𝓝 (F c)) :=
  primorialCoprimeGapDistributionContinuous_holds

/-- The limit function is determined on `[0, ∞)`. -/
example (F : ℝ → ℝ) (hF : ∀ c : ℝ, 0 ≤ c → Tendsto (fun k => gapProportion k c) atTop (𝓝 (F c)))
    {c : ℝ} (hc : 0 ≤ c) : F c = 1 - Real.exp (-c) :=
  tendsto_nhds_unique (hF c hc) (tendsto_gapProportion hc)

end MathlibExtTest.NumberTheory.PrimorialCoprimeGapDistributionErdosProblem235
