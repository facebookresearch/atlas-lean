/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.GraphLimitsExistsSubseqTendstoCutDistance

namespace MathlibExtTest.Combinatorics.SimpleGraph.GraphLimitsExistsSubseqTendstoCutDistance

open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)
open Filter Topology

/-- A constant kernel with value in `[0, 1]` is a graphon. -/
private lemma isGraphon_const {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IsGraphon fun _ _ : ℝ => c :=
  ⟨measurable_const, fun _ _ => rfl, fun _ _ => hc⟩

/-- The product kernel `(x, y) ↦ x y`, with both coordinates clamped to `[0, 1]`. -/
private noncomputable def prodKernel (x y : ℝ) : ℝ := max 0 (min 1 x) * max 0 (min 1 y)

private lemma isGraphon_prodKernel : IsGraphon prodKernel := by
  have hc : Continuous fun p : ℝ × ℝ => prodKernel p.1 p.2 := by
    unfold prodKernel
    fun_prop
  refine ⟨hc.measurable, fun x y => mul_comm _ _, fun x y => ⟨?_, ?_⟩⟩
  · exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
  · have hx : max 0 (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hy : max 0 (min 1 y) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    calc prodKernel x y ≤ 1 * 1 := mul_le_mul hx hy (le_max_left _ _) zero_le_one
      _ = 1 := one_mul 1

-- The constant graphons `1 / (n + 2)`: along indices tending to infinity, they come within every
-- `ε > 0` of a single graphon with values in `[0, 1]`.
example : ∃ φ : ℕ → ℕ, (∀ n, n ≤ φ n) ∧ ∃ W' : ℝ → ℝ → ℝ, (∀ x y, W' x y ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, cutDistance (fun _ _ => 1 / ((φ n : ℝ) + 2)) W' < ε := by
  have h : ∀ n : ℕ, IsGraphon fun _ _ : ℝ => 1 / ((n : ℝ) + 2) := fun n => by
    refine isGraphon_const ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨φ, hφ, W', hW', hlim⟩ :=
    exists_subseq_tendsto_cutDistance (fun n _ _ => 1 / ((n : ℝ) + 2)) h
  exact ⟨φ, hφ.id_le, W', hW'.2.2, fun ε hε => hlim.eventually (eventually_lt_nhds hε)⟩

-- An alternating sequence of the product graphon and the constant graphon `1 / 2` has a
-- subsequence converging in the cut distance to a symmetric graphon.
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W' : ℝ → ℝ → ℝ, (∀ x y, W' x y = W' y x) ∧
    Tendsto (fun n => cutDistance (if Even (φ n) then prodKernel else fun _ _ => 1 / 2) W')
      atTop (𝓝 0) := by
  have h : ∀ n : ℕ, IsGraphon (if Even n then prodKernel else fun _ _ => 1 / 2) := fun n => by
    by_cases hn : Even n
    · simpa only [hn, ↓reduceIte] using isGraphon_prodKernel
    · simpa only [hn, ↓reduceIte] using isGraphon_const (c := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨φ, hφ, W', hW', hlim⟩ := exists_subseq_tendsto_cutDistance _ h
  exact ⟨φ, hφ, W', hW'.2.1, hlim⟩

-- Every sequence of graphons has, for each `ε > 0`, two distinct terms that are both within `ε`
-- of a common graphon in the cut distance.
example (W : ℕ → ℝ → ℝ → ℝ) (hW : ∀ n, IsGraphon (W n)) :
    ∃ W' : ℝ → ℝ → ℝ, IsGraphon W' ∧ ∀ ε > 0, ∃ m n, m < n ∧
      cutDistance (W m) W' < ε ∧ cutDistance (W n) W' < ε := by
  obtain ⟨φ, hφ, W', hW', hlim⟩ := exists_subseq_tendsto_cutDistance W hW
  refine ⟨W', hW', fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hε))
  exact ⟨φ M, φ (M + 1), hφ (Nat.lt_succ_self M), hM M le_rfl, hM (M + 1) (Nat.le_succ M)⟩

end MathlibExtTest.Combinatorics.SimpleGraph.GraphLimitsExistsSubseqTendstoCutDistance
