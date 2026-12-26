/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
public import MathlibExt.Probability.RandomWalkTailMeasurability
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Order statistics and adjacent gaps of a finite walk

Sort the time indices, not the set of distinct positions: returning to an earlier value must
not remove a rank. The construction uses no stochastic assumptions about the increments.
-/

set_option autoImplicit false

public section

open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

namespace WantedExt.Probability.RandomWalkOrderStatistics

-- `hn` is kept to match the frozen `def_wanted` signature.
set_option linter.unusedVariables false in
/-- **Order statistics and gaps of a one-dimensional random walk.** For an `n`-step real
walk with `n ≥ 1`, the first component is the descending tuple of all `n + 1` positions,
including the initial zero and retaining multiplicities. Its first entry is the global
maximum and its second entry is the second-largest position. The second component records
the nonnegative differences between consecutive descending statistics.

These are pointwise definitions with no distributional assumptions. Schehr and Majumdar define the
ranked positions and successive gaps for continuous symmetric jumps; Majumdar, Mounaix and Schehr
study the first gap. Here equal positions are retained and no jump law is required. Lean increment
`X i` is the page's `X_{i+1}`, statistic rank `k` is the page's rank `k + 1`, and gap rank `k` is
the page's `d_{k+1,n}`.

Sources: G. Schehr and S. N. Majumdar, *Universal order statistics of random walks*,
Phys. Rev. Lett. 108 (2012), 040601, https://doi.org/10.1103/PhysRevLett.108.040601;
S. N. Majumdar, P. Mounaix, and G. Schehr, *Exact statistics of the gap and time interval
between the first two maxima of random walks and Lévy flights*, Phys. Rev. Lett. 111 (2013),
070601, https://doi.org/10.1103/PhysRevLett.111.070601. -/
@[nolint unusedArguments]
noncomputable def randomWalkOrderStatisticsAndGaps {Ω : Type*} (X : ℕ → Ω → ℝ)
    (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    {data : (Fin (n + 1) → ℝ) × (Fin n → ℝ) //
      randomWalkPartialSum X 0 ω = 0 ∧
      (List.ofFn data.1).Perm
        (List.ofFn (fun j : Fin (n + 1) => randomWalkPartialSum X j ω)) ∧
      Antitone data.1 ∧
      IsGreatest (Set.range (fun j : Fin (n + 1) => randomWalkPartialSum X j ω))
        (data.1 0) ∧
      ∀ k : Fin n,
        data.2 k = data.1 k.castSucc - data.1 k.succ ∧
        0 ≤ data.2 k} := by
  let position (j : Fin (n + 1)) := randomWalkPartialSum X j ω
  let σ := Tuple.sortDesc position
  let rank := position ∘ σ
  have ordered : Antitone rank := Tuple.antitone_sortDesc position
  refine ⟨(rank, fun k ↦ rank k.castSucc - rank k.succ), ?_, σ.ofFn_comp_perm position,
    ordered, ?_, fun k ↦ ⟨rfl, sub_nonneg.mpr (ordered k.castSucc_le_succ)⟩⟩
  · simp [randomWalkPartialSum]
  · refine ⟨⟨σ 0, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨k, rfl⟩ := σ.surjective j
    exact ordered (Fin.zero_le k)

end WantedExt.Probability.RandomWalkOrderStatistics
