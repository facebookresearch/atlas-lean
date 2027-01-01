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

public section

open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

namespace WantedExt.Probability.RandomWalkOrderStatistics

/-- **Order statistics and gaps of a one-dimensional random walk.** Given an $n$-step real
walk with $n\ge1$, rank its $n+1$ positions in descending order, including the initial zero
and retaining multiplicities. The first position in this order is the global maximum. Each
adjacent difference is the corresponding nonnegative gap. These definitions are pointwise and
require no distributional assumptions. The lower bound on $n$ ensures there is a first gap;
the construction itself also works for the singleton trajectory with no gaps. Lean increment
`X i` is the page’s increment $X_{i+1}$. Rank `k` and gap `k` use index $k+1$ on the page.

Source: G. Schehr and S. N. Majumdar, *Universal Order Statistics of Random Walks*,
[arXiv:1111.3564v2, p. 1 and Figure 1](https://arxiv.org/pdf/1111.3564v2#page=1), for the ranked maxima and gaps.
Their continuous-jump model uses a strict ordering; here tied values occupy separate ranks. -/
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
  clear hn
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
