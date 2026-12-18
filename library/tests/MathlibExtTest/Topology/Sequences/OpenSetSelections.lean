/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sequences.OpenSetSelections
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Singleton selections, a failing decreasing family, and increasing rays -/

open Set Filter Topology TopologicalSpace

namespace OpenSetSelectionsTest

private noncomputable def q (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private lemma hq : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
private lemma all_selections (x : ℕ → ℝ) (hx : ∀ n, x n ∈ ({q n} : Set ℝ)) :
    Tendsto x atTop (𝓝 0) := by
  have he : x = q := funext fun n ↦ mem_singleton_iff.mp (hx n)
  exact he ▸ hq

private lemma singleton_subsets (s : Set ℝ) (hs : s ∈ 𝓝 0) :
    ∀ᶠ n in atTop, ({q n} : Set ℝ) ⊆ s :=
  (tendsto_all_selections_iff_eventually_subset (fun n ↦ {q n})
    (fun n ↦ singleton_nonempty (q n)) 0).mp all_selections s hs

example (x : ℕ → ℝ) (hx : ∀ n, x n ∈ ({q n} : Set ℝ)) : Tendsto x atTop (𝓝 0) :=
  (tendsto_all_selections_iff_eventually_subset (fun n ↦ {q n})
    (fun n ↦ singleton_nonempty (q n)) 0).mpr singleton_subsets x hx

-- The counterexample with singleton intersection cannot be eventually contained in every
-- neighborhood of zero.
example : ∃ U : ℕ → Set ℝ, Antitone U ∧ (⋂ n, U n) = {0} ∧
    ¬ ∀ s ∈ 𝓝 (0 : ℝ), ∀ᶠ n in atTop, U n ⊆ s := by
  obtain ⟨U, _, hm, hi, x, hx, _, hn⟩ := exists_antitone_open_singleton_inter_selection
  refine ⟨U, hm, hi, fun h ↦ hn ?_⟩
  exact (tendsto_all_selections_iff_eventually_subset U (fun n ↦ ⟨x n, hx n⟩) 0).mpr h x hx

-- Each left endpoint lies in the next open ray but not in its own ray.
example : (0 : ℝ) ∈ frontier (⋃ n : ℕ, Ioi (q n)) := by
  apply mem_frontier_iUnion_of_tendsto_layers (V := fun n ↦ Ioi (q n))
    (fun _ ↦ isOpen_Ioi) _ (x := q) _ hq
  · intro i j hij
    apply Ioi_subset_Ioi
    unfold q
    gcongr
  · intro n
    constructor
    · change 1 / ((n + 1 : ℕ) + 1 : ℝ) < 1 / ((n : ℝ) + 1)
      apply one_div_lt_one_div_of_lt (by positivity)
      push_cast
      linarith
    · exact lt_irrefl _

end OpenSetSelectionsTest
