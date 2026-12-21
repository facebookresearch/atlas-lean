/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.KruskalWallisBounds
import MathlibExt.Probability.Statistics.KruskalWallisRankSet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Kruskal–Wallis bounds

With samples of sizes `1` and `2`, the bound is `(27 - 1 - 8) / 12 = 3/2`. The two-sample
formula gives `H = 0` when the singleton has rank `2`, and `H = 3/2` when it has rank `1` or `3`.
-/

open MathlibExt.Probability.Statistics.KruskalWallis
open WantedExt.Probability.Statistics.KruskalWallisWanted

private def singletonAndPair (k : Fin 3) : Fin 2 := if k = 0 then 0 else 1

private theorem fixture_data (σ : Equiv.Perm (Fin 3)) :
    sampleSize singletonAndPair 0 = 1 ∧ sampleSize singletonAndPair 1 = 2 ∧
      rankSum singletonAndPair σ 0 = (σ 0 : ℕ) + 1 := by
  have hSymm (r : Fin 3) : r = σ 0 ↔ σ.symm r = 0 := (Equiv.symm_apply_eq σ).symm
  have h₀ := sampleSize_rankSum_eq_of_ranks singletonAndPair σ 0 {σ 0} (by
    intro r
    simp [singletonAndPair, hSymm])
  have h₁ := sampleSize_rankSum_eq_of_ranks singletonAndPair σ 1 (Finset.univ.erase (σ 0)) (by
    intro r
    simp [singletonAndPair, hSymm])
  exact ⟨by simpa using h₀.1, by simpa using h₁.1, by simpa using h₀.2⟩

private theorem fixture_pos (i : Fin 2) : 0 < sampleSize singletonAndPair i := by
  obtain ⟨h₀, h₁, _⟩ := fixture_data (Equiv.refl _)
  refine (Fin.forall_fin_two (p := fun j => 0 < sampleSize singletonAndPair j)).mpr ⟨?_, ?_⟩ i
  · rw [h₀]; decide
  · rw [h₁]; decide

private theorem fixture_statistic (σ : Equiv.Perm (Fin 3)) :
    kruskalWallis singletonAndPair σ = (3 / 2 : ℝ) * (((σ 0 : ℕ) : ℝ) - 1) ^ 2 := by
  obtain ⟨h₀, _, hRank⟩ := fixture_data σ
  rw [kruskalWallis_two_samples singletonAndPair fixture_pos σ, h₀, hRank]
  norm_num [Nat.cast_add]
  ring

-- Check both inequalities independently for every ranking of the fixture.
example (σ : Equiv.Perm (Fin 3)) :
    0 ≤ kruskalWallis singletonAndPair σ ∧ kruskalWallis singletonAndPair σ ≤ 3 / 2 := by
  rw [fixture_statistic]
  have h : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 :=
    (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) (σ 0)
  rcases h with h | h | h <;> rw [h] <;> norm_num

-- The interleaved ranks [2] and [1, 3] hit the lower endpoint.
example : kruskalWallis singletonAndPair (Equiv.swap 0 1) = 0 := by
  rw [fixture_statistic, Equiv.swap_apply_left]
  norm_num

-- The consecutive blocks [1] and [2, 3] attain the independently calculated maximum.
example : kruskalWallis singletonAndPair (Equiv.refl _) = 3 / 2 := by
  rw [fixture_statistic, Equiv.refl_apply]
  norm_num

-- A client obtains the upper-bound witness from the general theorem.
example : ∃ σ, kruskalWallis singletonAndPair σ = 3 / 2 := by
  obtain ⟨h₀, h₁, _⟩ := fixture_data (Equiv.refl _)
  obtain ⟨σ, hσ⟩ := (kruskalWallis_bounds singletonAndPair (by decide) fixture_pos).2
  rw [Fin.sum_univ_two, h₀, h₁] at hσ
  norm_num at hσ
  exact ⟨σ, hσ⟩
