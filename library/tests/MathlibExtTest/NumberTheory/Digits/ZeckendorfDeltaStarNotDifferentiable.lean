/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStarNotDifferentiable
import MathlibExt.NumberTheory.Digits.ZeckendorfRealExpansion

/-!
# Tests for the points where the Zeckendorf ratio is not differentiable

The first example has no hypotheses: the lists `[1, 0]` and `[3, 1]` form a periodic Zeckendorf
pair, and the point is an endpoint of the intervals that define `zeckendorfDeltaStar`. In the
second, the maximal block of `[1, 2]` is not in `lStarCollection [2, 1]`, and its value is that of
a single digit `2`.
-/

namespace MathlibExtTest.NumberTheory.Digits.ZeckendorfDeltaStarNotDifferentiable

open MetaMathlibExt

private theorem mem_of_le_two {μ : ℕ →₀ ℕ} (h : ∀ i, μ i ≤ 2) :
    μ ∈ periodicZeckendorfCollection [3, 1] := by
  refine ⟨μ.support.toList.map fun i => (Finsupp.single i (μ i), i, i + 1), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    refine ⟨Nat.succ_pos i, Nat.lt_succ_self i, Or.inr ⟨?_, ?_, by simp⟩⟩
    · ext j
      by_cases hj : i < j
      · simp [hj, periodicTheta_apply, show ¬ j < i + 1 by omega]
      · simp [hj]
    · simpa [periodicTheta_apply, Nat.lt_succ_iff] using h i
  · refine List.pairwise_map.mpr (μ.support.nodup_toList.imp fun {i j} hij => ?_)
    simp only
    omega
  · rw [List.map_map]
    exact (Finsupp.sum_single μ).symm.trans (Finset.sum_map_toList _ _).symm

private theorem pair : IsPeriodicZeckendorfPair [1, 0] [3, 1] := by
  refine ⟨by decide, by decide, by decide, by decide, fun μ hμ => mem_of_le_two fun i =>
    (periodicZeckendorfCollection_digit_le_sum hμ i).trans (by decide), fun h => ?_⟩
  have h2 := periodicZeckendorfCollection_digit_le_sum
    (h (mem_of_le_two (μ := Finsupp.single 0 2) fun i => by
      rw [Finsupp.single_apply]; split <;> decide)) 0
  simp at h2

private def unit (i : ℕ) : ℕ := if i = 0 then 1 else 0

private theorem unit_mem : unit ∈ lStarCollection [1, 0] := by
  refine ⟨fun h => absurd (congrFun h 0) (by decide), {(0, 2)}, isLStarBlockSum_iff.mpr
    ⟨by simp, ?_, ?_⟩⟩
  · rintro _ rfl
    refine ⟨by decide, fun i hi => ?_, by decide⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by have := hi.2; simp only at this; omega
    all_goals decide
  · intro i hi
    have hi0 : i = 0 := by by_contra h; exact hi (ite_eq_right h)
    subst hi0
    exact Set.mem_iUnion₂.mpr ⟨(0, 2), rfl, by decide⟩

example : ∃ Q Q' : ℕ → ℝ, IsLStarFundamentalSequence [1, 0] Q ∧
    IsLStarFundamentalSequence [3, 1] Q' ∧
      ¬ DifferentiableAt ℝ (zeckendorfDeltaStar [1, 0] [3, 1] Q Q') (Q' 0) := by
  obtain ⟨Q, ⟨h1, h2, h3⟩, -⟩ :=
    (existsUnique_lStar_fundamentalSequence [1, 0] (by decide) (by decide)).1
  obtain ⟨Q', ⟨h1', h2', h3'⟩, -⟩ :=
    (existsUnique_lStar_fundamentalSequence [3, 1] (by decide) (by decide)).1
  have h : zeckendorfRealEval Q' unit = Q' 0 := by simp [zeckendorfRealEval, unit, ite_mul]
  exact ⟨Q, Q', ⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩, h ▸ not_differentiableAt_zeckendorfDeltaStar pair
    ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ (Or.inl unit_mem)⟩

example (hp : IsPeriodicZeckendorfPair [1, 2] [2, 1]) {Q Q' : ℕ → ℝ}
    (hQ : IsLStarFundamentalSequence [1, 2] Q) (hQ' : IsLStarFundamentalSequence [2, 1] Q') :
    ¬ DifferentiableAt ℝ (zeckendorfDeltaStar [1, 2] [2, 1] Q Q') (2 * Q' 0) := by
  have hdigit (i : ℕ) : (maxLStarBlock [1, 2] 0 i : ℝ) * Q' i =
      (if i = 0 then Q' 0 else 0) + (maxLStarBlock [2, 1] 1 i : ℝ) * Q' i := by
    rcases i with _ | i
    · simp [maxLStarBlock]
    · rcases Nat.mod_two_eq_zero_or_one i with h | h
      · simp [maxLStarBlock, h, show (i + 1) % 2 = 1 by omega]
      · simp [maxLStarBlock, h, show (i + 1) % 2 = 0 by omega]
  have h : zeckendorfRealEval Q' (maxLStarBlock [1, 2] 0) = 2 * Q' 0 := by
    rw [zeckendorfRealEval, tsum_congr hdigit, two_mul]
    simpa using ((hasSum_ite_eq 0 (Q' 0)).add
      (hQ'.maxBlock (by decide) (by decide) 1).1).tsum_eq
  exact h ▸ not_differentiableAt_zeckendorfDeltaStar hp hQ hQ'
    (Or.inr ⟨0, ∅, by simp [IsLStarBlockSum], by simp, fun _ _ => rfl⟩)

end MathlibExtTest.NumberTheory.Digits.ZeckendorfDeltaStarNotDifferentiable
