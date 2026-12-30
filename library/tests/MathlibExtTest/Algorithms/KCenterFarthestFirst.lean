/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algorithms.KCenterFarthestFirst

/-!
# Tests for Gonzalez's farthest-first traversal

* For a nonempty list of points with a distance that is a metric on them (the pseudometric laws,
  and distance `0` only between equal points), and a positive center budget, the optimal radius
  is a finite `r`, and the centers that farthest-first traversal returns have radius at most
  `2 r`.
* On the two points `0` and `1` with the discrete metric, farthest-first traversal with two
  centers returns both points, with radius `0`, after `2` distance evaluations.
-/

open scoped NNReal
open MathlibExt.KCenterObjective

namespace MathlibExtTest.Algorithms.KCenterFarthestFirst

-- For a nonempty list with a metric on its points and `0 < k`, the optimal radius is a finite
-- `r`, and the returned centers have radius at most `2 r`.
example {α : Type*} [DecidableEq α] {d : α → α → ℝ≥0} {pts : List α} (hne : pts ≠ [])
    (hd : HasPseudometricLaws d pts.toFinset)
    (hpos : ∀ v ∈ pts.toFinset, ∀ w ∈ pts.toFinset, d v w = 0 → v = w) {k : ℕ} (hk : 0 < k) :
    ∃ r : ℝ≥0, optimum d pts.toFinset k = r ∧
      radius d pts.toFinset (farthestFirst d pts k).ret.toFinset ≤
        ((2 * r : ℝ≥0) : WithTop ℝ≥0) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (optimum_lt_top hk d pts.toFinset).ne
  exact ⟨r, hr.symm, (farthestFirst_two_approximation hne hd hpos k).2.2.2.1 r hr.symm.le⟩

/-- The discrete metric on `ℕ`: distance `0` between equal points and `1` otherwise. -/
noncomputable def discrete (x y : ℕ) : ℝ≥0 := if x = y then 0 else 1

-- The discrete metric has the pseudometric laws on `{0, 1}` and separates its points.
theorem hasPseudometricLaws_discrete : HasPseudometricLaws discrete {0, 1} := by
  refine ⟨fun v _ => ?_, fun v _ w _ => ?_, fun v _ w _ u _ => ?_⟩
  · simp [discrete]
  · unfold discrete
    by_cases h : v = w
    · simp [h]
    · simp [h, Ne.symm h]
  · unfold discrete
    by_cases hvu : v = u
    · simp [hvu]
    · by_cases hvw : v = w
      · subst hvw
        simp [hvu]
      · simp [hvu, hvw]

-- On `0, 1` with two centers, the traversal returns two distinct points of `{0, 1}`, their radius
-- is `0`, and it evaluates `2` distances.
example : (farthestFirst discrete [0, 1] 2).ret.length = 2 ∧
    (farthestFirst discrete [0, 1] 2).ret.Nodup ∧
    radius discrete {0, 1} (farthestFirst discrete [0, 1] 2).ret.toFinset ≤
      ((0 : ℝ≥0) : WithTop ℝ≥0) ∧
    (farthestFirst discrete [0, 1] 2).time = 2 := by
  have hV : ([0, 1] : List ℕ).toFinset = {0, 1} := by decide
  have hpos : ∀ v ∈ ({0, 1} : Finset ℕ), ∀ w ∈ ({0, 1} : Finset ℕ), discrete v w = 0 → v = w := by
    intro v _ w _ h
    by_contra hne
    simp [discrete, hne] at h
  have hopt : optimum discrete {0, 1} 2 ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) :=
    optimum_le_iff.mpr ⟨{0, 1}, le_rfl, by simp, fun v hv => ⟨v, hv, by simp [discrete]⟩⟩
  obtain ⟨hlen, -, hnodup, hrad, htime⟩ := farthestFirst_two_approximation (pts := [0, 1])
    (by simp) (hV ▸ hasPseudometricLaws_discrete) (hV ▸ hpos) 2
  rw [hV] at hnodup hrad
  refine ⟨hlen, hnodup (by decide), by simpa using hrad 0 hopt, ?_⟩
  rw [htime]
  decide

end MathlibExtTest.Algorithms.KCenterFarthestFirst
