/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.CubeCovering
import MathlibExt.Geometry.Convex.IlluminationHomothetEquivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ConvexCovering Set

-- The half-scale copies of [-1, 1] centered at -1/2 and 1/2 cover the entire interval.
example : Icc (-1 : ℝ) 1 ⊆
    (fun y : ℝ ↦ -1 / 2 + 1 / 2 * y) '' Icc (-1 : ℝ) 1 ∪
    (fun y : ℝ ↦ 1 / 2 + 1 / 2 * y) '' Icc (-1 : ℝ) 1 := by
  intro x hx
  rcases le_or_gt x 0 with h | h
  · exact Or.inl ⟨2 * x + 1, ⟨by linarith [hx.1], by linarith⟩, by linarith⟩
  · exact Or.inr ⟨2 * x - 1, ⟨by linarith, by linarith [hx.2]⟩, by linarith⟩

-- Unit steps from the endpoints, with opposite directions, land in the interior.
example : ∀ x ∈ frontier (Icc (-1 : ℝ) 1),
    ∃ v : ℝ, |v| = 1 ∧ x + v ∈ interior (Icc (-1 : ℝ) 1) := by
  rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1), interior_Icc]
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨1, by norm_num, by norm_num [mem_Ioo]⟩
  · exact ⟨-1, by norm_num, by norm_num [mem_Ioo]⟩

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private def linePoint (t : ℝ) : Line := WithLp.toLp 2 fun _ ↦ t

private theorem linePoint_apply (t : ℝ) (i : Fin 1) : linePoint t i = t := rfl

private theorem norm_line (x : Line) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]

-- The fixed directions +1 and -1 take the two boundary points to 0 in one step.
example : IlluminatedByDirections (Metric.closedBall (0 : Line) 1) 2 := by
  let v : Fin 2 → Line := fun i ↦ linePoint (if i = 0 then 1 else -1)
  apply illuminatedByDirections_of_nonnegativeSteps v
  · intro i
    rw [norm_line]
    by_cases hi : i = 0 <;> simp [v, hi, linePoint_apply]
  · intro x hx
    rw [frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_sphere,
      dist_zero_right, norm_line, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hstep (i : Fin 2) (hi : x 0 + v i 0 = 0) :
        x + (1 : ℝ) • v i ∈ interior (Metric.closedBall (0 : Line) 1) := by
      rw [interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_ball,
        dist_zero_right, one_smul, norm_line, PiLp.add_apply, hi, abs_zero]
      norm_num
    rcases hx with hx | hx
    · exact ⟨1, 1, zero_le_one, hstep 1 (by simp [v, linePoint_apply, hx])⟩
    · exact ⟨0, 1, zero_le_one, hstep 0 (by simp [v, linePoint_apply, hx])⟩

-- The closed half-intervals centered at -1/2 and 1/2 cover the unit interval.
example : CoveredBySmallerPositiveHomothets (Metric.closedBall (0 : Line) 1) 2 := by
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 / 2 else 1 / 2
  apply coveredBySmallerPositiveHomothets_of_subset_iUnion (fun _ ↦ 1 / 2)
    (fun i ↦ linePoint (c i)) (by intro i; norm_num [mem_Ioo])
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_line, abs_le] at hx
  have cover (i : Fin 2) (hi : |2 * (x 0 - c i)| ≤ 1) :
      x ∈ (fun y : Line ↦ linePoint (c i) + (1 / 2 : ℝ) • y) ''
        Metric.closedBall (0 : Line) 1 := by
    refine ⟨linePoint (2 * (x 0 - c i)), ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, norm_line, linePoint_apply] using hi
    · ext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [PiLp.add_apply, PiLp.smul_apply, linePoint_apply, smul_eq_mul]
      ring
  rcases le_or_gt (x 0) 0 with h | h
  · refine mem_iUnion.mpr ⟨0, cover 0 ?_⟩
    rw [abs_le]
    change -1 ≤ 2 * (x 0 - (-1 / 2)) ∧ 2 * (x 0 - (-1 / 2)) ≤ 1
    constructor <;> linarith [hx.1]
  · refine mem_iUnion.mpr ⟨1, cover 1 ?_⟩
    rw [abs_le]
    change -1 ≤ 2 * (x 0 - 1 / 2) ∧ 2 * (x 0 - 1 / 2) ≤ 1
    constructor <;> linarith [hx.2]

-- On the three-dimensional cube, eight smaller copies suffice and seven cannot suffice.
example : CoveredBySmallerPositiveHomothets (coordinateCube 3) 8 :=
  (directionalHomothetFormulationsEquivalent 3 (by decide) _ (coordinateCube_isConvexBody 3) 8).mp
    ((directionalInteriorFormulationsEquivalent 3 (by decide) _ (coordinateCube_isConvexBody 3) 8).mpr
      coordinateCube_three_coveredByInteriorTranslates)

example : ¬ CoveredBySmallerPositiveHomothets (coordinateCube 3) 7 := by
  intro h
  have hIllum := (directionalHomothetFormulationsEquivalent 3 (by decide) _
    (coordinateCube_isConvexBody 3) 7).mpr h
  have hCover := (directionalInteriorFormulationsEquivalent 3 (by decide) _
    (coordinateCube_isConvexBody 3) 7).mp hIllum
  exact (by decide : ¬ 2 ^ 3 ≤ (7 : ℕ)) (coordinateCube_coveringCount_ge_two_pow hCover)
