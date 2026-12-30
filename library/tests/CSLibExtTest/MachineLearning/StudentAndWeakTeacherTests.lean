/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StudentAndWeakTeacher
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for a student trained on the answers of a weaker teacher

* Squared loss: the horizontal axis of the plane, the teacher `(1, 2)`, the student `(1, 0)` and
  the truth `(4, 0)`; a teacher that is already a possible student.
* Log-loss: the segment between two laws on three answers, with a teacher that has a zero and with
  a positive teacher.
* The two examples without convexity.
-/

open Finset Real
open Cslib.MachineLearning.StudentAndWeakTeacher
open MathlibExt.Analysis.InnerProductSpace.ConvexProjection

namespace CSLibExtTest.MachineLearning.StudentAndWeakTeacher

/-! ### Squared loss -/

-- The horizontal axis of the plane.
private noncomputable def axis : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.ker
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)

private theorem mem_axis (x : EuclideanSpace ℝ (Fin 2)) : x ∈ axis ↔ x 1 = 0 := by
  simp [axis]

private theorem axis_nonempty : (axis : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, axis.zero_mem⟩

private theorem axis_complete : IsComplete (axis : Set (EuclideanSpace ℝ (Fin 2))) :=
  Submodule.isComplete_of_finiteDimensional axis

-- The squared norm of a vector of the plane.
private theorem norm_sq_plane (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp

-- The student of the teacher `(1, 2)` is `(1, 0)`, and for the truth `(4, 0)` the squared
-- distances are `9`, `4` and `13`.
example :
    convexProjection (axis : Set (EuclideanSpace ℝ (Fin 2))) !₂[1, 2] = !₂[1, 0] ∧
      ‖(!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]‖ ^ 2 = 9 ∧
      ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 2]‖ ^ 2 = 4 ∧
      ‖(!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 2]‖ ^ 2 = 13 := by
  have hs : convexProjection (axis : Set (EuclideanSpace ℝ (Fin 2))) !₂[1, 2] = !₂[1, 0] := by
    refine convexProjection_eq_of_isNearestPoint axis_nonempty axis_complete axis.convex
      ((mem_axis _).2 (by simp)) ?_
    refine (norm_eq_iInf_iff_real_inner_le_zero axis.convex ((mem_axis _).2 (by simp))).2 ?_
    intro v hv
    rw [SetLike.mem_coe, mem_axis] at hv
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hv]
  refine ⟨hs, ?_, ?_, ?_⟩ <;> rw [norm_sq_plane] <;> simp <;> norm_num

-- The theorem for this truth, which is on the axis.
example :
    let s := convexProjection (axis : Set (EuclideanSpace ℝ (Fin 2))) !₂[1, 2]
    ‖(!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) - s‖ ^ 2 + ‖s - !₂[1, 2]‖ ^ 2 ≤
      ‖(!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 2]‖ ^ 2 :=
  (norm_truth_sub_student_sq_le axis_nonempty axis_complete axis.convex _ _).2
    ((mem_axis _).2 (by simp))

-- A teacher that is already a possible student is its own student, and nothing is gained.
example {C : Set (EuclideanSpace ℝ (Fin 2))} (hne : C.Nonempty) (hc : IsComplete C)
    (hv : Convex ℝ C) {t w : EuclideanSpace ℝ (Fin 2)} (ht : t ∈ C) (hw : w ∈ C) :
    convexProjection C w = w ∧
      ‖t - convexProjection C w‖ ^ 2 + ‖convexProjection C w - w‖ ^ 2 ≤ ‖t - w‖ ^ 2 :=
  ⟨convexProjection_eq_self_of_mem hne hc hv hw,
    (norm_truth_sub_student_sq_le hne hc hv t w).2 ht⟩

/-! ### Log-loss -/

-- The segment between `(1/2, 1/4, 1/4)` and `(1/4, 1/4, 1/2)`.
private noncomputable def u : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
private noncomputable def v : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
private noncomputable def mid : Fin 3 → ℝ := ![3 / 8, 1 / 4, 3 / 8]

private theorem seg_pos : ∀ q ∈ segment ℝ u v, ∀ y, 0 < q y := by
  rintro q ⟨α, β, hα, hβ, hαβ, rfl⟩ y
  fin_cases y <;> simp [u, v] <;> nlinarith

private theorem mid_mem : mid ∈ segment ℝ u v := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  funext y
  fin_cases y <;> simp [u, v, mid] <;> norm_num

-- On the segment, `∑ w q / mid` is affine in `q` and equal to `1` at both ends for the two
-- teachers below.
private theorem cond (w : Fin 3 → ℝ) (hu : ∑ y, w y * u y / mid y = 1)
    (hv : ∑ y, w y * v y / mid y = 1) : ∀ q ∈ segment ℝ u v, ∑ y, w y * q y / mid y ≤ 1 := by
  rintro q ⟨α, β, hα, hβ, hαβ, rfl⟩
  have e : ∑ y, w y * (α • u + β • v) y / mid y =
      α * ∑ y, w y * u y / mid y + β * ∑ y, w y * v y / mid y := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, hu, hv]
  linarith

-- A teacher with a zero, `(1/2, 0, 1/2)`: the midpoint is its student.
example : ∀ q ∈ segment ℝ u v,
    ∑ y, ![1 / 2, 0, 1 / 2] y * log (![1 / 2, 0, 1 / 2] y / mid y) ≤
      ∑ y, ![1 / 2, 0, 1 / 2] y * log (![1 / 2, 0, 1 / 2] y / q y) := by
  refine (klDiv_truth_student_le (convex_segment u v) seg_pos (fun y ↦ ?_) ?_ mid_mem).1.2
    (cond _ ?_ ?_)
  · fin_cases y <;> simp
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three, u, mid]; norm_num
  · simp [Fin.sum_univ_three, v, mid]; norm_num

-- A positive teacher, `(2/5, 1/5, 2/5)`: the midpoint is its student, and it is not farther than
-- the teacher from the truth `(1/2, 1/4, 1/4)`.
example :
    ∑ y, u y * log (u y / mid y) ≤ ∑ y, u y * log (u y / ![2 / 5, 1 / 5, 2 / 5] y) := by
  have hw0 : ∀ y, 0 ≤ ![(2 : ℝ) / 5, 1 / 5, 2 / 5] y := fun y ↦ by
    fin_cases y <;> simp <;> norm_num
  have hw1 : ∑ y, ![(2 : ℝ) / 5, 1 / 5, 2 / 5] y = 1 := by simp [Fin.sum_univ_three]; norm_num
  obtain ⟨⟨-, hconv⟩, hnear⟩ := klDiv_truth_student_le (convex_segment u v) seg_pos hw0 hw1 mid_mem
  have hmin := hconv (cond _ (by simp [Fin.sum_univ_three, u, mid]; norm_num)
    (by simp [Fin.sum_univ_three, v, mid]; norm_num))
  refine hnear hmin (fun y ↦ ?_) u (left_mem_segment ℝ u v) ?_
  · fin_cases y <;> simp
  · simp [u, Fin.sum_univ_three]; norm_num

/-! ### Without convexity -/

-- In the two-point example of the squared loss the student `1` is farther from the truth `0`, and
-- in the example of the log-loss the student `q` is farther from the truth `p` than the teacher.
example :
    let D : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun p q ↦ ∑ y, p y * log (p y / q y)
    ‖(0 : ℝ) - 3 / 5‖ < ‖(0 : ℝ) - 1‖ ∧
      D ![2 / 5, 3 / 10, 3 / 10] ![1 / 2, 2 / 5, 1 / 10] <
        D ![2 / 5, 3 / 10, 3 / 10] ![2 / 5, 1 / 10, 1 / 2] ∧
      3 * D ![2 / 5, 1 / 10, 1 / 2] ![2 / 5, 3 / 10, 3 / 10] <
        D ![2 / 5, 1 / 10, 1 / 2] ![1 / 2, 2 / 5, 1 / 10] :=
  nonconvex_student_worse.2

end CSLibExtTest.MachineLearning.StudentAndWeakTeacher
