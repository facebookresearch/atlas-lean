/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SeveralTeachers

/-!
# Several teachers: tests

* The teachers `(9/10, 1/10)` and `(1/2, 1/2)` with equal weights: the geometric weights are
  `(3, 1)/√20`, so `Z = 4/√20` and `G = (3/4, 1/4)`, while the mixture is `(7/10, 3/10)`.
* The teachers `(4/5, 1/5)` and `(1/5, 4/5)` with equal weights: `Z = 4/5`, so the minimum of the
  divergence from the student is `-log (4/5)`, attained exactly at `G`.
* A teacher `(1, 0)` and a uniform teacher with equal weights: `G` gives the second answer
  probability `0`, the mixture does not.
-/

namespace CSLibExtTest.MachineLearning.SeveralTeachersTests

open MeasureTheory InformationTheory Cslib.MachineLearning.SeveralTeachers
open scoped ENNReal

/-- A distribution on two answers with probabilities `a` and `1 - a`. -/
private noncomputable def two (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (![a, 1 - a] y)) (by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← ENNReal.ofReal_add h0 (by linarith)]
    norm_num)

-- The values of a distribution on two answers.
theorem two_toReal (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (y : Fin 2) :
    (two a h0 h1 y).toReal = ![a, 1 - a] y := by
  rw [two, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  fin_cases y
  · exact h0
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

/-- Equal weights on two teachers. -/
private noncomputable def half : PMF (Fin 2) := two (1 / 2) (by norm_num) (by norm_num)

-- The weights of `half` are `1/2`.
theorem half_toReal (i : Fin 2) : (half i).toReal = 1 / 2 := by
  rw [half, two_toReal]
  fin_cases i <;> norm_num

/-- The teachers `(9/10, 1/10)` and `(1/2, 1/2)`. -/
noncomputable def teachersA : Fin 2 → PMF (Fin 2) :=
  ![two (9 / 10) (by norm_num) (by norm_num), two (1 / 2) (by norm_num) (by norm_num)]

-- The geometric weights of the first pair of teachers.
theorem geometricWeight_teachersA (y : Fin 2) :
    geometricWeight half teachersA y = ![3 / √20, 1 / √20] y := by
  simp only [geometricWeight, Fin.prod_univ_two, half_toReal, teachersA, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, two_toReal]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by fin_cases y <;> norm_num)]
  fin_cases y
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [show (9 / 10 : ℝ) * (1 / 2) = 3 ^ 2 / 20 by norm_num, Real.sqrt_div' _ (by norm_num),
      Real.sqrt_sq (by norm_num)]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (1 - 9 / 10 : ℝ) * (1 - 1 / 2) = 1 / 20 by norm_num, Real.sqrt_div' _ (by norm_num),
      Real.sqrt_one]

-- The normalizer of the first pair of teachers is `4/√20`.
theorem geometricNormalizer_teachersA : geometricNormalizer half teachersA = 4 / √20 := by
  rw [geometricNormalizer, Fin.sum_univ_two, geometricWeight_teachersA, geometricWeight_teachersA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

-- For the first pair, `G = (3/4, 1/4)`.
example : (geometricTeacher half teachersA 0).toReal = 3 / 4 ∧
    (geometricTeacher half teachersA 1).toReal = 1 / 4 := by
  have hZ : 0 < geometricNormalizer half teachersA := by
    rw [geometricNormalizer_teachersA]
    positivity
  have h := (several_teachers_student_divergence half teachersA hZ).1
  have hs : (0 : ℝ) < √20 := by positivity
  rw [h, h, geometricWeight_teachersA, geometricWeight_teachersA, geometricNormalizer_teachersA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> field_simp

-- For the first pair, the mixture is `(7/10, 3/10)`.
example : ((half.bind teachersA) 0).toReal = 7 / 10 ∧
    ((half.bind teachersA) 1).toReal = 3 / 10 := by
  simp only [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (half.apply_ne_top _) ((teachersA 0).apply_ne_top _))
      (ENNReal.mul_ne_top (half.apply_ne_top _) ((teachersA 1).apply_ne_top _)),
    ENNReal.toReal_add (ENNReal.mul_ne_top (half.apply_ne_top _) ((teachersA 0).apply_ne_top _))
      (ENNReal.mul_ne_top (half.apply_ne_top _) ((teachersA 1).apply_ne_top _))]
  simp only [ENNReal.toReal_mul, half_toReal, teachersA, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, two_toReal]
  norm_num

/-- The teachers `(4/5, 1/5)` and `(1/5, 4/5)`. -/
noncomputable def teachersB : Fin 2 → PMF (Fin 2) :=
  ![two (4 / 5) (by norm_num) (by norm_num), two (1 / 5) (by norm_num) (by norm_num)]

-- The normalizer of the second pair is `4/5`.
theorem geometricNormalizer_teachersB : geometricNormalizer half teachersB = 4 / 5 := by
  simp only [geometricNormalizer, geometricWeight, Fin.sum_univ_two, Fin.prod_univ_two,
    half_toReal, teachersB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    two_toReal]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num),
    show (4 / 5 : ℝ) * (1 / 5) = (2 / 5) ^ 2 by norm_num,
    show (1 - 4 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

-- For the second pair and every student `ρ`, the weighted sum of the divergences `KL(ρ ‖ πᵢ)` is at
-- least `-log (4/5)`, with equality exactly at `G`.
example (ρ : PMF (Fin 2)) :
    ENNReal.ofReal (-Real.log (4 / 5)) ≤
      ∑ i, half i * klDiv ρ.toMeasure (teachersB i).toMeasure ∧
    (∑ i, half i * klDiv ρ.toMeasure (teachersB i).toMeasure = ENNReal.ofReal (-Real.log (4 / 5))
      ↔ ρ = geometricTeacher half teachersB) := by
  have hZ : 0 < geometricNormalizer half teachersB := by
    rw [geometricNormalizer_teachersB]
    norm_num
  have h := several_teachers_student_divergence half teachersB hZ
  rw [geometricNormalizer_teachersB] at h
  exact ⟨h.2.2.2.1 ρ, h.2.2.2.2.1 ρ⟩

/-- A teacher that never gives the second answer, and a uniform teacher. -/
noncomputable def teachersC : Fin 2 → PMF (Fin 2) :=
  ![two 1 (by norm_num) (by norm_num), two (1 / 2) (by norm_num) (by norm_num)]

-- `G` gives the second answer probability `0`, while the mixture gives it at least `1/4`.
example : geometricTeacher half teachersC 1 = 0 ∧
    (1 / 4 : ℝ) ≤ ((half.bind teachersC) 1).toReal := by
  have hzero : teachersC 0 1 = 0 := by
    simp [teachersC, two, PMF.ofFintype_apply]
  have hw : half 0 ≠ 0 := by
    intro h
    have := half_toReal 0
    rw [h, ENNReal.toReal_zero] at this
    norm_num at this
  have hZ : 0 < geometricNormalizer half teachersC := by
    simp only [geometricNormalizer, geometricWeight, Fin.sum_univ_two, Fin.prod_univ_two,
      half_toReal, teachersC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      two_toReal]
    norm_num
    positivity
  refine ⟨(several_teachers_student_divergence half teachersC hZ).2.2.2.2.2.2 0 1 hw hzero, ?_⟩
  have h := (several_teachers_teacher_divergence half teachersC).2.2.2 1 1
  have hle := ENNReal.toReal_mono ((half.bind teachersC).apply_ne_top 1) h
  have ht : (teachersC 1 1).toReal = 1 / 2 := by
    simp only [teachersC, Matrix.cons_val_one, Matrix.cons_val_fin_one, two_toReal]
    norm_num
  rw [ENNReal.toReal_mul, half_toReal, ht] at hle
  linarith

end CSLibExtTest.MachineLearning.SeveralTeachersTests
