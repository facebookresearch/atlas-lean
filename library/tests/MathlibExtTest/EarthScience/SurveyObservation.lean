/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.EarthScience.SurveyObservation
import Mathlib.Tactic.NormNum

/-!
# Survey observation checks

1. The standard basis of `EuclideanSpace ℝ (Fin 3)` is right-handed: its column determinant is
   positive, so the theorem applies to it.
2. In a right-handed frame the slope norm of every observation is `s` and its horizontal part
   has length `s sin z`.
3. In a right-handed frame the azimuth of the horizontal part is unique in `[0, 2π)`.
4. In the standard frame a level observation, with zenith `π / 2`, has horizontal length `s`.
5. In the standard frame north crossed with east is minus up.
-/

open Real

namespace MathlibExtTest.EarthScience.SurveyObservation

open WantedExt.EarthScience

-- 1. The standard basis is right-handed.
private theorem basisFun_det_pos :
    0 < Matrix.det (fun i j : Fin 3 => (EuclideanSpace.basisFun (Fin 3) ℝ) j i) := by
  change 0 < Matrix.det (Matrix.of fun i j : Fin 3 => (EuclideanSpace.basisFun (Fin 3) ℝ) j i)
  rw [Matrix.det_fin_three]
  simp

-- 2. Slope norm and horizontal length.
example (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : 0 < Matrix.det (fun i j : Fin 3 => b j i)) (O : EuclideanSpace ℝ (Fin 3)) (s z α : ℝ)
    (hs : 0 < s) (hz : 0 < z ∧ z < π) (hα : 0 ≤ α ∧ α < 2 * π) :
    ‖(O + b.repr.symm (surveyObservationOffset s z α)) - O‖ = s ∧
      ‖(O + b.repr.symm (surveyObservationOffset s z α)) - O -
          (inner ℝ ((O + b.repr.symm (surveyObservationOffset s z α)) - O) (b 2)) • b 2‖ =
        s * sin z := by
  obtain ⟨-, -, -, h1, -, -, h2, -⟩ := surveyObservation_enu b hb O s z α hs hz hα
  exact ⟨h1, h2⟩

-- 3. The azimuth is unique.
example (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : 0 < Matrix.det (fun i j : Fin 3 => b j i)) (O : EuclideanSpace ℝ (Fin 3)) (s z α β : ℝ)
    (hs : 0 < s) (hz : 0 < z ∧ z < π) (hα : 0 ≤ α ∧ α < 2 * π) (hβ : 0 ≤ β ∧ β < 2 * π)
    (h : (O + b.repr.symm (surveyObservationOffset s z α)) - O -
          (inner ℝ ((O + b.repr.symm (surveyObservationOffset s z α)) - O) (b 2)) • b 2 =
        (s * sin z) • (cos β • b 1 + sin β • b 0)) :
    β = α := by
  obtain ⟨-, -, -, -, -, -, -, -, h3, -⟩ := surveyObservation_enu b hb O s z α hs hz hα
  exact (h3 β hβ).1 h

-- 4. A level observation in the standard frame.
example (s α : ℝ) (hs : 0 < s) (hα : 0 ≤ α ∧ α < 2 * π) :
    ‖((0 : EuclideanSpace ℝ (Fin 3)) +
          (EuclideanSpace.basisFun (Fin 3) ℝ).repr.symm (surveyObservationOffset s (π / 2) α)) -
        0 -
        (inner ℝ (((0 : EuclideanSpace ℝ (Fin 3)) +
            (EuclideanSpace.basisFun (Fin 3) ℝ).repr.symm
              (surveyObservationOffset s (π / 2) α)) - 0)
          ((EuclideanSpace.basisFun (Fin 3) ℝ) 2)) • (EuclideanSpace.basisFun (Fin 3) ℝ) 2‖ =
      s := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := surveyObservation_enu (EuclideanSpace.basisFun (Fin 3) ℝ)
    basisFun_det_pos 0 s (π / 2) α hs ⟨by positivity, by linarith [pi_pos]⟩ hα
  rw [h, sin_pi_div_two, mul_one]

-- 5. North crossed with east is minus up in the standard frame.
example : crossProduct (fun i => (EuclideanSpace.basisFun (Fin 3) ℝ) 1 i)
      (fun i => (EuclideanSpace.basisFun (Fin 3) ℝ) 0 i) =
    (fun i => -((EuclideanSpace.basisFun (Fin 3) ℝ) 2 i)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := surveyObservation_enu
    (EuclideanSpace.basisFun (Fin 3) ℝ) basisFun_det_pos 0 1 (π / 2) 0 one_pos
    ⟨by positivity, by linarith [pi_pos]⟩ ⟨le_rfl, by positivity⟩
  exact h

end MathlibExtTest.EarthScience.SurveyObservation
