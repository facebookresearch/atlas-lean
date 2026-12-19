/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LevyKhintchinUniqueness
import MathlibExt.Probability.MultivariateLevyKhintchine

/-!
# The Lévy triplet of a point mass in the plane

The uniqueness clause identifies every triplet representing a point mass with its drift,
zero covariance and zero jump measure.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace
open WantedExt.Probability.MultivariateLevyKhintchine

-- At a full turn the first cosine deficit vanishes, so the second one is essential.
example : 0 < 1 - Real.cos (Real.sqrt 2 * (2 * Real.pi)) := by
  simpa only [Real.cos_two_pi, sub_self, zero_add] using
    MathlibExt.Probability.LevyKhintchinUniqueness.density_pos (x := 2 * Real.pi) (by positivity)

example (a b : EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) (hA : A.PosSemidef) (h₀ : ν {0} = 0)
    (hm : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞)
    (hc : ∀ t, charFun (Measure.dirac a) t = Complex.exp
      (Complex.I * (⟪b,t⟫_ℝ : ℂ) - (⟪t,A.toEuclideanLin t⟫_ℝ : ℂ) / 2 +
        ∫ x, (Complex.exp (Complex.I * (⟪t,x⟫_ℝ : ℂ)) - 1 -
          Set.indicator {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1}
            (fun y ↦ Complex.I * (⟪t,y⟫_ℝ : ℂ)) x) ∂ν)) :
    (b,A,ν) = (a,0,0) := by
  apply (isInfinitelyDivisible_iff_levyKhintchine (by decide) (Measure.dirac a)).2
  · exact ⟨hA,h₀,hm,hc⟩
  · refine ⟨Matrix.PosSemidef.zero, by simp, by simp, fun t ↦ ?_⟩
    simp [charFun_dirac, mul_comm]
