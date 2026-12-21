/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Geometry.StdGaussianInverseCheeger

/-!
# Tests for the Gaussian inverse Cheeger constant

The inverse Cheeger constant agrees in all positive dimensions. In dimension zero no set has
mass strictly between zero and one, and the inverse constant is zero.
-/

open MathlibExt.Probability.KLS ProbabilityTheory

example (n : ℕ) (hn : 0 < n) :
    inverseCheegerConstant (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      inverseCheegerConstant (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  rw [stdGaussian_inverseCheeger n hn, stdGaussian_inverseCheeger 1 (by decide)]

-- In dimension zero every measurable set of positive mass is the whole space.
example : inverseCheegerConstant (stdGaussian (EuclideanSpace ℝ (Fin 0))) = 0 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin 0))
  have htop : cheegerCoefficient μ = ⊤ := by
    apply top_unique
    apply le_sInf
    rintro v ⟨A, _, hpos, hlt, _⟩
    obtain ⟨x, hx⟩ := MeasureTheory.nonempty_of_measure_ne_zero hpos.ne'
    have hA : A = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    simp [hA] at hlt
  change (cheegerCoefficient μ)⁻¹ = 0
  simp [htop]
