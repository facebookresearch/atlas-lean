/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import MathlibExt.Dynamics.DynamicalDegreeIntegralityAMR126Problem0026

namespace MathlibExtTest.Dynamics.DynamicalDegreeIntegralityAMR126Problem0026

open MathlibExt.Dynamics.DynamicalDegreeIntegralityAMR126Problem0026Wanted

example : ∃ (N : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ) (δ : ℝ),
    IsDominantRationalSelfMap F ∧
    Filter.Tendsto (fun n : ℕ => (ratDeg (iterTuple F n) : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds δ) ∧ ∀ z : ℤ, δ ≠ z := by
  by_contra! h
  apply integralityConjecture_refuted
  intro N F hF δ hδ
  obtain ⟨z, rfl⟩ := h N F δ hF hδ
  exact isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := z)

end MathlibExtTest.Dynamics.DynamicalDegreeIntegralityAMR126Problem0026
