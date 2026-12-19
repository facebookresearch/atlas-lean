/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.SeededGaussianRule

namespace MathlibExt.Probability.SeededGaussianRule

open FiniteKernelLearner

-- A stop before the first row survives a contrary transition at the next row.
example {Ξ : Type*} {d M : ℕ} (K : SeededGaussianRule Ξ d M 1) (ξ : Ξ)
    (obs : Fin 1 → Observation d) (q : State M) (h : K.initial ξ = (true, q)) :
    (K.toKernel ξ).run obs 1 = PMF.pure (.inr (0, q)) := by
  rw [run_toKernel]
  simp [run, h, destination_stop]

-- With zero rows, a continue action is tagged at the horizon rather than lost.
example {Ξ : Type*} {d M : ℕ} (K : SeededGaussianRule Ξ d M 0) (ξ : Ξ)
    (s : UnitSphere d) (rows : Rows d 0) (q : State M) (h : K.initial ξ = (false, q)) :
    K.estimate ξ s rows = K.output ξ (Fin.last 0, q) := by
  simp [estimate, run, h]

-- A live first row can select a new state and stop. Reading past the horizon must still
-- give the same point mass at time one, not the initial state or a fresh terminal tag.
example {Ξ : Type*} {d M : ℕ} (K : SeededGaussianRule Ξ d M 1) (ξ : Ξ)
    (obs : Fin 1 → Observation d) (q q' : State M) (h₀ : K.initial ξ = (false, q))
    (h₁ : K.transition ξ 0 q (obs 0) = (true, q')) :
    (K.toKernel ξ).run obs 2 = PMF.pure (.inr (1, q')) := by
  rw [run_toKernel]
  simp [run, h₀, h₁]

-- Angular tolerance π accepts every unit output. Both events therefore have mass one,
-- provided the sphere prior in the second experiment is normalized.
example {Ξ : Type*} [MeasurableSpace Ξ] {d M T : ℕ} (hd : 0 < d)
    (K : SeededGaussianRule Ξ d M T) (ρ : MeasureTheory.Measure Ξ)
    [MeasureTheory.IsProbabilityMeasure ρ] (s : UnitSphere d) :
    K.fixedSuccess ρ Real.pi s = 1 ∧ K.sphereSuccess ρ Real.pi = 1 := by
  let _ := isProbabilityMeasure_sphereLaw hd
  have h (u v : UnitSphere d) : angularError u v ≤ Real.pi := by
    rw [angularError_eq]
    exact Real.arccos_le_pi _
  simp [fixedSuccess, sphereSuccess, h]

end MathlibExt.Probability.SeededGaussianRule
