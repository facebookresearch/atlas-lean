/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WignerMatrixConcentration

/-! # Checks for the symmetric array model and its concentration bound -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.WignerMatrixMomentsWanted
open MathlibExt.Probability.LogSobolevTalagrand

-- The identity statistic has Lipschitz constant one.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c) (X : Fin N → Fin N → Ω → ℝ)
    (hm : ∀ i j, i ≤ j → Measurable (X i j))
    (hi : iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} => X p.1.1 p.1.2) P)
    (hl : ∀ i j, i ≤ j → SatisfiesLogSobolev (P.map (X i j)) (N / c)) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | δ * N ≤ |∑ i, (symmetricMatrix_isHermitian X ω).eigenvalues i -
        ∫ ω', ∑ i, (symmetricMatrix_isHermitian X ω').eigenvalues i ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-(N : ℝ) ^ 2 * δ ^ 2 / (4 * c))) := by
  simpa using concentration_trace_lipschitz P hN hc X hm hi hl LipschitzWith.id hδ

example {Ω : Type*} (X : Fin 2 → Fin 2 → Ω → ℝ) (ω : Ω) :
    symmetricMatrix X ω 1 0 = (X 0 1 ω : ℂ) := by
  simp [symmetricMatrix]

example {Ω : Type*} (X : Fin 2 → Fin 2 → Ω → ℝ) (ω : Ω) :
    symmetricMatrix X ω 1 1 = (X 1 1 ω : ℂ) := by
  simp [symmetricMatrix]
