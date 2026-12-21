/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# In-context linear regression: prompt encoding and population risk

The prompt matrix of an in-context linear regression task, with the covariates in the first `d`
rows, the noiseless labels in the last row and a zero masking the query label, and the
in-context population risk of a sequence predictor, as in Zhang, Frei and Bartlett.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.MachineLearning.InContextLearning

-- The arguments `hd`, `hn` and `hf` keep the setting of the linked page; the value does not use
-- them.
set_option linter.unusedVariables false in
/-- **In-context linear regression prompt encoding and population risk.** For positive
`d` and `n`, draw weights from `D_W` and independently draw `n` demonstration covariates
and one query from `D_X`. With `y_i = ⟨w, x_i⟩` and `y_query = ⟨w, x_query⟩`, the prompt is
`E = [x_1 ⋯ x_n x_query; y_1 ⋯ y_n 0] ∈ ℝ^((d+1)×(n+1))`. Covariates occupy columns of the
prompt; the last row contains noiseless dot-product demonstration labels and a zero masking
the query label. The last column is the query. The arbitrary sequence predictor `f θ` has
fixed parameters during both expectations, and its in-context population risk is
`R_ICL(θ) = E_{w ~ D_W} E_{x_1, …, x_n, x_query ~ D_X}[(f_θ(E) - y_query)^2]`, the squared
prediction error against the noiseless query label.

Predictors are assumed measurable so the nonnegative expectation is a population risk.
The risk takes values in the extended nonnegative reals, allowing infinite squared risk
without a moment or integrability assumption. `ENNReal.ofReal` preserves the squared loss
because it is nonnegative.

Sources: R. Zhang, S. Frei and P. L. Bartlett, *Trained transformers learn linear models
in-context*, JMLR 25(49) (2024), Section 3.1, eq. (1), and Section 3.2, eq. (4); J. von Oswald
et al., *Transformers learn in-context by gradient descent*, ICML 2023, PMLR 202, Sections 2
and 3. -/
noncomputable def promptEncodingAndPopulationRisk
    (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) {Θ : Type*}
    (D_W D_X : Measure (Fin d → ℝ))
    [IsProbabilityMeasure D_W] [IsProbabilityMeasure D_X]
    (f : Θ → Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ → ℝ)
    (hf : ∀ θ, Measurable (f θ)) :
    ((Fin d → ℝ) → (Fin (n + 1) → Fin d → ℝ) → Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ) ×
      (Θ → ℝ≥0∞) :=
  let E : (Fin d → ℝ) → (Fin (n + 1) → Fin d → ℝ) → Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ :=
    fun w x r c =>
      if hr : r.val < d then x c ⟨r.val, hr⟩
      else if hc : c.val < n then dotProduct w (x c) else 0
  (E, fun θ => ∫⁻ w, ∫⁻ x : Fin (n + 1) → Fin d → ℝ,
    ENNReal.ofReal ((f θ (E w x) - dotProduct w (x (Fin.last n))) ^ 2)
      ∂(Measure.pi fun _ : Fin (n + 1) => D_X) ∂D_W)

end Cslib.MachineLearning.InContextLearning
