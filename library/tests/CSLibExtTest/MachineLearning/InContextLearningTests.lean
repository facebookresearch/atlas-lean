/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InContextLearning

/-!
# In-context learning prompt and risk tests

The four defining properties of the prompt matrix (covariate rows, label row, masked corner) and
the risk formula hold by unfolding; the entries are checked for `d = n = 1`, and the risk of a
constant predictor is computed when the task prior is the point mass at zero.
-/

namespace Cslib.MachineLearning.InContextLearning

open MeasureTheory
open scoped ENNReal

variable {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {Θ : Type*} (D_W D_X : Measure (Fin d → ℝ))
  [IsProbabilityMeasure D_W] [IsProbabilityMeasure D_X]
  (f : Θ → Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ → ℝ) (hf : ∀ θ, Measurable (f θ))

/-- The covariates fill the first `d` rows. -/
example (w : Fin d → ℝ) (x : Fin (n + 1) → Fin d → ℝ) (k : Fin d) (j : Fin (n + 1)) :
    (promptEncodingAndPopulationRisk d n hd hn D_W D_X f hf).1 w x k.castSucc j = x j k := by
  simp [promptEncodingAndPopulationRisk]

/-- The last row holds the demonstration labels. -/
example (w : Fin d → ℝ) (x : Fin (n + 1) → Fin d → ℝ) (i : Fin n) :
    (promptEncodingAndPopulationRisk d n hd hn D_W D_X f hf).1 w x (Fin.last d) i.castSucc =
      dotProduct w (x i.castSucc) := by
  simp [promptEncodingAndPopulationRisk]

/-- The query label is masked by zero. -/
example (w : Fin d → ℝ) (x : Fin (n + 1) → Fin d → ℝ) :
    (promptEncodingAndPopulationRisk d n hd hn D_W D_X f hf).1 w x (Fin.last d) (Fin.last n) =
      0 := by
  simp [promptEncodingAndPopulationRisk]

/-- The risk is the iterated expectation of the squared query error. -/
example (θ : Θ) :
    (promptEncodingAndPopulationRisk d n hd hn D_W D_X f hf).2 θ =
      ∫⁻ w, ∫⁻ x : Fin (n + 1) → Fin d → ℝ,
        ENNReal.ofReal
          ((f θ ((promptEncodingAndPopulationRisk d n hd hn D_W D_X f hf).1 w x) -
            dotProduct w (x (Fin.last n))) ^ 2)
          ∂(Measure.pi fun _ : Fin (n + 1) => D_X) ∂D_W :=
  rfl

/-- For `d = n = 1` the prompt is `[x₀ x_query; w x₀ 0]`. -/
example (D : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure D]
    (f : Unit → Matrix (Fin 2) (Fin 2) ℝ → ℝ) (hf : ∀ θ, Measurable (f θ))
    (w : Fin 1 → ℝ) (x : Fin 2 → Fin 1 → ℝ) :
    let E := (promptEncodingAndPopulationRisk 1 1 le_rfl le_rfl D D f hf).1 w x
    E 0 0 = x 0 0 ∧ E 0 1 = x 1 0 ∧ E 1 0 = w 0 * x 0 0 ∧ E 1 1 = 0 := by
  simp [promptEncodingAndPopulationRisk, dotProduct]

/-- A constant predictor `c` has risk `c ^ 2` when the task prior is the point mass at zero
and the covariate law is a point mass. -/
example (c : ℝ) (x₀ : Fin 1 → ℝ) :
    (promptEncodingAndPopulationRisk 1 1 le_rfl le_rfl (Measure.dirac 0) (Measure.dirac x₀)
      (fun (_ : Unit) _ => c) (fun _ => measurable_const)).2 () = ENNReal.ofReal (c ^ 2) := by
  simp [promptEncodingAndPopulationRisk, dotProduct, lintegral_dirac]

end Cslib.MachineLearning.InContextLearning
