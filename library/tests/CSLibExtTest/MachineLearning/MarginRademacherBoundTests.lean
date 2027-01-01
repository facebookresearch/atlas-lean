/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MarginRademacherBound

/-!
# Tests for the fixed-margin Rademacher bounds

* At the margin $1$, the margin losses are no more complex than the class on any sample with
  labels $\pm 1$.
* At the margin $\frac12$, the complexity term of the bound is $4 R_m(H)$.

The examples assume a pointwise bounded class; the second also assumes a probability measure on
$\alpha \times \mathbb R$ with labels $|y| \le 1$ almost surely, a measurable pointwise separable
class with integrable empirical complexity, $m > 0$ and $\delta > 0$.
-/

namespace CSLibExtTest.MachineLearning.MarginRademacherBound

open MeasureTheory Real Set Cslib.MachineLearning.Rademacher
open MathlibExt.Probability.UniformLawsWanted (PointwiseSeparable)

/-- At the margin $1$, with labels $\pm 1$, the margin losses are no more complex than the class. -/
example {α ι : Type*} {H : ι → α → ℝ} (hbdd : ∀ x, BddAbove (range fun i ↦ |H i x|)) {n : ℕ}
    (S : Fin n → α × ℝ) (hS : ∀ k, (S k).2 = 1 ∨ (S k).2 = -1) :
    rademacherComplexity (sampleValues (range (marginLoss 1 H)) S) ≤
      rademacherComplexity (sampleValues (range H) fun k ↦ (S k).1) := by
  have h := rademacherComplexity_marginLoss_le hbdd one_pos S fun k ↦ by
    rcases hS k with h | h <;> simp [h]
  simpa using h

/-- At the margin $1/2$, the complexity term of the bound is $4 R_m(H)$. -/
example {α ι : Type*} [MeasurableSpace α] (D : Measure (α × ℝ)) [IsProbabilityMeasure D]
    (hy : ∀ᵐ z ∂D, |z.2| ≤ 1) {H : ι → α → ℝ} (hH : ∀ i, Measurable (H i))
    (hsep : PointwiseSeparable H) (hbdd : ∀ x, BddAbove (range fun i ↦ |H i x|)) {m : ℕ}
    (hm : 0 < m) (hR : Integrable (fun T : Fin m → α ↦ rademacherComplexity
      (sampleValues (range H) T)) (Measure.pi fun _ ↦ D.map Prod.fst)) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real {S | ∀ i, D.real {z | z.2 * H i z.1 ≤ 0} ≤
      (m : ℝ)⁻¹ * ∑ k, ramp (1 / 2) ((S k).2 * H i (S k).1) +
        4 * populationRademacher (D.map Prod.fst) H m + √(log (1 / δ) / (2 * m))} := by
  have h := measureReal_forall_margin_le_populationRademacher D hy hH hsep hbdd hm hR
    (ρ := 1 / 2) (by norm_num) hδ
  norm_num at h ⊢
  exact h

end CSLibExtTest.MachineLearning.MarginRademacherBound
