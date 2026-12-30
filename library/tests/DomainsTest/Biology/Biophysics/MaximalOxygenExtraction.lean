/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.MaximalOxygenExtraction
import Mathlib.Tactic.NormNum

/-!
# Tests for maximal oxygen extraction

For the gamma law with shape $2$ and scale $1$ and the Crone–Renkin extraction with $k = 1$, the
maximal oxygen extraction fraction is $3/4$, the mean transit time is $2$ and its variance is $2$.
For the point mass at a transit time $\mu$, the extraction is at most $Q(\mu)$. With
$\mu = k = 1$, the gamma-law extraction at $\sigma = 1$ is below its value at $\sigma = 1/2$, and as
$\sigma \to 0^{+}$ it tends to $1 - e^{-1}$.
-/

namespace Domains.Biology.Biophysics.MaximalOxygenExtraction

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

example : ∫ τ, (1 - Real.exp (-(1 * τ))) ∂(gammaMeasure 2 (1 : ℝ)⁻¹) = 3 / 4 := by
  rw [(maximalOxygenExtraction_gamma.2.1 2 1 1 two_pos one_pos one_pos).2.2.1]
  rw [Real.rpow_neg (by norm_num)]
  norm_num

example : ∫ τ, τ ∂(gammaMeasure 2 (1 : ℝ)⁻¹) = 2 ∧ variance id (gammaMeasure 2 (1 : ℝ)⁻¹) = 2 := by
  obtain ⟨h1, h2, -⟩ := maximalOxygenExtraction_gamma.2.1 2 1 1 two_pos one_pos one_pos
  exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

example (Q : ℝ → ℝ) (hQ : ConcaveOn ℝ (Ici 0) Q) (hQb : ∀ τ, 0 ≤ τ → 0 ≤ Q τ ∧ Q τ ≤ 1) :
    ∫ τ, Q τ ∂(Measure.dirac (2 : ℝ)) ≤ Q (∫ τ, τ ∂(Measure.dirac (2 : ℝ))) :=
  (maximalOxygenExtraction_gamma.1 (Measure.dirac (2 : ℝ)) Q (by simp)
    (integrable_dirac eNorm_lt_top) hQ hQb).1

-- The extraction as a function of `σ` for `μ = k = 1`.
private noncomputable def oef (σ : ℝ) : ℝ :=
  1 - (1 + (1 : ℝ) * σ ^ 2 / 1) ^ (-((1 : ℝ) ^ 2 / σ ^ 2))

example : oef 1 < oef (1 / 2) :=
  (maximalOxygenExtraction_gamma.2.2 1 1 one_pos one_pos).1 (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0)
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num)

example : Tendsto oef (𝓝[>] 0) (𝓝 (1 - Real.exp (-(1 * 1)))) :=
  (maximalOxygenExtraction_gamma.2.2 1 1 one_pos one_pos).2

end Domains.Biology.Biophysics.MaximalOxygenExtraction
