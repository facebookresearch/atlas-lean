/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.OptimalDetectionBoundary

open MeasureTheory ProbabilityTheory Filter Set
open MathlibExt.Probability.Statistics
open WantedExt.Biology.OptimalDetectionBoundaryWanted
open scoped Topology

namespace DomainsTest.Biology.Omics.OptimalDetectionBoundary

example (μ : ℕ → Measure (ℝ × ℝ)) (hμ : ∀ n, regularLaw (μ n))
    (q : ℕ → WithBot ℝ) (hq : ∀ n, nullQuantile (1 / 4) n (q n))
    (hs : Tendsto (fun n => signalStrength (μ n) (consistencyThresholds (μ n) (1 / 8)) /
      detectionRate n) atTop atTop) :
    ∀ᶠ n in atTop, 9 / 10 < (Measure.pi fun _ : Fin n => μ n).real
      {x | q n < maximalThresholdedKendall (List.ofFn x)} := by
  have h := (optimal_detection_boundary (1 / 4) (by norm_num)).1
    (1 / 8) (by norm_num) μ hμ q hq hs
  exact h.eventually (lt_mem_nhds (by norm_num))

example (ψ : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ) (hψ : levelTest (1 / 4) ψ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∃ μ : Measure (ℝ × ℝ),
      regularLaw μ ∧ alternativeLaw μ ∧
      c * detectionRate n ≤ signalStrength μ {η | 0 < signalMass μ η} ∧
      2 / 3 ≤ ∫ x, (1 - ψ n x) ∂(Measure.pi fun _ : Fin n => μ) := by
  obtain ⟨c, hc, h⟩ := (optimal_detection_boundary (1 / 4) (by norm_num)).2
  obtain ⟨μ, hμ, ε, _, he, hb⟩ := h ψ hψ
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb, he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))]
    with n hn hen
  exact ⟨μ n, (hμ n).1, (hμ n).2, hn.1, le_trans (by linarith) hn.2⟩

end DomainsTest.Biology.Omics.OptimalDetectionBoundary
