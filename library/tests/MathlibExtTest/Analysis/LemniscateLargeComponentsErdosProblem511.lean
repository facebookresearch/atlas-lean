/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LemniscateLargeComponentsErdosProblem511

open MathlibExt.Analysis.LemniscateLargeComponentsErdosProblem511Wanted

-- The refutation yields a positive diameter threshold and simultaneous witnesses for three
-- distinct components of the same monic polynomial.
example :
    ∃ c : ℝ, 1 < c ∧ ∃ f : Polynomial ℂ, f.Monic ∧ ∃ S : Finset ℂ,
      3 ≤ S.card ∧
      (∀ z ∈ S, z ∈ closedLemniscate f) ∧
      (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
        connectedComponentIn (closedLemniscate f) z ≠ connectedComponentIn (closedLemniscate f) w) ∧
      (∀ z ∈ S, c < Metric.diam (connectedComponentIn (closedLemniscate f) z)) := by
  classical
  have h := boundedLargeLemniscateComponents_refuted
  unfold boundedLargeLemniscateComponents at h
  push Not at h
  obtain ⟨c, hc, hw⟩ := h
  obtain ⟨f, hf, S, hmem, hsep, hdiam, hcard⟩ := hw 2
  exact ⟨c, hc, f, hf, S, hcard, hmem, hsep, hdiam⟩
