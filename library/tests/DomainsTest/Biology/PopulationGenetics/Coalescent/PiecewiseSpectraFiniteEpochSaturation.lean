/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraFiniteEpochSaturation

/-!
# Finite epoch saturation checks

Examples derive attainment for eight-epoch histories at four lineages and
least-count bounds at five lineages, including exclusion of two-epoch saturation.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Propositions 1–6, Theorem 8 and Appendix, Lemma 9.
-/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraFiniteEpochSaturation

open Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

example : ∃ k : ℕ, 2 ≤ k ∧ k ≤ 7 ∧ spectrumSet 4 8 ⊆ spectrumSet 4 k := by
  obtain ⟨k, hk, hlo, hhi⟩ := finite_epoch_saturation (n := 4) (by decide)
  exact ⟨k, hlo, hhi, hk.1.2 8 (by decide)⟩

example : ∃ k : ℕ, 3 ≤ k ∧ k ≤ 9 ∧
    (∀ q, 0 < q → spectrumSet 5 q ⊆ spectrumSet 5 k) ∧
    (∀ l, 0 < l → (∀ q, 0 < q → spectrumSet 5 q ⊆ spectrumSet 5 l) → k ≤ l) := by
  obtain ⟨k, hk, hlo, hhi⟩ := finite_epoch_saturation (n := 5) (by decide)
  exact ⟨k, hlo, hhi, hk.1.2, fun l hl hs => hk.2 ⟨hl, hs⟩⟩

example : ¬ (∀ q, 0 < q → spectrumSet 5 q ⊆ spectrumSet 5 2) := by
  intro hs
  obtain ⟨k, hk, hlo, _⟩ := finite_epoch_saturation (n := 5) (by decide)
  have hle : k ≤ 2 := hk.2 ⟨by decide, hs⟩
  omega

end DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraFiniteEpochSaturation
