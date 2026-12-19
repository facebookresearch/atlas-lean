/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraSpectrumNonconvexBeforeSaturation

/-!
# Tests for spectrum nonconvexity before saturation

The examples exercise two epochs with four lineages, three epochs with six lineages,
and the consequence that a convex spectrum image cannot precede the least saturating count.
They use
Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.spectrum_nonconvex_before_saturation.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Theorem 8.
-/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent

namespace PiecewiseSpectraSpectrumNonconvexBeforeSaturation

open Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

example {κ : ℕ}
    (hκ : IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet 4 q ⊆ spectrumSet 4 l} κ)
    (hlt : 2 < κ) : ¬ Convex ℝ (spectrumSet 4 2) :=
  spectrum_nonconvex_before_saturation (by decide) (by decide) hκ hlt

example {κ : ℕ}
    (hκ : IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet 6 q ⊆ spectrumSet 6 l} κ)
    (hlt : 3 < κ) : ¬ Convex ℝ (spectrumSet 6 3) :=
  spectrum_nonconvex_before_saturation (by decide) (by decide) hκ hlt

example {n k κ : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hκ : IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} κ)
    (hconvex : Convex ℝ (spectrumSet n k)) : κ ≤ k := by
  by_contra h
  exact spectrum_nonconvex_before_saturation hn hk hκ (lt_of_not_ge h) hconvex

end PiecewiseSpectraSpectrumNonconvexBeforeSaturation

end DomainsTest.Biology.PopulationGenetics.Coalescent
