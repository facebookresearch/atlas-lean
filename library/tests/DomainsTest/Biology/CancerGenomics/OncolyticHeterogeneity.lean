/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CancerGenomics.OncolyticHeterogeneity

/-!
# Tests for the moment-generating-function reduction of the oncolytic virus model

For the shifted gamma susceptibility, the initial mean susceptibility is the gamma mean
$\eta + k/s$; and for any admissible initial distribution, the mean susceptibility has a
nonpositive derivative.
-/

open MeasureTheory Real Set
open Domains.Biology.CancerGenomics.OncolyticHeterogeneity

namespace DomainsTest.Biology.CancerGenomics.OncolyticHeterogeneity

variable {γ δ X₀ : ℝ} {x : ℝ → ℝ → ℝ} {Y q : ℝ → ℝ}

-- With the shifted gamma susceptibility, the initial mean susceptibility is `η + k / s`.
example {η k s : ℝ} (hη : 0 ≤ η) (hk : 0 < k) (hs : 0 < s)
    (hsol : IsSolution γ δ X₀ (Ici η) (fun b ↦ ProbabilityTheory.gammaPDFReal k s (b - η)) x Y)
    (hq0 : q 0 = 0) (hqc : ContinuousOn q (Ici 0))
    (hq : ∀ t > 0, HasDerivAt q (-(Y t / ((∫ b in Ici η, x t b) + Y t))) t) :
    (∫ b in Ici η, b * x 0 b) / (∫ b in Ici η, x 0 b) = η + k / s := by
  have h := (gamma_reduction hη hk hs hsol hq0 hqc hq).2.1 0 le_rfl
  simpa [hq0] using h

-- For any admissible initial distribution, the mean susceptibility does not increase.
example {B : Set ℝ} {p₀ : ℝ → ℝ} (hB : MeasurableSet B) (hB0 : B ⊆ Ici 0)
    (hp₀ : ∀ β ∈ B, 0 ≤ p₀ β) (hp₀1 : ∫ β in B, p₀ β = 1) {ε : ℝ} (hε : 0 < ε)
    (hMε : IntegrableOn (fun β ↦ exp (ε * β) * p₀ β) B) (hsol : IsSolution γ δ X₀ B p₀ x Y)
    (hq0 : q 0 = 0) (hqc : ContinuousOn q (Ici 0))
    (hq : ∀ t > 0, HasDerivAt q (-(Y t / ((∫ b in B, x t b) + Y t))) t) {t : ℝ} (ht : 0 < t) :
    ∃ e ≤ 0, HasDerivAt (fun t ↦ (∫ b in B, b * x t b) / ∫ b in B, x t b) e t := by
  obtain ⟨-, -, -, -, h5⟩ := mgf_reduction hB hB0 hp₀ hp₀1 hε hMε hsol hq0 hqc hq
  exact ⟨_, (h5 t ht).2.2, (h5 t ht).1⟩

end DomainsTest.Biology.CancerGenomics.OncolyticHeterogeneity
