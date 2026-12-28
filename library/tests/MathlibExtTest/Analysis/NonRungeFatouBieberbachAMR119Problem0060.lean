/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NonRungeFatouBieberbachAMR119Problem0060

namespace MathlibExtTest.Analysis.NonRungeFatouBieberbachAMR119Problem0060

open MathlibExt.Analysis.NonRungeFatouBieberbachAMR119Problem0060Wanted
open MathlibExt.Analysis.SeveralComplexVariablesShared

-- The same positive error bound separates two values of the witness function on the compact set.
example : ∃ Ω : Set (Fin 2 → ℂ), IsFatouBieberbachDomain 2 Ω ∧
    ∃ f : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ f Ω ∧
      ∃ K ⊆ Ω, IsCompact K ∧ ∃ ε > 0,
        (∃ z ∈ K, ∃ w ∈ K, ε ≤ ‖f w - f z‖) ∧
        ∀ p : MvPolynomial (Fin 2) ℂ, ∃ z ∈ K, ε ≤ ‖f z - MvPolynomial.eval z p‖ := by
  obtain ⟨Ω, hΩ, h⟩ := nonRungeFatouBieberbachDomainExists_holds
  unfold IsRunge at h
  push Not at h
  obtain ⟨f, hf, K, hK, hc, ε, hε, hp⟩ := h
  obtain ⟨z, hz, _⟩ := hp 0
  obtain ⟨w, hw, hgap⟩ := hp (MvPolynomial.C (f z))
  refine ⟨Ω, hΩ, f, hf, K, hK, hc, ε, hε, ⟨z, hz, w, hw, ?_⟩, hp⟩
  simpa only [MvPolynomial.eval_C] using hgap

end MathlibExtTest.Analysis.NonRungeFatouBieberbachAMR119Problem0060
