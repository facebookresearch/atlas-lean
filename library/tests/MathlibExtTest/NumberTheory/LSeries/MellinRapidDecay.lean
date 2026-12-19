/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.LSeries.MellinRapidDecay

/-! Tests for `MathlibExt.NumberTheory.LSeries.MellinRapidDecay`. -/

open Set MetaMathlibExt.OesterleFundamentalIdentity

namespace MathlibExtTest.MellinRapidDecay

example (φ : ℝ → ℂ)
    (hφ : ∀ σ : ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun u : ℝ ↦ Real.exp (-σ * u) • φ (Real.exp (-u)))
    (hdec : ∀ (j : ℕ) (σ₁ σ₂ : ℝ), ∃ C : ℝ, ∀ σ ∈ Icc σ₁ σ₂, ∀ u : ℝ,
      ‖iteratedDeriv j (fun u : ℝ ↦ Real.exp (-σ * u) • φ (Real.exp (-u))) u‖ ≤
        C * (1 + u ^ 2)⁻¹) :
    RapidDecayInStrips (mellin φ) Set.univ :=
  MetaMathlibExt.rapidDecayInStrips_mellin_of_iteratedDeriv_le φ hφ hdec

-- The hypotheses hold for `φ = 0`.
example : RapidDecayInStrips (mellin (fun _ : ℝ ↦ (0 : ℂ))) Set.univ :=
  MetaMathlibExt.rapidDecayInStrips_mellin_of_iteratedDeriv_le _
    (fun _ ↦ by simpa using contDiff_const)
    (fun _ _ _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩)

end MathlibExtTest.MellinRapidDecay
