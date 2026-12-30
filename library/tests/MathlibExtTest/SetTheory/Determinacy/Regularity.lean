/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Determinacy.Regularity

open Set MeasureTheory MathlibExt.SetTheory.Determinacy MathlibExt.SetTheory.DeterminacyWanted

namespace MathlibExtTest.SetTheory.Determinacy.Regularity

-- An unconditional example: both boundary payoffs are determined, and preimages preserve them.
example {S : Set (ℕ → ℕ)} (hS : S ∈ ({∅, univ} : Set (Set (ℕ → ℕ))))
    (μ : Measure (ℕ → ℕ)) [SigmaFinite μ] : NullMeasurableSet S μ := by
  apply nullMeasurableSet_of_determined (hS := hS) (μ := μ)
  · rintro f _ B (rfl | rfl) <;> simp
  · rintro B (rfl | rfl)
    · exact determined_of_isOpen isOpen_empty
    · exact determined_of_isOpen isOpen_univ

-- The completion supplies an actual Borel subset agreeing almost everywhere, also after
-- Borel substitution and without assuming that the measure is finite or atomless.
example {Γ : Set (Set (ℕ → ℕ))}
    (hΓ : ∀ f : (ℕ → ℕ) → ℕ → ℕ, Measurable f → ∀ B ∈ Γ, f ⁻¹' B ∈ Γ)
    (hdet : ∀ B ∈ Γ, Determined B) {S : Set (ℕ → ℕ)} (hS : S ∈ Γ)
    {f : (ℕ → ℕ) → ℕ → ℕ} (hf : Measurable f) (μ : Measure (ℕ → ℕ)) [SigmaFinite μ] :
    ∃ B ⊆ f ⁻¹' S, MeasurableSet B ∧ B =ᵐ[μ] f ⁻¹' S :=
  (nullMeasurableSet_of_determined hΓ hdet (hΓ f hf S hS) μ).exists_measurable_subset_ae_eq

end MathlibExtTest.SetTheory.Determinacy.Regularity
