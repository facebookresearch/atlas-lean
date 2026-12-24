/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.Ell2DecouplingConstant

/-!
# Tests for the ℓ² decoupling constant

The origin lies on the truncated paraboloid; the frequency neighborhood is empty at a
nonpositive radius; every canonical cap lies in the neighborhood. The decoupling constant is at
most every admissible constant, and it is `∞` when no positive constant is admissible.
-/

open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.Analysis.Fourier.Ell2DecouplingConstant

open MathlibExt.Analysis.Ell2DecouplingConstantWanted

example (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ truncatedParaboloid d :=
  ⟨0, fun i => by simp, fun i => by split_ifs <;> simp⟩

example (d : ℕ) {δ : ℝ} (hδ : δ ≤ 0) : frequencyNeighborhood d δ = ∅ :=
  Metric.thickening_of_nonpos hδ _

example (d : ℕ) (δ : ℝ) (a : EuclideanSpace ℝ (Fin (d - 1))) :
    canonicalCap d δ a ⊆ frequencyNeighborhood d δ :=
  Set.inter_subset_left

/-- The decoupling constant is at most every positive constant for which the inequality holds. -/
example (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1 / 2) (p : ℝ≥0∞) (hp : 2 ≤ p)
    (Θ : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (hcap : ∀ θ ∈ Θ, ∃ a : EuclideanSpace ℝ (Fin (d - 1)), θ = canonicalCap d δ a)
    (hmeas : ∀ θ ∈ Θ, MeasurableSet θ)
    (hcover : frequencyNeighborhood d δ ⊆ {x | ∃ θ ∈ Θ, x ∈ θ}) {D : ℝ} (hD : 0 < D)
    (hineq : ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      tsupport (SchwartzMap.fourierTransformCLM ℂ f : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
          frequencyNeighborhood d δ →
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume ≤
          ENNReal.ofReal D *
            (∑ θ ∈ Θ, (eLpNorm (fourierPiece d θ f) p volume) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) :
    (ell2DecouplingConstant d hd δ hδ p hp Θ hcap hmeas hcover).1 ≤ ENNReal.ofReal D := by
  rw [(ell2DecouplingConstant d hd δ hδ p hp Θ hcap hmeas hcover).2]
  exact sInf_le ⟨D, ⟨hD, hineq⟩, rfl⟩

/-- When no positive constant makes the inequality hold, the decoupling constant is `∞`. -/
example (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1 / 2) (p : ℝ≥0∞) (hp : 2 ≤ p)
    (Θ : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (hcap : ∀ θ ∈ Θ, ∃ a : EuclideanSpace ℝ (Fin (d - 1)), θ = canonicalCap d δ a)
    (hmeas : ∀ θ ∈ Θ, MeasurableSet θ)
    (hcover : frequencyNeighborhood d δ ⊆ {x | ∃ θ ∈ Θ, x ∈ θ})
    (hnone : ∀ D : ℝ, 0 < D → ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      tsupport (SchwartzMap.fourierTransformCLM ℂ f : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
          frequencyNeighborhood d δ ∧
        ENNReal.ofReal D *
            (∑ θ ∈ Θ, (eLpNorm (fourierPiece d θ f) p volume) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) <
          eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume) :
    (ell2DecouplingConstant d hd δ hδ p hp Θ hcap hmeas hcover).1 = ∞ := by
  rw [(ell2DecouplingConstant d hd δ hδ p hp Θ hcap hmeas hcover).2, sInf_eq_top]
  rintro _ ⟨D, ⟨hD, hineq⟩, rfl⟩
  obtain ⟨f, hf, hlt⟩ := hnone D hD
  exact absurd (hineq f hf) (not_le.mpr hlt)

end MathlibExtTest.Analysis.Fourier.Ell2DecouplingConstant
