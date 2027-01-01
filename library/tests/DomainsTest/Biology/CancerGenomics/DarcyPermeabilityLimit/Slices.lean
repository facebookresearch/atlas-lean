/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Slices

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MeasureTheory Filter Set Topology
open scoped ENNReal

-- The two pressure bounds apply to a single family of derivative witnesses.
example {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω) {T : ℝ}
    (p : ℕ → ℝ → E 3 → ℝ) (D : ℕ → (Fin 3 → ℕ) → ℝ → E 3 → ℝ)
    (h₁ : ∀ n, IsBochnerSobolev 1 2 (8 / 5) Ω T (p n) (D n))
    (h₂ : ∀ n, IsBochnerSobolev 2 2 (8 / 7) Ω T (p n) (D n))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hb₁ : ∀ n, bochnerSobolevNorm 1 2 (8 / 5) Ω T (D n) ≤ C)
    (hb₂ : ∀ n, bochnerSobolevNorm 2 2 (8 / 7) Ω T (D n) ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ u G,
      FieldLimit (volume.restrict (Ioo 0 T)) (volume.restrict Ω) (p ∘ ns) u ∧
      IsBochnerSobolev 1 2 (8 / 5) Ω T u G ∧ IsBochnerSobolev 2 2 (8 / 7) Ω T u G := by
  have h : 1 < (8 / 7 : ℝ≥0∞) := by
    rw [← not_le, ENNReal.div_le_iff (by simp) (by simp)]
    norm_num
  have h' : (8 / 7 : ℝ≥0∞) ≤ 2 := by rw [ENNReal.div_le_iff (by simp) (by simp)]; norm_num
  obtain ⟨ns, hns, u, G, hu, -, hG, hd⟩ := extract_witnesses hΩ h h' h₂ hC hb₂
  refine ⟨ns, hns, u, G, hu, hd 1 (by decide) _ _ ?_ hC h₁ hb₁, hG⟩
  exact le_of_lt (by rw [← not_le, ENNReal.div_le_iff (by simp) (by simp)]; norm_num)
