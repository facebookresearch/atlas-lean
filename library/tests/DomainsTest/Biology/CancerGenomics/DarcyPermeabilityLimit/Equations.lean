/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Equations

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

-- The normalized pressure and its test limit refer to the same representative.
example {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω) {T : ℝ}
    {p : ℕ → ℝ → E 3 → ℝ} {q : ℝ → E 3 → ℝ}
    (h : FieldLimit (volume.restrict (Ioo 0 T)) (volume.restrict Ω) p q)
    (hp : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), (∫ x in Ω, p n t x) = 0) :
    TendstoAgainstTest Ω T p q ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), (∫ x in Ω, q t x) = 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  exact ⟨h.against, h.mean_zero hp⟩
