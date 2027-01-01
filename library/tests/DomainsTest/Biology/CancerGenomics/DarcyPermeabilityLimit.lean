/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MeasureTheory Filter Topology Set
open scoped ENNReal

-- The same subsequence gives a zero-velocity solution with the stronger nutrient test space
-- and convergence of the pressure's second weak derivatives at the original exponent.
example {Ω : Set (E 3)} {T : ℝ} {M : Model 3} {χ : ℝ} {C : ℝ≥0∞}
    (hΩ : IsBoundedC3Domain Ω) (hT : 0 < T) (hM : DataAssumptions M Ω T)
    (hΓ : ∀ t x, M.Γv t x = 0) (hχ : CoefficientAssumptions M χ) (W : Family M χ Ω T C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (φ μ σ p : ℝ → E 3 → ℝ)
      (L : RegularWeakSolution M 0 χ 0 Ω T 2 2 2 (8 / 5) (8 / 7) φ μ σ p fun _ _ _ => 0),
      IsWeakTimeDerivDual 2 2 Ω T σ M.σ₀ L.σt ∧
      ∀ i : Fin 3, TendstoAgainstTest Ω T (fun j => (W.sol (ns j)).Dp (Pi.single i 2))
        (L.Dp (Pi.single i 2)) := by
  obtain ⟨ns, hns, φ, μ, σ, p, L, -, -, -, -, -, -, -, hd, -⟩ :=
    tendsto_vanishingPermeability Ω hΩ T hT M hM hΓ χ hχ W.K W.b W.hK W.hb W.hK0 W.hb0
      W.φ W.μ W.nutrient W.p W.velocity W.sol C W.finite W.bounded
  exact ⟨ns, hns, φ, μ, σ, p, L, L.σ_time, fun i => hd (Pi.single i 2) (by simp)⟩
