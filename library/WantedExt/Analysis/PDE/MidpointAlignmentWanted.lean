/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.MidpointAlignment
public import MathlibExt.Geometry.Spherical.AngleMetric
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Local stability of perfect alignment in the spherical midpoint kinetic model
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductGeometry Metric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped NNReal ENNReal

namespace MidpointAlignment

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : V) 1

/-- **Local stability of perfect alignment on the unit two-sphere.**
For a Markov collision kernel on pairs of directions, suppose non-antipodal inputs collide at
the normalized sum and antipodal inputs have output law supported on their common equator.
There are constants `C₁, η > 0` such that for every weakly continuous probability solution `ρ`
of the unit-rate gain-minus-loss equation and every `x₀` with `W₂(ρ₀,δₓ₀) < η`, there is one
direction `x∞` with `W₂(ρₜ,δₓ∞) ≤ C₁ W₂(ρ₀,δₓ₀) exp(-t/4)` at every nonnegative time.
The transport distance uses squared great-circle distance; `x∞` is not required to equal `x₀`.
Sources: Degond, Frouvelle & Raoul, *Local stability of perfect alignment for a spatially
homogeneous kinetic model*, arXiv:1403.5233v2, Assumption 3.1, (10), Theorem 3.2. -/
theorem_wanted local_stability_of_perfect_alignment (K : Kernel (S × S) S) :
    let W := fun (μ : ProbabilityMeasure S) (x : S) ↦
      @wasserstein S (sphereAngleMetricSpace V).toPseudoEMetricSpace _ 2 μ
        ⟨Measure.dirac x, inferInstance⟩
    IsMarkovKernel K → IsMidpointKernel K →
    ∃ C₁ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (ρ : C(ℝ≥0, ProbabilityMeasure S)), IsSolution K ρ →
      ∀ x₀ : S, W (ρ 0) x₀ < ENNReal.ofReal η → ∃ xLimit : S, ∀ t : ℝ≥0,
        W (ρ t) xLimit ≤ ENNReal.ofReal C₁ * W (ρ 0) x₀ * ENNReal.ofReal (Real.exp (-(t : ℝ) / 4))

end MidpointAlignment
