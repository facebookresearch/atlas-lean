/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.JarzynskiEqualityMeasurePreservingFlow
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Free-energy perturbation in an instantaneous switch

The initial and final energies are evaluated at the same phase point. Tilting Liouville
measure by the initial log weight incorporates the canonical normalization into the measure.
-/

namespace StatisticalMechanics

open MeasureTheory Real
open WantedExt.Biology.Biophysics.JarzynskiEqualityWanted (PhaseSpace)

/-- For any reference measure `μ`, real energies `H₀, H₁` and real `β`, suppose the two
partition integrals `Zᵢ = ∫ exp (-β * Hᵢ) dμ` are finite and positive. Under the probability
law with density `exp (-β * H₀) / Z₀` relative to `μ`, the log of the mean of
`exp (-β * (H₁ - H₀))` equals `log Z₁ - log Z₀`.

Source: [C. Jarzynski, *A nonequilibrium equality for free energy differences*
(arXiv:cond-mat/9610209v1, pp. 3–4, Eq. (5))][jarzynski1996fep] for the classical setting.
The log identity for arbitrary reference measure and real `β` is derived here. -/
private theorem log_integral_exp_energy_change {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (H₀ H₁ : Γ → ℝ) (β : ℝ) (hZ₀ : 0 < ∫ z, exp (-β * H₀ z) ∂μ)
    (hZ₁ : 0 < ∫ z, exp (-β * H₁ z) ∂μ) :
    log (∫ z, exp (-β * (H₁ z - H₀ z)) ∂(μ.tilted (fun z => -β * H₀ z))) =
      log (∫ z, exp (-β * H₁ z) ∂μ) - log (∫ z, exp (-β * H₀ z) ∂μ) := by
  have hweight : (fun z => -β * H₀ z) + (fun z => -β * (H₁ z - H₀ z)) =
      (fun z => -β * H₁ z) := by
    funext z
    rw [Pi.add_apply, ← mul_add, add_comm, sub_add_cancel]
  rw [integral_exp_tilted (fun z => -β * H₀ z) (fun z => -β * (H₁ z - H₀ z)), hweight,
    log_div hZ₁.ne' hZ₀.ne']

/-- On the classical phase space of `d` position and `d` momentum coordinates with Liouville
volume, take two real Hamiltonians `H₀, H₁` and inverse temperature `β > 0`. Suppose both
partition integrals `Zᵢ = ∫ exp (-β * Hᵢ)` are finite and positive. Positivity of each real
integral also enforces integrability, since the integral of a nonintegrable function in Lean
is zero.

Write `Fᵢ = -β⁻¹ * log Zᵢ`. For an instantaneous switch, `F₁ - F₀` is `-β⁻¹` times the
logarithm of the expectation of `exp (-β * (H₁ - H₀))` under the initial canonical law,
whose density is `exp (-β * H₀) / Z₀`. The hypothesis `_hβ` retains the physical temperature
range; the calculation only uses the two positive partition integrals.

Source: [C. Jarzynski, *A nonequilibrium equality for free energy differences*
(arXiv:cond-mat/9610209v1, pp. 3–4, Eq. (5) and preceding paragraph)][jarzynski1996fep]. -/
public theorem instantaneous_switching_free_energy_perturbation {d : ℕ}
    (H₀ H₁ : PhaseSpace d → ℝ) (β : ℝ) (_hβ : 0 < β)
    (hZ₀ : 0 < ∫ z, exp (-β * H₀ z)) (hZ₁ : 0 < ∫ z, exp (-β * H₁ z)) :
    let F := fun H : PhaseSpace d → ℝ => -β⁻¹ * log (∫ z, exp (-β * H z))
    let μ₀ := volume.tilted (fun z => -β * H₀ z)
    F H₁ - F H₀ = -β⁻¹ * log (∫ z, exp (-β * (H₁ z - H₀ z)) ∂μ₀) := by
  dsimp only
  rw [log_integral_exp_energy_change volume H₀ H₁ β hZ₀ hZ₁, mul_sub]

end StatisticalMechanics
