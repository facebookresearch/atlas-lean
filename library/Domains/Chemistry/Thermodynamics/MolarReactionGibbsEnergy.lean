/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Thermodynamics.RelativeActivityPotential
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Molar reaction Gibbs energy at zero inner potential

For finitely many species with real stoichiometric numbers `ν i` and standard chemical
potentials `μ₀ i T`, the molar reaction Gibbs energy at activities `a` is
`ΔrG ν T a = ∑ i, ν i * (μ₀ i T + R * T * Real.log (a i))`, its standard value is
`ΔrG₀ ν T = ∑ i, ν i * μ₀ i T`, and the affinity is `A ν T a = -ΔrG ν T a`. Each summand of
`ΔrG` is the neutral-species potential of `electrochemicalPotential_neutral`. At positive
temperature and `R > 0`, the activity inferred by `relativeActivity` at zero inner potential
from a given potential `μ i` returns that potential, so `ΔrG` is `∑ i, ν i * μ i` there.
-/

@[expose] public section

namespace WantedExt.Chemistry

open Domains.Chemistry.Thermodynamics.RelativeActivityPotential

/-- **Molar reaction Gibbs energy at zero inner potential, its standard value and the affinity.**
Molar reaction Gibbs energy, its standard value, and reaction affinity for finitely many
species. The real stoichiometric numbers `ν i` are positive for products and negative for
reactants. The fixed functions `μ₀ i T` specify the chosen standard chemical potentials.

The requested functions `ΔrG`, `ΔrG₀`, and `A` are in J mol⁻¹, per unit advancement of the
reaction as written. At positive temperature, `ΔrG = ∑ i, ν i * μ i`, with each activity
inferred by the existing `relativeActivity` at zero inner potential (the electrical term
vanishes). The standard value is `ΔrG₀ = ∑ i, ν i * μ₀ i T`; its arguments encode dependence
only on temperature and the fixed standard states for a fixed reaction. Scaling every `ν i`
by a real `c` scales both energies by `c`, and `A = -ΔrG`.

Finiteness makes the species sums explicit. `hR`, positive temperature, and positive activities
are the physical domain of the imported activity model; the standard sum is defined for all
real temperatures.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition,
§11.8.1, Eqs. (11.8.2)–(11.8.3), and §11.7, Eqs. (11.7.1)–(11.7.3) and the definition of
reaction affinity. -/
@[nolint defsWithUnderscore]
noncomputable def molarReaction_gibbsEnergy (ι : Type*) [Fintype ι]
    (μ₀ : ι → ℝ → ℝ) (R : ℝ) (hR : 0 < R) :
    {G : ((ι → ℝ) → ℝ → (ι → ℝ) → ℝ) ×
        ((ι → ℝ) → ℝ → ℝ) × ((ι → ℝ) → ℝ → (ι → ℝ) → ℝ) //
      let ΔrG := G.1
      let ΔrG₀ := G.2.1
      let A := G.2.2
      (∀ (ν μ : ι → ℝ) (T : ℝ), 0 < T →
        ΔrG ν T (fun i => relativeActivity (μ i) (μ₀ i T) R T 0 0 0) =
          ∑ i, ν i * μ i) ∧
      (∀ (ν : ι → ℝ) (T : ℝ), ΔrG₀ ν T = ∑ i, ν i * μ₀ i T) ∧
      (∀ (ν a : ι → ℝ) (T c : ℝ), 0 < T → (∀ i, 0 < a i) →
        ΔrG (fun i => c * ν i) T a = c * ΔrG ν T a ∧
          ΔrG₀ (fun i => c * ν i) T = c * ΔrG₀ ν T) ∧
      (∀ (ν a : ι → ℝ) (T : ℝ), 0 < T → (∀ i, 0 < a i) →
        A ν T a = -ΔrG ν T a)} :=
  ⟨(fun ν T a => ∑ i, ν i * (μ₀ i T + R * T * Real.log (a i)),
    fun ν T => ∑ i, ν i * μ₀ i T,
    fun ν T a => -∑ i, ν i * (μ₀ i T + R * T * Real.log (a i))), by
    dsimp only
    refine ⟨fun ν μ T hT => ?_, fun ν T => rfl, fun ν a T c _ _ => ⟨?_, ?_⟩,
      fun ν a T _ _ => rfl⟩
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
      rw [relativeActivity, Real.log_exp]
      field_simp
      push_cast
      ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring⟩

end WantedExt.Chemistry
