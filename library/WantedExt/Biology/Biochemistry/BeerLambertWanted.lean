/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PhyslibExt.Chemistry.SolutionComposition

/-!
# Beer–Lambert law and additivity of absorbance

The model gives the blank-corrected transmitted power for one species or for a finite
mixture of independently absorbing species.
-/

namespace WantedExt.Biology.Biochemistry.BeerLambert

open scoped BigOperators
open Chemistry.SolutionComposition (molarity)

/-- The Beer–Lambert model gives positive blank-corrected transmitted power `Pₜ` for
monochromatic light of positive incident power `P₀` in a homogeneous, isotropic solution.
The path length `b` is nonnegative. There are `n ≥ 1` independently absorbing species,
with nonnegative fixed molar absorptivities `ε i` and nonnegative molar concentrations
`C i`, the amount of species `i` divided by the common positive solution volume `V`.

With species depths `τ i = ε i * b * C i * Real.log 10`, the transmittance `T = Pₜ / P₀`
is the product of the species transmittances `10 ^ (-(ε i * b * C i))` and equals
`Real.exp (-(∑ i, τ i))`. Decadic absorbance `A = -Real.logb 10 T` is the sum of the
species absorbances `ε i * b * C i`, equivalently `b` times the sum of `ε i * C i`.
For one species `i`, this gives `A = ε i * b * C i` and
`Pₜ = P₀ * 10 ^ (-(ε i * b * C i)) = P₀ * Real.exp (-τ i)`. Its napierian
absorbance `Real.log (P₀ / Pₜ)` equals `A * Real.log 10`.

The sum is over actual species concentrations, including in chemical equilibrium. If
`C i = fraction i * total` for each species, with `total` the sum of species molarities,
the absorbance is `b * (∑ i, ε i * fraction i) * total`. Hence for a fixed path length
it is linear in total concentration when the concentration-averaged absorptivity is
constant, for instance at fixed speciation. If the absorptivities are all `ε₀`, it is
`ε₀ * b * total` regardless of speciation. These formulas also cover zero total concentration.
The unit conversion `1 M⁻¹ cm⁻¹ = 0.1 m² mol⁻¹` uses one molar as one mole per cubic
decimeter (`1 / 1000` cubic meters) and one centimeter as `1 / 100` meters.

This limiting empirical model is for a collimated beam of narrow spectral bandwidth,
low incident power, negligible scattering, multiphoton processes, excited-state populations
and photochemical reactions, and dilute solution with concentration-independent absorptivities
and no concentration- or pressure-dependent aggregation.

Sources: D. Harvey, *Instrumental Analysis*, §13.2, "Beer's Law", equations BL1–BL8;
S. E. Braslavsky, *Pure and Applied Chemistry* 79(3) (2007), 293–465,
<https://doi.org/10.1351/pac200779030293>, "Beer–Lambert law" and "Lambert law". -/
def_wanted transmittedPower {n : ℕ} (hn : 0 < n) (P₀ b V : ℝ)
    (hP₀ : 0 < P₀) (hb : 0 ≤ b) (hV : 0 < V) (amount ε : Fin n → ℝ)
    (hC : ∀ i, 0 ≤ molarity (amount i) V) (hε : ∀ i, 0 ≤ ε i) :
    { Pₜ : ℝ //
      let C := fun i => molarity (amount i) V
      let T := Pₜ / P₀
      let A := -Real.logb 10 T
      let τ := fun i => ε i * b * C i * Real.log 10
      let total := ∑ i, C i
      0 < Pₜ ∧
      T = ∏ i, (10 : ℝ) ^ (-(ε i * b * C i)) ∧
      T = Real.exp (-(∑ i, τ i)) ∧
      A = ∑ i, ε i * b * C i ∧
      A = b * (∑ i, ε i * C i) ∧
      (n = 1 → ∀ i, A = ε i * b * C i ∧
        Pₜ = P₀ * (10 : ℝ) ^ (-(ε i * b * C i)) ∧
        Pₜ = P₀ * Real.exp (-τ i) ∧
        Real.log (P₀ / Pₜ) = A * Real.log 10) ∧
      (∀ fraction : Fin n → ℝ, (∀ i, C i = fraction i * total) →
        A = b * (∑ i, ε i * fraction i) * total) ∧
      (∀ ε₀ : ℝ, (∀ i, ε i = ε₀) → A = ε₀ * b * total) ∧
      1 / (molarity 1 (1 / 1000) * (1 / 100)) = 1 / 10 }

end WantedExt.Biology.Biochemistry.BeerLambert
