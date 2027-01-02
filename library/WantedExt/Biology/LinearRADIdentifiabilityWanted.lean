/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.LinearRAD
public import Domains.Biology.Biophysics.LtiTransferIdentifiabilityTransferInvariants
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Input–output relations and cell-cycle identifiability

The spatial observation is the full formal jet of a single output. A competing model may
change the hidden initial data. Genericity in finitely many real parameters means Lebesgue
almost everywhere; for a free initial spatial jet it means outside the zero set of a nonzero
polynomial in finitely many of its entries.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.LinearRAD

open MeasureTheory
open WantedExt.Biology.LtiTransferIdentifiabilityWanted

/-- **Input–output order bound.** Every linear reaction–advection–diffusion model with one
observed linear combination and `m ≥ 2` species admits a normalized linear differential
polynomial in that output of total derivative order at most `4(m - 1)`. Its coefficient at
some derivative is one. It vanishes for every spatial jet `z`, as do its spatial and temporal
derivatives of all orders `i,j`. The bound is on the original relation, not its derivatives.
The source does not exclude `m = 1`, for which its proposed bound is zero.

Source: [A. P. Browning et al., *Structural identifiability analysis of linear
reaction-advection-diffusion processes in mathematical biology* (§2.4, Theorem 1 and
Appendix A, steps 8–9)][browning2024radV3]. -/
theorem_wanted exists_inputOutputRelation {m : ℕ} (hm : 2 ≤ m) (M : LinearRAD m) :
    ∃ c : (ℕ × ℕ) →₀ ℝ, (∃ p, c p = 1) ∧
      (∀ p ∈ c.support, p.1 + p.2 ≤ 4 * (m - 1)) ∧
      ∀ (z : ℕ × Fin m → ℝ) (i j : ℕ),
        c.sum (fun p a => a * M.outputJet z (i + p.1) (j + p.2)) = 0

/-- **Cell-cycle input–output equation.** For arbitrary real rates and diffusivities and any
spatial jet `z` of the two phases, the observed total density `n` satisfies
`0 = -k₁k₂ n + (k₁+k₂)nₜ + nₜₜ - (D₂k₁+D₁k₂)nₓₓ - (D₁+D₂)nₓₓₜ + D₁D₂nₓₓₓₓ`.
This includes equal diffusivities and zero diffusion.

Source: [A. P. Browning et al., *Structural identifiability analysis of linear
reaction-advection-diffusion processes in mathematical biology* (§2.1, (1), (2) and
(5))][browning2024radV3]. -/
theorem_wanted cellCycle_inputOutput (k₁ k₂ D₁ D₂ : ℝ) (z : ℕ × Fin 2 → ℝ) :
    let n := (cellCycle k₁ k₂ D₁ D₂).outputJet z
    0 = -(k₁ * k₂) * n 0 0 + (k₁ + k₂) * n 0 1 + n 0 2 -
      (D₂ * k₁ + D₁ * k₂) * n 2 0 - (D₁ + D₂) * n 2 1 + D₁ * D₂ * n 4 0

/-- **Identifiable combinations for the spatial cell-cycle model.** For any real diffusivities
`D₁,D₂`, for Lebesgue-almost every pair of real rates `k₁,k₂` and a generic initial spatial
jet `z`, all parameter quadruples giving the same total-density jet agree on the rate product
and sum, `D₂k₁ + D₁k₂`, and the diffusivity sum and product. The quadruples form a finite
set (local identifiability). Each competitor may use its own initial jet. Generic `z` means
that a nonzero polynomial in its coordinates, depending on the parameters, does not vanish.
The source identifies the coefficients but does not prove this precise exceptional-set
formulation.

Source: [A. P. Browning et al., *Structural identifiability analysis of linear
reaction-advection-diffusion processes in mathematical biology* (§2.1, (5)–(6) and following
paragraph; §2.3)][browning2024radV3]. -/
theorem_wanted cellCycle_identifiability (D₁ D₂ : ℝ) :
    ∀ᵐ k : Fin 2 → ℝ, ∃ P : MvPolynomial (ℕ × Fin 2) ℝ, P ≠ 0 ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 →
        let n := (cellCycle (k 0) (k 1) D₁ D₂).outputJet z
        let fiber := {q : Fin 4 → ℝ | ∃ w, (cellCycle (q 0) (q 1) (q 2) (q 3)).outputJet w = n}
        (∀ q ∈ fiber, q 0 * q 1 = k 0 * k 1 ∧ q 0 + q 1 = k 0 + k 1 ∧
          q 3 * q 0 + q 2 * q 1 = D₂ * k 0 + D₁ * k 1 ∧
          q 2 + q 3 = D₁ + D₂ ∧ q 2 * q 3 = D₁ * D₂) ∧ fiber.Finite

/-- **Identifiable combinations without spatial information.** On any observation interval
`[0,τ]` of positive length, for Lebesgue-almost every vector of two real rates and two real
initial densities, a pair of rates `a,b` gives the same total-density trajectory for some
choice of initial densities exactly when its product and sum agree with the original ones.
The source lists the remaining coefficients but does not prove the explicit converse in
terms of equality of output trajectories.

Source: [A. P. Browning et al., *Structural identifiability analysis of linear
reaction-advection-diffusion processes in mathematical biology* (§2.1, (5)–(6) and the
homogeneous case following (6); §2.3)][browning2024radV3]. -/
theorem_wanted cellCycleODE_sameOutput_iff (τ : ℝ) (hτ : 0 < τ) :
    ∀ᵐ θ : Fin 4 → ℝ, ∀ a b : ℝ,
      (∃ r g : ℝ, SameOutput cellCycleODE τ θ ![a, b, r, g]) ↔
        a * b = θ 0 * θ 1 ∧ a + b = θ 0 + θ 1

end Domains.Biology.Biophysics.LinearRAD
