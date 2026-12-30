/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Disease-free equilibria and breakthrough threshold of the SIRVI model
-/

namespace Domains.Biology.Epidemiology.SIRVI

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix Polynomial

/-- Let `S, I, V, R` be nonnegative population fractions summing to one, in that order. For
transmission, vaccination and recovery rates `β, ν, γ > 0` and breakthrough rate `α ≥ 0`, let
`f = (−βSI − νS, βSI + αVI − γI, νS − αVI, γI)`.

The target expresses the following claims attributed to Turkyilmazoglu (2022) in vector-field form:

* The rescaling in §4, Eqs. (10)–(11) (not read; unverified) gives rates `1, ν/β, α/β, γ/β` in
  place of `β, ν, α, γ` for time `τ = βt`.
* Turkyilmazoglu (§3, Theorems 1–3 and Eqs. (4)–(9)) (not read; unverified) identifies the
  equilibria as exactly `S = I = 0`, `V + R = 1` and gives the ambient Jacobian eigenvalues there
  as `0, 0, −ν, αV − γ`, counting multiplicity. The stated linearization acts on the infected
  component by `αV − γ`, negative for `α = 0` and, for `α > 0`, negative iff `V < γ/α` and
  positive iff `V > γ/α`.
* The Lyapunov estimate in §3, Theorems 1–3 and Eqs. (4)–(9) (not read; unverified) gives
  the derivative of `L = (S + I)²/2` along `f` as `(−νS + αVI − γI)(S + I)`, nonpositive
  whenever `αV ≤ γ`.
* Turkyilmazoglu (§2, Eq. (3)) (not read; unverified) gives `R₀ = (βS + αV)/γ`, expressed here
  as the one-compartment next-generation number for new-infection rate `βS + αV` and transfer
  rate `γ`.
* Turkyilmazoglu (§4, Eqs. (10)–(11) and Corollary) (not read; unverified) gives the initial
  growth criterion: at `(1 − η, η, 0, 0)` with `0 < η ≤ 1`, `R₀ = β(1 − η)/γ` and the infected
  component of `f` is positive iff `R₀ > 1`. The target also includes the zero infected component
  of `f` at `η = 0`.

Source: [M. Turkyilmazoglu, *An extended epidemic model with vaccination: Weak-immune SIRVI*,
Physica A (2022) (§2, Eqs. (1)–(3); §3, Theorems 1–3 and Eqs. (4)–(9); §4, Eqs. (10)–(11)
and Corollary) (not read; unverified)][turkyilmazoglu2022sirvi]. -/
theorem_wanted diseaseFree_equilibria_and_breakthrough_threshold (β ν α γ : ℝ)
    (hβ : 0 < β) (hν : 0 < ν) (hα : 0 ≤ α) (hγ : 0 < γ) :
    let simplex : Set (Fin 4 → ℝ) := {x | 0 ≤ x ∧ ∑ i, x i = 1}
    let field := fun (b n a g : ℝ) (x : Fin 4 → ℝ) =>
      let S := x 0
      let I := x 1
      let V := x 2
      ![-b * S * I - n * S, b * S * I + a * V * I - g * I, n * S - a * V * I, g * I]
    let f := field β ν α γ
    let r₀ := fun x : Fin 4 → ℝ =>
      R0 ((β * x 0 + α * x 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (γ • 1)
    let L := fun x : Fin 4 → ℝ => (x 0 + x 1) ^ 2 / 2
    (∀ x ∈ simplex, f x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 + x 3 = 1) ∧
    (∀ x ∈ simplex, f x = 0 →
      let D := fderiv ℝ f x
      let μ := α * x 2 - γ
      (LinearMap.toMatrix' D.toLinearMap).charpoly = X ^ 2 * (X + C ν) * (X - C μ) ∧
      (∀ u, D u 1 = μ * u 1) ∧ (α = 0 → μ < 0) ∧
      (0 < α → (μ < 0 ↔ x 2 < γ / α) ∧ (0 < μ ↔ γ / α < x 2))) ∧
    (∀ x ∈ simplex, r₀ x = (β * x 0 + α * x 2) / γ) ∧
    (∀ η ∈ Set.Ioc (0 : ℝ) 1,
      let x₀ := ![1 - η, η, 0, 0]
      r₀ x₀ = β * (1 - η) / γ ∧ (0 < f x₀ 1 ↔ 1 < r₀ x₀)) ∧
    f ![1, 0, 0, 0] 1 = 0 ∧
    (∀ x ∈ simplex,
      let dL := fderiv ℝ L x (f x)
      dL = (-ν * x 0 + α * x 2 * x 1 - γ * x 1) * (x 0 + x 1) ∧
      (α * x 2 ≤ γ → dL ≤ 0)) ∧
    (∀ x ∈ simplex, β⁻¹ • f x = field 1 (ν / β) (α / β) (γ / β) x)

end Domains.Biology.Epidemiology.SIRVI
