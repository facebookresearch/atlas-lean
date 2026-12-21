/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.BindingSitePartnershipNetwork
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Reproduction number for SI infection on a dynamic partnership network

The linearisation uses the distance-one mean-field closure, not an assertion of independence
in the underlying network. Matrices act on columns. We group the free and infectious-partner
states together, so the order of the detailed states is `A, C, B₁, …, Bₙ`.
-/

open Matrix MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

namespace Domains.Biology.Epidemiology.BindingSitePartnershipNetwork

/-- **Basic reproduction number on a dynamic partnership network.** Let the capacity be
`n = m + 1 ≥ 1`, with formation parameter `ρ > 0`, separation rate `σ ≥ 0`, death rate `μ > 0`
and transmission rate `β > 0` per susceptible–infected pair. Infection lasts until death.
Use the stationary free fraction `F` and the degree laws `q` for a new partner and `Q` for a
partnership end. Index degree `j` by `j - 1`, for `1 ≤ j ≤ n`.

In the linearised system `X' = (T + Σ) X` a site of an infected owner is free (`A`), has an
infectious partner (`C`) or has a susceptible partner of degree `j` (`Bⱼ`). In `Σ`, death
removes the site at rate `μ`. A free site acquires a partner at rate `a = ρ F` with law `q`;
an occupied site becomes free at rate `d = σ + μ`. In `Bⱼ` the partner's other `m` sites evolve
by `partnerRate`, and transmission changes the site to `C` at rate `β`.

The columns of `Ψ` represent types `A, B, C`: the two point masses at `A, C` and, for `B`,
the mixture of `Bⱼ` with weights `Qⱼ` (distance-one closure). Infection at degree `j` gives
`n - j, j - 1, 1` sites of these types (column `j` of `W`), hence detailed profile `Φⱼ` of
`Φ = Ψ W`. The transmission matrix `D` counts recipients by degree, with `D j Bⱼ = β` and
all other entries zero. Thus `T = Φ D`.

Then `T` is nonnegative, `Σ` has nonnegative off-diagonal entries and `-Σ` is invertible with
nonnegative inverse. The spectral radius `R₀` of `N = T (-Σ)⁻¹` is an eigenvalue. There is a
real eigenvalue `r` of `T + Σ` of largest real part, with `sign (R₀ - 1) = sign r`.

The three-type matrix `K = W D (-Σ)⁻¹ Ψ` satisfies `N Ψ = Ψ K`. Its entry `K x y` is the
expected number of new type-`x` sites produced by one site starting in type `y`: the time
integral of the mean production rate `W D exp(t Σ) Ψ` in that entry, integrable on positive times.
The same `R₀` is a dominant eigenvalue (real and bounding every eigenvalue in modulus) of
`K`, of the two-by-two matrix with columns `(K A y + p K C y, K B y)` for `y = A, B`, where
`p = d / (d + μ)`, and of `D (-Σ)⁻¹ Φ`, the individual next-generation matrix indexed by
degree at infection.

Source: [K. Y. Leung, M. Kretzschmar and O. Diekmann, *SI infection on a dynamic
partnership network: characterization of R₀* (§5, Eqs. (32)–(36), Theorems 1 and 2,
and Appendix C)][leung2015si] (not read; unverified). -/
public theorem_wanted basic_reproduction_number (m : ℕ) (ρ σ μ β : ℝ) :
    0 < ρ → 0 ≤ σ → 0 < μ → 0 < β →
    let F := stationaryFreeSiteFraction ρ σ μ
    let a := ρ * F
    let d := σ + μ
    let q := fun j : Fin (m + 1) => newPartnerDegreeDist (m + 1) ρ σ μ (j.val + 1)
    let Q := fun j : Fin (m + 1) => partnershipEndDegreeDist (m + 1) ρ σ μ (j.val + 1)
    let S := Fin 2 ⊕ Fin (m + 1)
    let transitions : Matrix S S ℝ := fromBlocks !![-(a + μ), d; 0, -(d + μ)]
      (Matrix.of ![fun _ => d, fun _ => β]) (Matrix.of fun j => ![a * q j, 0])
      ((partnerRate m ρ σ μ F)ᵀ - (d + μ + β) • 1)
    let Ψ : Matrix S (Fin 3) ℝ := fromRows !![1, 0, 0; 0, 0, 1] (Matrix.of fun j => ![0, Q j, 0])
    let W : Matrix (Fin 3) (Fin (m + 1)) ℝ :=
      Matrix.of ![fun j => (m : ℝ) - j.val, fun j => (j.val : ℝ), fun _ => 1]
    let Φ := Ψ * W
    let D : Matrix (Fin (m + 1)) S ℝ := fromCols 0 (β • 1)
    let T := Φ * D
    let N := T * (-transitions)⁻¹
    let R := R0 T (-transitions)
    let K := W * D * (-transitions)⁻¹ * Ψ
    let rate := fun t => W * D * ctmcTransition transitions t * Ψ
    let p := d / (d + μ)
    let K₂ := !![K 0 0 + p * K 2 0, K 0 1 + p * K 2 1; K 1 0, K 1 1]
    let dominant {ι : Type} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) : Prop :=
      (R : ℂ) ∈ spectrum ℂ (L.map (algebraMap ℝ ℂ)) ∧
      ∀ z ∈ spectrum ℂ (L.map (algebraMap ℝ ℂ)), ‖z‖ ≤ R
    (∀ i j, 0 ≤ T i j) ∧ (∀ i j, i ≠ j → 0 ≤ transitions i j) ∧
    IsUnit (-transitions) ∧ (∀ i j, 0 ≤ (-transitions)⁻¹ i j) ∧ dominant N ∧
    (∃ r : ℝ, (r : ℂ) ∈ spectrum ℂ ((T + transitions).map (algebraMap ℝ ℂ)) ∧
      (∀ z ∈ spectrum ℂ ((T + transitions).map (algebraMap ℝ ℂ)), z.re ≤ r) ∧
      Real.sign (R - 1) = Real.sign r) ∧
    N * Ψ = Ψ * K ∧
    (∀ x y, IntegrableOn (fun t => rate t x y) (Ioi 0) ∧
      K x y = ∫ t in Ioi 0, rate t x y) ∧
    dominant K ∧ dominant K₂ ∧ dominant (D * (-transitions)⁻¹ * Φ)

end Domains.Biology.Epidemiology.BindingSitePartnershipNetwork
