/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tumour-free stability in the dendritic-cell and cytokine model

The ordinary differential equation uses coordinates `(T, C, D, I₂, I₁₂, Z)` for tumour cells,
CD8⁺ T cells, dendritic cells, IL-2, IL-12 and the anti-PD-L1 inhibitor. We use the stability
predicates of `Domains.Biology.Ecology.ConsumerResourceInvasion` with unrestricted initial states.
-/

public section

namespace WantedExt.Biology.Dynamics.DendriticCellTumour

open Domains.Biology.Ecology.ConsumerResourceInvasion
  (IsLocallyAsymptoticallyStableOn IsLyapunovStableOn)
open Polynomial (X C)

/-- **Tumour-free threshold.** For positive parameters, put `s = ω + λ` and `R₀ = μρ/(κs)`.
The integer-order system `x' = F(x)` on `x = (T, C, D, I₂, I₁₂, Z)` has rates
`T' = αT(1 - βT) - γT - φCT`, `C' = φCT + ρCD - κC`, `D' = μ - ρCD - sD`,
`I₂' = λD - dI₂`, `I₁₂' = dI₂ - ψI₁₂` and `Z' = ψI₁₂ - aZ`. It has equilibrium
`E₀ = (0, 0, μ/s, λμ/(ds), λμ/(ψs), λμ/(as))`. Its Jacobian there is lower triangular with
ordered diagonal `α - γ`, `μρ/s - κ = κ(R₀ - 1)`, `-s`, `-d`, `-ψ`, `-a`. These are its
eigenvalues with algebraic multiplicity, as expressed by the characteristic polynomial.

In `ℝ⁶`, if `α < γ` and `R₀ < 1`, the equilibrium is Lyapunov stable and every sufficiently
nearby initial point admits a forward solution, with all such solutions converging to `E₀`.
If `α > γ` or `R₀ > 1`, Lyapunov stability fails. The two tests follow the ATLAS page's
Proposition: the tumour direction is tested separately from the T-cell threshold.

Source: ATLAS, *Tumour-free threshold of a dendritic-cell–cytokine–anti-PD-L1 tumour model*
(Model, Tumour-free equilibrium and Proposition), citing [K. S. Nisar et al., *Fractional order
cancer model infection in human with CD8+ T cells and anti-PD-L1 therapy: simulations and control
strategy*, Scientific Reports 14 (2024)
(model (1), D₁, R₀ and Theorem 1) (not read; unverified)][nisar2024fractional]. The corrected
two-condition test is not attributed to the paper. -/
theorem_wanted tumourFree_threshold (α β γ φ ρ κ μ ω lam d ψ a : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hφ : 0 < φ) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hμ : 0 < μ) (hω : 0 < ω) (hlam : 0 < lam) (hd : 0 < d) (hψ : 0 < ψ) (ha : 0 < a) :
    let s := ω + lam
    let F : (Fin 6 → ℝ) → Fin 6 → ℝ := fun x =>
      ![α * x 0 * (1 - β * x 0) - γ * x 0 - φ * x 1 * x 0,
        φ * x 1 * x 0 + ρ * x 1 * x 2 - κ * x 1,
        μ - ρ * x 1 * x 2 - s * x 2,
        lam * x 2 - d * x 3,
        d * x 3 - ψ * x 4,
        ψ * x 4 - a * x 5]
    let E₀ := ![0, 0, μ / s, lam * μ / (d * s), lam * μ / (ψ * s), lam * μ / (a * s)]
    let R₀ := μ * ρ / (κ * s)
    let J := (fderiv ℝ F E₀).toLinearMap.toMatrix'
    let rates := ![α - γ, μ * ρ / s - κ, -s, -d, -ψ, -a]
    F E₀ = 0 ∧ J.IsLowerTriangular ∧ J.diag = rates ∧
      J.charpoly = ∏ i : Fin 6, (X - C (rates i)) ∧
      μ * ρ / s - κ = κ * (R₀ - 1) ∧
      (α < γ ∧ R₀ < 1 → IsLocallyAsymptoticallyStableOn F Set.univ E₀) ∧
      (γ < α ∨ 1 < R₀ → ¬ IsLyapunovStableOn F Set.univ E₀)

end WantedExt.Biology.Dynamics.DendriticCellTumour
