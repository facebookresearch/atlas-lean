/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Receptor-dependent within-host dynamics with a CTL response

The linear thresholds are the infected-block criteria
`NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one` and
`NextGenerationMatrix.exists_re_pos_iff_one_lt_R0`. Stability of the full system refers to
solutions of the nonlinear differential equation.
-/

public section

namespace WantedExt.Biology.Epidemiology.ReceptorCTL

open Domains.Biology.Ecology.ConsumerResourceInvasion
  (IsLocallyAsymptoticallyStableOn IsLyapunovStableOn)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- **Receptor-dependent within-host reproduction number with a CTL response.**
For strictly positive real parameters, the ATLAS page makes the following claims for the system on
`(T, I, V, E, C) ∈ ℝ⁵` with incidence `b = βEVT` and rates `T' = λ₁ - b - dT T`,
`I' = b - dI I - pIC`, `V' = m dI I - dV V`, `E' = λ₂ - θb - dE E` and
`C' = αIC(1 - C/Cmax) - dc C`. Write `T₀ = λ₁/dT` and `E₀ = λ₂/dE`.

At the infection-free equilibrium `(T₀, 0, 0, E₀, 0)`, let `A` be the `(I, V)` Jacobian
block and `F` the new-infection matrix with sole nonzero entry `Fᵢᵥ = βE₀T₀`. The proposed
next-generation number `R₀ = ρ(F (F - A)⁻¹)` equals `mβλ₁λ₂/(dT dE dV) = mβT₀E₀/dV`.
For `R₀ < 1`, `A` is Hurwitz and the equilibrium is locally asymptotically stable: it is
Lyapunov stable and every sufficiently close initial state admits a forward solution, with
all such solutions converging to the equilibrium. For `R₀ > 1`, `A` has an eigenvalue with
positive real part and Lyapunov stability fails.

The proposition asserts that an equilibrium with `T, I, V, E > 0` and `C = 0` exists exactly
when `R₀ > 1`. Its receptor level is `Ē = (s + √(s² + 4 dE θ dT dV/(βm)))/(2 dE)`, the
positive root of `dE Ē² - s Ē - θ dT dV/(βm) = 0` for `s = λ₂ - θλ₁`. Its other levels are
`T̄ = dV/(βmĒ)`, `Ī = (λ₁ - dT T̄)/dI` and `V̄ = m dI Ī/dV`. At this point the Jacobian `J`
has eigenvalue `r = αĪ - dc` with `(Jv)C = r vC` for every perturbation `v`. Linear CTL
invasion (`r > 0`) occurs exactly when `Ī > dc/α`.

Source: ATLAS, *Receptor-dependent within-host reproduction number with a CTL response*
(Model and Proposition, items 1–3), citing [A. N. Chatterjee and F. Al Basir, *A model for
SARS-CoV-2 infection with treatment*
(model (2), §3, (4)–(9), (14), Theorems 1–3) (not read; unverified)][chatterjee2020model].
The explicit receptor root, existence equivalence and CTL eigenvalue are claims of the ATLAS
page, not attributed to the paper. -/
theorem_wanted reproductionNumber_and_equilibria (lam₁ lam₂ β θ m p α Cmax dT dI dV dE dc : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hβ : 0 < β) (hθ : 0 < θ) (hm : 0 < m) (hp : 0 < p)
    (hα : 0 < α) (hC : 0 < Cmax) (hT : 0 < dT) (hI : 0 < dI) (hV : 0 < dV) (hE : 0 < dE)
    (hc : 0 < dc) :
    let f : (Fin 5 → ℝ) → Fin 5 → ℝ := fun x =>
      let b := β * x 3 * x 2 * x 0
      ![lam₁ - b - dT * x 0, b - dI * x 1 - p * x 1 * x 4, m * dI * x 1 - dV * x 2,
        lam₂ - θ * b - dE * x 3, α * x 1 * x 4 * (1 - x 4 / Cmax) - dc * x 4]
    let T₀ := lam₁ / dT
    let E₀ := lam₂ / dE
    let x₀ := ![T₀, 0, 0, E₀, 0]
    let A := (fderiv ℝ f x₀).toLinearMap.toMatrix'.submatrix ![1, 2] ![1, 2]
    let F := !![0, β * E₀ * T₀; 0, 0]
    let R₀ := R0 F (F - A)
    let infected := fun x : Fin 5 → ℝ =>
      f x = 0 ∧ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3 ∧ x 4 = 0
    let s := lam₂ - θ * lam₁
    let Ebar := (s + Real.sqrt (s ^ 2 + 4 * dE * θ * dT * dV / (β * m))) / (2 * dE)
    let Tbar := dV / (β * m * Ebar)
    let Ibar := (lam₁ - dT * Tbar) / dI
    let Vbar := m * dI * Ibar / dV
    f x₀ = 0 ∧ R₀ = m * β * lam₁ * lam₂ / (dT * dE * dV) ∧ R₀ = m * β * T₀ * E₀ / dV ∧
      (R₀ < 1 → A.IsHurwitz ∧ IsLocallyAsymptoticallyStableOn f Set.univ x₀) ∧
      (1 < R₀ → (∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) ∧
        ¬ IsLyapunovStableOn f Set.univ x₀) ∧
      ((∃ x, infected x) ↔ 1 < R₀) ∧
      ∀ x, infected x →
        let J := (fderiv ℝ f x).toLinearMap
        let r := α * Ibar - dc
        x = ![Tbar, Ibar, Vbar, Ebar, 0] ∧ dE * Ebar ^ 2 - s * Ebar - θ * dT * dV / (β * m) = 0 ∧
          (∀ v, J v 4 = r * v 4) ∧ Module.End.HasEigenvalue J r ∧ (0 < r ↔ dc / α < Ibar)

end WantedExt.Biology.Epidemiology.ReceptorCTL
