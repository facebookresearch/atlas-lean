/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Biology.VaccinatedSEIQRPWDiseaseFreeThresholdWanted

open scoped BigOperators

/-- **Disease-free stability threshold for the vaccinated SEIQRPW model.**
Let the common birth and death rate $b$ and the transmission, protection,
progression, quarantine and recovery rates $\beta,\alpha,\gamma,\delta,\lambda$
be positive. The vaccination rate $u\ge 0$ includes the case of no vaccination,
and the delay $\tau\ge 0$ allows either present or past incidence.

Put $d=\alpha+u+b$. In compartment order $(s,e,i,q,r,p,w)$, the disease-free
equilibrium is $\Sigma_1=(b/d,0,0,0,0,\alpha/d,u/d)$. Its threshold is
$\widetilde R_0=\frac{\beta\gamma b}{d(\delta+b)(\gamma+b)}$, which at $u=0$
reduces to $R_0=\frac{\beta\gamma b}{(\alpha+b)(\delta+b)(\gamma+b)}$.
For every delay, $\Sigma_1$ is locally asymptotically stable if
$\widetilde R_0<1$ and is unstable if $\widetilde R_0>1$. Initial histories
are continuous population proportions on $[-\tau,0]$; stability and attraction
refer to the supremum norm of the history segment.

Source: Mohamed A. Zaitri, Cristiana J. Silva and Delfim F. M. Torres,
“Stability Analysis of Delayed COVID-19 Models,” *Axioms* 11 (2022), 400;
locations in arXiv:2208.06649v1, §3.3, system (24), Theorem 3, p. 12. -/
theorem_wanted diseaseFreeEquilibrium_stability_threshold
    (b β α γ δ lam u τ : ℝ)
    (_hb : 0 < b) (_hβ : 0 < β) (_hα : 0 < α) (_hγ : 0 < γ)
    (_hδ : 0 < δ) (_hlam : 0 < lam) (_hu : 0 ≤ u) (_hτ : 0 ≤ τ) :
    let d := α + u + b
    let dfe : Fin 7 → ℝ := ![b / d, 0, 0, 0, 0, α / d, u / d]
    let Rvac := β * γ * b / (d * (δ + b) * (γ + b))
    let rhs (x y : Fin 7 → ℝ) : Fin 7 → ℝ :=
      let incidence := β * y 0 * y 2
      ![b - incidence - d * x 0,
        incidence - (γ + b) * x 1,
        γ * x 1 - (δ + b) * x 2,
        δ * x 2 - (lam + b) * x 3,
        lam * x 3 - b * x 4,
        α * x 0 - b * x 5,
        u * x 0 - b * x 6]
    let H : Set ℝ := Set.Icc (-τ) 0
    let admissible (φ : ℝ → Fin 7 → ℝ) : Prop :=
      ContinuousOn φ H ∧ ∀ s ∈ H,
        (∀ j : Fin 7, 0 ≤ φ s j) ∧ (∑ j : Fin 7, φ s j) = 1
    let solution (φ x : ℝ → Fin 7 → ℝ) (J : Set ℝ) : Prop :=
      Set.EqOn x φ H ∧ ∀ t ∈ J,
        HasDerivWithinAt x (rhs (x t) (x (t - τ))) J t
    let closeAt (x : ℝ → Fin 7 → ℝ) (t ε : ℝ) : Prop :=
      ∀ s ∈ Set.Icc (t - τ) t, ‖x s - dfe‖ < ε
    let stable : Prop :=
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ φ : ℝ → Fin 7 → ℝ,
        admissible φ → closeAt φ 0 η →
          ∀ T > (0 : ℝ), ∀ x : ℝ → Fin 7 → ℝ,
            solution φ x (Set.Icc 0 T) → ∀ t ∈ Set.Icc 0 T, closeAt x t ε
    let attracting : Prop :=
      ∃ η > (0 : ℝ), ∀ φ : ℝ → Fin 7 → ℝ,
        admissible φ → closeAt φ 0 η →
          (∃ x : ℝ → Fin 7 → ℝ, solution φ x (Set.Ici 0)) ∧
          (∀ x : ℝ → Fin 7 → ℝ, solution φ x (Set.Ici 0) →
            ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ t ≥ T, closeAt x t ε)
    (admissible (fun _ => dfe) ∧ rhs dfe dfe = 0) ∧
      (u = 0 → Rvac = β * γ * b / ((α + b) * (δ + b) * (γ + b))) ∧
      (Rvac < 1 → stable ∧ attracting) ∧
      (1 < Rvac → ¬ stable)

end WantedExt.Biology.VaccinatedSEIQRPWDiseaseFreeThresholdWanted
