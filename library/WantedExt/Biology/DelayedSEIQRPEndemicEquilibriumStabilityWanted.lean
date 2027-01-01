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

namespace WantedExt.Biology.DelayedSEIQRPEndemicEquilibriumStabilityWanted

open scoped BigOperators

/-- **Local asymptotic stability of the endemic equilibrium of the delayed SEIQRP model.**
Let $A=\alpha+b$, $D=\delta+b$, $G=\gamma+b$, and $R_0=\beta\gamma b/(ADG)$.
The common birth and death rate $b$ and the five transition rates are positive, so
the equilibrium denominators are positive. If $R_0>1$, the specified endemic state
has positive coordinates summing to one, is an equilibrium, and is locally
asymptotically stable at zero delay. At every delay $\tau>0$ it is locally
asymptotically stable provided
$R_0<\min(3,1+\sqrt{A^2+D^2+G^2}/A)$ and $M_1R_0^2+M_2R_0+M_3>0$, where
$M_1=-A^2(D^2+G^2)$, $M_2=2A^2((D+G)^2-3DG)+2ADG(D+G)$, and
$M_3=2ADG(A-D-G)$.

Stability is relative to continuous histories of population proportions on
$[-\tau,0]$, with the uniform maximum-coordinate distance. Sufficiently close
histories admit solutions for all future time, and every such solution converges
in that distance to the constant endemic history.

Source: Mohamed A. Zaitri, Cristiana J. Silva and Delfim F. M. Torres,
“Stability Analysis of Delayed COVID-19 Models”, *Axioms* 11 (2022), 400,
doi:10.3390/axioms11080400; arXiv:2208.06649v1, §2.3, Theorem 2. -/
theorem_wanted endemicEquilibrium_locallyAsymptoticallyStable
    (b α β γ δ lam : ℝ)
    (_hb : 0 < b) (_hα : 0 < α) (_hβ : 0 < β)
    (_hγ : 0 < γ) (_hδ : 0 < δ) (_hlam : 0 < lam) :
    let A := α + b
    let D := δ + b
    let G := γ + b
    let L := lam + b
    let R₀ := β * γ * b / (A * D * G)
    let sStar := D * G / (β * γ)
    let iStar := (β * γ * b - D * G * A) / (β * D * G)
    let eStar := β * sStar * iStar / G
    let qStar := δ * iStar / L
    let rStar := lam * qStar / b
    let pStar := α * sStar / b
    let star : Fin 6 → ℝ := ![sStar, eStar, iStar, qStar, rStar, pStar]
    let M₁ := -(A ^ 2 * (D ^ 2 + G ^ 2))
    let M₂ := 2 * A ^ 2 * ((D + G) ^ 2 - 3 * D * G) +
      2 * A * D * G * (D + G)
    let M₃ := 2 * A * D * G * (A - D - G)
    -- The first argument is the present state; only incidence uses the delayed state.
    let rhs : (Fin 6 → ℝ) → (Fin 6 → ℝ) → Fin 6 → ℝ := fun x y =>
      let incidence := β * y 0 * y 2
      ![b - incidence - A * x 0, incidence - G * x 1,
        γ * x 1 - D * x 2, δ * x 2 - L * x 3,
        lam * x 3 - b * x 4, α * x 0 - b * x 5]
    let stableAt : ℝ → Prop := fun τ =>
      let H := Set.Icc (-τ) (0 : ℝ)
      let admissible : (ℝ → Fin 6 → ℝ) → Prop := fun h =>
        ContinuousOn h H ∧
          ∀ u ∈ H, (∀ j : Fin 6, 0 ≤ h u j) ∧ (∑ j : Fin 6, h u j) = 1
      let segmentNear : (ℝ → Fin 6 → ℝ) → ℝ → ℝ → Prop := fun x t radius =>
        ∀ u ∈ H, dist (x (t + u)) star < radius
      let solves : (ℝ → Fin 6 → ℝ) → (ℝ → Fin 6 → ℝ) → Prop := fun h x =>
        Set.EqOn x h H ∧
          ∀ t : ℝ, 0 ≤ t →
            HasDerivWithinAt x (rhs (x t) (x (t - τ))) (Set.Ici 0) t
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
        ∀ h x, admissible h → segmentNear h 0 η → solves h x →
          ∀ t : ℝ, 0 ≤ t → segmentNear x t ε) ∧
      (∃ η : ℝ, 0 < η ∧
        ∀ h, admissible h → segmentNear h 0 η →
          (∃ x, solves h x) ∧
          ∀ x, solves h x → ∀ ε : ℝ, 0 < ε →
            ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → segmentNear x t ε)
    1 < R₀ →
      ((∀ j : Fin 6, 0 < star j) ∧ (∑ j : Fin 6, star j) = 1 ∧
        rhs star star = 0) ∧
      stableAt 0 ∧
      ∀ τ : ℝ, 0 < τ →
        R₀ < min 3 (1 + Real.sqrt (A ^ 2 + D ^ 2 + G ^ 2) / A) →
        0 < M₁ * R₀ ^ 2 + M₂ * R₀ + M₃ →
        stableAt τ

end WantedExt.Biology.DelayedSEIQRPEndemicEquilibriumStabilityWanted
