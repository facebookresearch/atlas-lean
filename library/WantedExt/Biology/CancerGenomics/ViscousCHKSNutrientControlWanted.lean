/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ViscousCHKSNutrientControl

/-!
# Optimal nutrient supply in a viscous Cahn–Hilliard–Keller–Segel tumour model

Gilardi, Signori and Sprekels' theorems on the model of
`Domains.Biology.CancerGenomics.ViscousCHKSNutrientControl`: the state system is well posed in the
class (2.8)–(2.10), with a stability estimate and a separation property `|φ| ≤ 1 - δ₀` uniform in
the control (Theorem 2.1), and its solutions depend Lipschitz continuously on the control
(Theorem 2.2); for directions in `L^∞(Q)` the solution of the linearized system is bounded in `𝒴`
by a constant times the `L²(Q)` norm of the direction, uniformly on the nonnegative controls of
`U_R`, and there the control-to-state map is differentiable into `𝒴` along perturbations that keep
the control nonnegative, with derivative given by the linearized system (Lemma 4.2 and Theorem 4.3);
the control problem has an optimal control (Theorem 4.1); the adjoint problem has a unique solution
(Theorem 4.4); and every optimal control satisfies the variational inequality (4.49), and is the
`L²(Q)` projection of `-r/α₅` onto `U_ad` when `α₅ > 0` (Theorem 4.5). All controls here are
nonnegative supplies, since solutions have `σ ≥ 0`.

## References

* G. Gilardi, A. Signori and J. Sprekels, *Nutrient control for a viscous Cahn–Hilliard–Keller–Segel
  model with logistic source describing tumor growth*, Discrete Contin. Dyn. Syst. Ser. S 16
  (2023), no. 12, 3552–3572, <https://doi.org/10.3934/dcdss.2023123>. Equation and theorem
  numbers refer to the preprint, arXiv:2309.09052v1 (2023): Theorems 2.1, 2.2, 4.1, 4.3, 4.4 and
  4.5 and Lemma 4.2.
-/

open MeasureTheory Set

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace WantedExt.Biology.CancerGenomics.ViscousCHKSNutrientControlWanted

open Domains.Biology.CancerGenomics.ViscousCHKSNutrientControl

/-- **Well-posedness and optimal nutrient control of the viscous Cahn–Hilliard–Keller–Segel tumour
model.** Assume `Model.Assumptions`: `Ω ⊂ ℝ²` is a smooth bounded connected domain, `T, τ, m > 0`,
`γ ∈ C²(ℝ²)` has bounded first and second derivatives and `|γ| ≤ c` for some `c < m`, `c₀ > 1`,
`φ₀ ∈ H³(Ω) ∩ W` with `‖φ₀‖_{L^∞(Ω)} < 1`, and `σ₀ ∈ V ∩ L^∞(Ω)` with `σ₀ ≥ 0`. Solutions are
`Model.IsSolution`: the class (2.8)–(2.10), `‖φ‖_{L^∞(Q)} < 1`, `σ ≥ 0`, and the variational
equations (2.11)–(2.14) of
`∂ₜφ - Δμ + m φ = γ(φ, σ)`, `τ ∂ₜφ - Δφ + F'(φ) - σ = μ`, `∂ₜσ - Δσ + ∇·(σ ∇φ) = σ - σ² + u`
with homogeneous Neumann conditions, where `F(s) = (1 + s) ln(1 + s) + (1 - s) ln(1 - s) - c₀ s²`.
Then:

1. (Theorem 2.1) For every bound `K > 0` (the source's `M`) there are `K₁` and `δ₀ ∈ (0, 1)`
   such that for every nonnegative `u ∈ L^∞(Q)` with `‖u‖_{L^∞(Q)} ≤ K` a solution exists, any two
   agree almost everywhere in `Q` in `φ`, `μ` and `σ`, and every solution satisfies the stability
   estimate (2.15) with bound `K₁` (`Model.StateClass` with `K₁`) and the separation property
   `|φ| ≤ 1 - δ₀` almost everywhere in `Q`.
2. (Theorem 2.2) For every bound `K > 0` (the source's `M`) there is `K₂` such that for all
   nonnegative `u₁, u₂ ∈ L^∞(Q)` with `‖uᵢ‖_{L^∞(Q)} ≤ K` and solutions `S₁`, `S₂` for them, the
   norms (2.17) of `S₁ - S₂` are at most `K₂ ‖u₁ - u₂‖_{L²(Q)}` (`ContDepBound`).

The constants are chosen before the controls, so they depend only on the model and `K`. Moreover,
for every box `0 ≤ u_min ≤ u_max` in `L^∞(Q)` (`ControlBox.Assumptions`), with admissible set
`U_ad = {u ∈ L^∞(Q) : u_min ≤ u ≤ u_max}` and `U_R` (`Model.controlBall`, the controls with
`‖u‖_∞ < R = max(‖u_min‖_∞, ‖u_max‖_∞) + 1`):

3. (Lemma 4.2) There is `C`, depending only on the model and the box (through `R`), such that for
   every nonnegative `u ∈ U_R` with solution `S`, every `h ∈ L^∞(Q)` and every solution `L(h)` of
   the linearized system (4.6)–(4.9), with the coefficients (4.5) (`Model.IsLinearizedSolution`),
   `‖L(h)‖_𝒴 ≤ C ‖h‖_{L²(Q)}` (`YBound`).
4. (Lemma 4.2 and Theorem 4.3) For every nonnegative `u ∈ U_R` with solution `S`: for every
   `h ∈ L^∞(Q)` the linearized system has a solution `L(h) ∈ 𝒴`, unique almost everywhere in `Q`;
   and for every `ε > 0` there is `δ > 0` such that for every `h ∈ L^∞(Q)` with
   `‖h‖_{L^∞(Q)} < δ` and `u + h ≥ 0`, every solution `Ŝ` for `u + h` and every solution `L(h)`,
   `‖Ŝ - S - L(h)‖_𝒴 ≤ ε ‖h‖_{L^∞(Q)}` (`YBound` on the differences of the witnesses, `fieldSub`).
   With 3 and `‖h‖_{L²(Q)} ≤ |Q|^{1/2} ‖h‖_{L^∞(Q)}`, the control-to-state map from `L^∞(Q)` into
   `𝒴` is differentiable at `u` relative to the nonnegative controls, with `h` mapped to the
   solution of the linearized system.

For all cost data with `α₁, …, α₅ ≥ 0`, `φ_Q, σ_Q ∈ L²(Q)`, `φ_Ω, σ_Ω ∈ L²(Ω)`
(`CostData.Assumptions`), cost
`J = α₁/2 ∫_Q (φ - φ_Q)² + α₂/2 ∫_Ω (φ(T) - φ_Ω)² + α₃/2 ∫_Q (σ - σ_Q)² + α₄/2 ∫_Ω (σ(T) - σ_Ω)²
  + α₅/2 ∫_Q u²`
(`Model.cost`), and every box as above:

5. (Theorem 4.1) Some `u* ∈ U_ad` with a solution `S*` is optimal (`Model.IsOptimal`).
6. (Theorems 4.4 and 4.5) For every optimal `u* ∈ U_ad` with solution `S*`, the adjoint problem
   (4.22)–(4.26), with the coefficients (4.20) and the data (4.21) (`Model.IsAdjointSolution`),
   has a solution `(p, q, r)`, unique almost everywhere in `Q`; and for every such solution,
   `∫_Q (r + α₅ u*)(u - u*) ≥ 0` for every `u ∈ U_ad`, and, if `α₅ > 0`, `u*` is the `L²(Q)`
   projection of `-r/α₅` onto `U_ad` (`∫_Q (u* + r/α₅)² ≤ ∫_Q (u + r/α₅)²` for every
   `u ∈ U_ad`) and `u* = max(u_min, min(u_max, -r/α₅))` almost everywhere in `Q`.

The conditions `u ≥ 0`, `u_min ≥ 0` and `u + h ≥ 0` cannot be dropped: with zero initial nutrient
and `u = -1` the mass of `σ` would become negative at once, so no solution with `σ ≥ 0` exists.

The source's (4.21) prints the weights of `g₂` and `g₃` swapped; the adjoint problem here follows
its cost (2.18) and condition (4.19) (`Model.IsAdjointSolution`). The source does not prove the
pointwise formula for `u*`; it states the projection.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), Theorems 2.1 and 2.2
((2.8)–(2.17)), Lemma 4.2 and Theorem 4.3 (the space `𝒴` (4.1), `U_R` (4.2), the linearized
system (4.6)–(4.9) with the coefficients (4.5), and (4.10)), Theorem 4.1 ((2.23)), Theorems 4.4
and 4.5 (the adjoint problem (4.22)–(4.26) with the coefficients (4.20) and the data (4.21), and
(4.49)); published in Discrete Contin. Dyn. Syst. Ser. S 16 (2023), 3552–3572. -/
public theorem_wanted wellPosed_and_optimalNutrientControl (M : Model) (hM : M.Assumptions) :
    (∀ K : ℝ, 0 < K → ∃ K₁ : ℝ, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ u : ℝ × E 2 → ℝ,
      MemLp u ⊤ (volume.restrict M.Q) → (∀ᵐ z ∂(volume.restrict M.Q), 0 ≤ u z) →
      eLpNorm u ⊤ (volume.restrict M.Q) ≤ ENNReal.ofReal K →
        (∃ S, M.IsSolution u S) ∧
        (∀ S S', M.IsSolution u S → M.IsSolution u S' →
          S.φ.val =ᵐ[volume.restrict M.Q] S'.φ.val ∧ S.μ.val =ᵐ[volume.restrict M.Q] S'.μ.val ∧
            S.σ.val =ᵐ[volume.restrict M.Q] S'.σ.val) ∧
        ∀ S, M.IsSolution u S → M.StateClass (ENNReal.ofReal K₁) S ∧
          ∀ᵐ z ∂(volume.restrict M.Q), |S.φ.val z| ≤ 1 - δ₀) ∧
    (∀ K : ℝ, 0 < K → ∃ K₂ : ℝ, ∀ u₁ u₂ : ℝ × E 2 → ℝ,
      MemLp u₁ ⊤ (volume.restrict M.Q) → (∀ᵐ z ∂(volume.restrict M.Q), 0 ≤ u₁ z) →
      eLpNorm u₁ ⊤ (volume.restrict M.Q) ≤ ENNReal.ofReal K →
      MemLp u₂ ⊤ (volume.restrict M.Q) → (∀ᵐ z ∂(volume.restrict M.Q), 0 ≤ u₂ z) →
      eLpNorm u₂ ⊤ (volume.restrict M.Q) ≤ ENNReal.ofReal K →
      ∀ S₁ S₂, M.IsSolution u₁ S₁ → M.IsSolution u₂ S₂ →
        ContDepBound M.Ω M.T
          (ENNReal.ofReal K₂ * eLpNorm (u₁ - u₂) 2 (volume.restrict M.Q)) S₁ S₂) ∧
    (∀ B : ControlBox, B.Assumptions M →
      (∃ C : ℝ, ∀ u ∈ M.controlBall B, (∀ᵐ z ∂(volume.restrict M.Q), 0 ≤ u z) →
        ∀ S, M.IsSolution u S →
        ∀ h : ℝ × E 2 → ℝ, MemLp h ⊤ (volume.restrict M.Q) →
          ∀ L, M.IsLinearizedSolution S h L →
            YBound M.Ω M.T (ENNReal.ofReal C * eLpNorm h 2 (volume.restrict M.Q)) L.φ L.μ L.σ) ∧
      ∀ u ∈ M.controlBall B, (∀ᵐ z ∂(volume.restrict M.Q), 0 ≤ u z) → ∀ S, M.IsSolution u S →
        (∀ h : ℝ × E 2 → ℝ, MemLp h ⊤ (volume.restrict M.Q) →
          (∃ L, M.IsLinearizedSolution S h L) ∧
          ∀ L L', M.IsLinearizedSolution S h L → M.IsLinearizedSolution S h L' →
            L.φ.val =ᵐ[volume.restrict M.Q] L'.φ.val ∧
              L.μ.val =ᵐ[volume.restrict M.Q] L'.μ.val ∧
              L.σ.val =ᵐ[volume.restrict M.Q] L'.σ.val) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ × E 2 → ℝ, MemLp h ⊤ (volume.restrict M.Q) →
          eLpNorm h ⊤ (volume.restrict M.Q) < ENNReal.ofReal δ →
          (∀ᵐ z ∂(volume.restrict M.Q), 0 ≤ u z + h z) →
          ∀ Sh, M.IsSolution (u + h) Sh → ∀ L, M.IsLinearizedSolution S h L →
            YBound M.Ω M.T (ENNReal.ofReal ε * eLpNorm h ⊤ (volume.restrict M.Q))
              (fieldSub (fieldSub Sh.φ S.φ) L.φ) (fieldSub (fieldSub Sh.μ S.μ) L.μ)
              (fieldSub (fieldSub Sh.σ S.σ) L.σ)) ∧
    ∀ c : CostData, c.Assumptions M → ∀ B : ControlBox, B.Assumptions M →
      (∃ u ∈ M.admissibleControls B, ∃ S, M.IsSolution u S ∧ M.IsOptimal c B u S) ∧
      ∀ u ∈ M.admissibleControls B, ∀ S, M.IsSolution u S → M.IsOptimal c B u S →
        (∃ A, M.IsAdjointSolution c S A) ∧
        (∀ A A', M.IsAdjointSolution c S A → M.IsAdjointSolution c S A' →
          A.p.val =ᵐ[volume.restrict M.Q] A'.p.val ∧ A.q.val =ᵐ[volume.restrict M.Q] A'.q.val ∧
            A.r.val =ᵐ[volume.restrict M.Q] A'.r.val) ∧
        ∀ A, M.IsAdjointSolution c S A →
          (∀ v ∈ M.admissibleControls B,
            0 ≤ ∫ z in M.Q, (A.r.val z + c.α₅ * u z) * (v z - u z)) ∧
          (0 < c.α₅ →
            (∀ v ∈ M.admissibleControls B,
              ∫ z in M.Q, (u z + A.r.val z / c.α₅) ^ 2 ≤
                ∫ z in M.Q, (v z + A.r.val z / c.α₅) ^ 2) ∧
            u =ᵐ[volume.restrict M.Q]
              fun z => max (B.umin z) (min (B.umax z) (-A.r.val z / c.α₅)))

end WantedExt.Biology.CancerGenomics.ViscousCHKSNutrientControlWanted
