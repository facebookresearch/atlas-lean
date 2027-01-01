/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Hintz–Vasy nonlinear stability of slowly rotating Kerr–de Sitter black holes

Spacetime points are `x = (t_*, y)` with `y ∈ ℝ³` and area radius `r = |y|`; the initial
surface is `Σ₀ = {t_* = 0} × A` for a closed annulus `A = {r₁ ≤ |y| ≤ r₂}` reaching slightly
beyond the event and cosmological horizons, and its future domain of dependence is
`{t_* ≥ 0} × A`. Kerr–de Sitter metrics are given in this horizon-regular form by a reference
family `gref M a`, required to be pullbacks of `bhKerrDeSitterMetric M a` under stationary charts.
-/

@[expose] public section

open Set Filter Topology Matrix Real MeasureTheory
open scoped ContDiff
open KaluzaKlein (pd)

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The Kerr–de Sitter metric with mass `M`, rotation `a` and cosmological constant `Λ` in
Boyer–Lindquist coordinates `x = (t, r, θ, φ)`:
`g = -(Δ_r/(ϱ²β²)) (dt - a sin²θ dφ)² + (Δ_θ sin²θ/(ϱ²β²)) (a dt - (r² + a²) dφ)²
  + ϱ² (dr²/Δ_r + dθ²/Δ_θ)`, with `Δ_r = (r² + a²)(1 - Λr²/3) - 2Mr`,
`Δ_θ = 1 + (Λa²/3) cos²θ`, `ϱ² = r² + a² cos²θ`, `β = 1 + Λa²/3`. -/
def bhKerrDeSitterMetric (Λ M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let Δr := (r ^ 2 + a ^ 2) * (1 - Λ * r ^ 2 / 3) - 2 * M * r
  let Δθ := 1 + Λ * a ^ 2 / 3 * cos θ ^ 2
  let ρ2 := r ^ 2 + a ^ 2 * cos θ ^ 2
  let β := 1 + Λ * a ^ 2 / 3
  let c := ρ2 * β ^ 2
  !![-(Δr / c) + Δθ * sin θ ^ 2 * a ^ 2 / c, 0, 0,
       Δr * a * sin θ ^ 2 / c - Δθ * sin θ ^ 2 * a * (r ^ 2 + a ^ 2) / c;
     0, ρ2 / Δr, 0, 0;
     0, 0, ρ2 / Δθ, 0;
     Δr * a * sin θ ^ 2 / c - Δθ * sin θ ^ 2 * a * (r ^ 2 + a ^ 2) / c, 0, 0,
       -(Δr * a ^ 2 * sin θ ^ 4 / c) + Δθ * sin θ ^ 2 * (r ^ 2 + a ^ 2) ^ 2 / c]

/-- **Hintz–Vasy theorem (2018).** Let `Λ > 0`, `M₀ > 0` with `9ΛM₀² < 1`, and let `r₁ < r₂` be
radii just inside the event horizon and just outside the cosmological horizon of the
Schwarzschild–de Sitter metric, `A = {r₁ ≤ |y| ≤ r₂}`. For `(M, a)` within `d` of `(M₀, 0)` let
`gref M a` be Kerr–de Sitter metrics in horizon-regular coordinates that depend smoothly on
`(M, a, x)`: smooth Lorentzian solutions of `Ric = Λ g` on `ℝ × A`, smooth on the larger region
`{r₁/2 < |y| < 2 r₂}` away from the singularity at `r = 0`, stationary in `t_*`, each locally
isometric off the axis to `bhKerrDeSitterMetric Λ M a` by a chart commuting with time translation.
The slices of constant `t_*` are spacelike throughout the closed annulus. The first form of this
question asked for that only on an open set that is dense in `Σ₀`; where `Σ₀` is null, `k_ref` need
not be square integrable, and the bound on `k - k_ref` can then be empty.
The two boundaries `|y| = r₁` and `|y| = r₂` are spacelike, and future directed causal curves leave
`ℝ × A` through them. Then there are `a₀ > 0`, `N`, `α > 0`, and for each `|a| < a₀` constants
`ε > 0`, `C` such that: for all initial data `(h, k)` on `A` satisfying the constraint equations
`R_h + (tr k)² - |k|² = 2Λ`, `div k - d tr k = 0`, with
`‖h - h_ref‖²_{H^N} + ‖k - k_ref‖²_{H^{N-1}} < ε²` from the data induced by `gref M₀ a`, there is a
smooth solution `g` of `Ric(g) = Λ g` on the whole future domain of dependence `{t_* ≥ 0} × A`
inducing `(h, k)` on `Σ₀`, parameters `(M₁, a₁)` close to `(M₀, a)`, and a diffeomorphism `Ψ` of
`{t_* ≥ 0} × A` with smooth inverse (putting `g` in a generalized wave gauge) with
`Ψ^* g - gref M₁ a₁ = O(e^{-αt_*})` together with all derivatives.

Source: P. Hintz and A. Vasy, The global non-linear stability of the Kerr–de Sitter family of
black holes, Acta Math. 220 (2018), 1–206. -/
public theorem_wanted hintz_vasy_kerr_de_sitter_stability (Λ M₀ : ℝ) (hΛ : 0 < Λ)
    (hM₀ : 0 < M₀) (hsub : 9 * Λ * M₀ ^ 2 < 1) (r₁ r₂ : ℝ) (hr : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hre : ∃ re rc, r₁ < re ∧ re < rc ∧ rc < r₂ ∧
      (re ^ 2) * (1 - Λ * re ^ 2 / 3) - 2 * M₀ * re = 0 ∧
      (rc ^ 2) * (1 - Λ * rc ^ 2 / 3) - 2 * M₀ * rc = 0 ∧
      ∀ r ∈ Ioo re rc, 0 < r ^ 2 * (1 - Λ * r ^ 2 / 3) - 2 * M₀ * r)
    (gref : ℝ → ℝ → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (d : ℝ) (hd : 0 < d)
    (hgref : ∀ M ∈ Ioo (M₀ - d) (M₀ + d), ∀ a ∈ Ioo (-d) d,
      bhIsSmoothLorentzianOn (gref M a)
      {x | r₁ / 2 < bhEuclidRadius ![x 1, x 2, x 3] ∧ bhEuclidRadius ![x 1, x 2, x 3] < 2 * r₂})
    (hgrefC : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × (Fin 4 → ℝ) => gref p.1 p.2.1 p.2.2 i j)
      (Ioo (M₀ - d) (M₀ + d) ×ˢ Ioo (-d) d ×ˢ
        {x | r₁ / 2 < bhEuclidRadius ![x 1, x 2, x 3] ∧ bhEuclidRadius ![x 1, x 2, x 3] < 2 * r₂}))
    (hgrefB : ∀ M ∈ Ioo (M₀ - d) (M₀ + d), ∀ a ∈ Ioo (-d) d, ∀ x : Fin 4 → ℝ,
      let ρ : (Fin 4 → ℝ) → ℝ := fun z => bhEuclidRadius ![z 1, z 2, z 3]
      (ρ x = r₁ ∨ ρ x = r₂ → Matrix.toBilin' (gref M a x)⁻¹ (bhGrad ρ x) (bhGrad ρ x) < 0) ∧
        (ρ x = r₁ → 0 < Matrix.toBilin' (gref M a x)⁻¹ (Pi.single 0 1) (bhGrad ρ x)) ∧
        (ρ x = r₂ → Matrix.toBilin' (gref M a x)⁻¹ (Pi.single 0 1) (bhGrad ρ x) < 0))
    (hgrefE : ∀ M ∈ Ioo (M₀ - d) (M₀ + d), ∀ a ∈ Ioo (-d) d, ∀ x : Fin 4 → ℝ,
      r₁ ≤ bhEuclidRadius ![x 1, x 2, x 3] →
      bhEuclidRadius ![x 1, x 2, x 3] ≤ r₂ →
        ∀ i j, KaluzaKlein.ricci (gref M a) x i j = Λ * gref M a x i j)
    (hgrefS : ∀ M ∈ Ioo (M₀ - d) (M₀ + d), ∀ a ∈ Ioo (-d) d,
      ∀ (x : Fin 4 → ℝ) (s : ℝ), gref M a (x + s • Pi.single 0 1) = gref M a x)
    (hgrefTime : ∀ M ∈ Ioo (M₀ - d) (M₀ + d), ∀ a ∈ Ioo (-d) d,
      ∀ y : Fin 3 → ℝ, r₁ ≤ bhEuclidRadius y → bhEuclidRadius y ≤ r₂ →
        Matrix.toBilin' (gref M a (bhSpacetimePoint 0 y))⁻¹
          (Pi.single 0 1) (Pi.single 0 1) < 0)
    (hgrefK : ∀ M ∈ Ioo (M₀ - d) (M₀ + d), ∀ a ∈ Ioo (-d) d,
      ∃ Θ : (Fin 4 → ℝ) → Fin 4 → ℝ, ∃ E : Set (Fin 4 → ℝ), IsOpen E ∧
      Dense {y : Fin 3 → ℝ | bhSpacetimePoint 0 y ∈ E} ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x => Θ x i) E) ∧
      ∀ x ∈ E, (∀ s : ℝ, Θ (x + s • Pi.single 0 1) = Θ x + s • Pi.single 0 1) ∧
        Θ x 1 = bhEuclidRadius ![x 1, x 2, x 3] ∧
        Matrix.toBilin' (gref M a x)⁻¹ (Pi.single 0 1) (Pi.single 0 1) < 0 ∧
        (bhJacobian Θ x)ᵀ * bhKerrDeSitterMetric Λ M a (Θ x) * bhJacobian Θ x = gref M a x) :
    let A : Set (Fin 3 → ℝ) := {y | r₁ ≤ bhEuclidRadius y ∧ bhEuclidRadius y ≤ r₂}
    let D : Set (Fin 4 → ℝ) := {x | 0 ≤ x 0 ∧ ![x 1, x 2, x 3] ∈ A}
    ∃ (a₀ : ℝ) (N : ℕ) (α : ℝ), 0 < a₀ ∧ a₀ ≤ d ∧ 1 ≤ N ∧ 0 < α ∧ ∀ a : ℝ, |a| < a₀ →
      ∃ ε C : ℝ, 0 < ε ∧ ∀ h k : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
        bhIsSmoothRiemannianOn h {y | r₁ / 2 < bhEuclidRadius y ∧ bhEuclidRadius y < 2 * r₂} →
        (∀ i j, ContDiff ℝ ∞ (fun y => k y i j)) → (∀ y, (k y)ᵀ = k y) →
        (∀ y ∈ A, KaluzaKlein.scalar h y + (∑ i, ∑ j, (h y)⁻¹ i j * k y i j) ^ 2 -
          (∑ i, ∑ j, ∑ p, ∑ q, (h y)⁻¹ i p * (h y)⁻¹ j q * k y i j * k y p q) = 2 * Λ) →
        (∀ y ∈ A, ∀ j, ∑ i, ∑ l, (h y)⁻¹ i l * (pd l (fun z => k z i j) y -
          ∑ p, (coordChristoffel h y p l i * k y p j + coordChristoffel h y p l j * k y i p)) -
          pd j (fun z => ∑ i, ∑ l, (h z)⁻¹ i l * k z i l) y = 0) →
        (∑ i, ∑ j, (bhSobolevNormSq N A
            (fun y => h y i j - bhInducedMetricSlice (gref M₀ a) y i j) +
          bhSobolevNormSq (N - 1) A
            (fun y => k y i j - bhInducedSecondFFSlice (gref M₀ a) y i j)) < ε ^ 2) →
        ∃ (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (M₁ a₁ : ℝ)
          (Ψ : (Fin 4 → ℝ) → Fin 4 → ℝ),
          (∃ O, D ⊆ O ∧ bhIsSmoothLorentzianOn g O) ∧
          (∀ x ∈ D, ∀ i j, KaluzaKlein.ricci g x i j = Λ * g x i j) ∧
          (∀ y ∈ A, bhInducedMetricSlice g y = h y ∧ bhInducedSecondFFSlice g y = k y) ∧
          M₁ ∈ Ioo (M₀ - d) (M₀ + d) ∧ a₁ ∈ Ioo (-d) d ∧ |M₁ - M₀| + |a₁ - a| ≤ C * ε ∧
          BijOn Ψ D D ∧ (∀ i, ContDiff ℝ ∞ (fun x => Ψ x i)) ∧
          (∃ Ξ : (Fin 4 → ℝ) → Fin 4 → ℝ, (∀ i, ContDiff ℝ ∞ (fun x => Ξ x i)) ∧
            ∀ x ∈ D, Ξ (Ψ x) = x) ∧
          ∀ (n : ℕ) (i j : Fin 4), ∃ Cn : ℝ, ∀ x ∈ D,
            ‖iteratedFDeriv ℝ n (fun z => ((bhJacobian Ψ z)ᵀ * g (Ψ z) * bhJacobian Ψ z) i j -
              gref M₁ a₁ z i j) x‖ ≤ Cn * Real.exp (-α * x 0)

end WantedExt.Physics.BlackHoles
