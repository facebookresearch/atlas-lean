/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Economics.StationaryPeakWarmingWanted

/-! # Stationary warming with instantaneous temperature response -/

open Filter Set
open MathlibExt.Economics.CumulativeEmissionsWanted
open WantedExt.Economics.StationaryPeakWarmingWanted

namespace WantedExt.Economics

/-- Let `ζ, γ, φ, ϕ, η` be positive with `η ≠ 1`, and `n, g, ρ, δ, gtilde` real. Write
`r = ρ - n + (η - 1) g`, `a = ρ - n + (η - 1) gtilde`, `b₀ = γ ζ² / ϕ` and `c = a φ / ϕ`.

On a nonempty open interval of nonnegative times, assume differentiable paths for consumption
`C`, emissions `E`, cumulative emissions `S`, capital `K` and multipliers `L, M` for `S, K`.
Both `C` and `K` are positive. Production `f` is positive and differentiable on positive capital.
Use `outputPerWorker` at temperature `ζ S` for output `q`, so `S' = E` and
`K' = q - C - (δ + n + g) K` are the state equations. The Hamiltonian is
`H = C^(1-η)/(1-η) - L E + M K'`, with the capital drift substituted before differentiation.
Assume the partials in `C, E` vanish and `L' = r L + H_S`, `M' = r M - H_K`.
Then `M = C^(-η)`, `L = M q (φ - ϕ E)`, `L' = r L - C^(-η) q γ ζ² S` and
`q_K - δ = η (C'/C + g) + ρ`. If also `C'/C = q'/q = gtilde - g` throughout the interval,
then `E' = a (E - φ/ϕ) + b₀ S` and `S'' = a S' + b₀ S - c` there.

Independently of path existence, `b₀ > 0` and the stationary equation holds exactly at `c/b₀`.
When `gtilde = g`, its warming `T₀ = ζ (c/b₀)` is `r φ / (ζ γ)`. At every rate `ε > 0` the
delayed closed form `stationaryWarming` equals `((ρ - n + ε)/ε) T₀`. Its ratio to nonzero `T₀`
tends to one as `ε` tends to infinity. This compares expressions, with division by zero defined
as zero in Lean; it does not assert that any trajectory is optimal or attains a maximum.

The source gives an approximation in (29) for delayed warming and an exact expression in the
instantaneous model. It does not prove the ratio limit explicitly. In the display after (37)
that imposes balanced growth, the stock term lacks the divisor `ϕ`; here the coefficient follows
from dividing the preceding identity by `-ϕ`, in agreement with the discussion on p. 116.

Source: [S. Dietz and F. Venmans, *Cumulative carbon emissions and economic policy: In search
of general principles* (p. 112, (5)–(8); p. 116, discussion of b and (28); p. 117, Corollary 1,
(29); pp. 125–126, Appendix C, (35)–(37) and subsequent displays)][dietzVenmans2019]. -/
public theorem_wanted cumulativeEmissions_instantPeakWarming
    (ζ γ φ ϕ n g ρ η δ gtilde : ℝ)
    (hζ : 0 < ζ) (hγ : 0 < γ) (hφ : 0 < φ) (hϕ : 0 < ϕ) (hη : 0 < η) (hη1 : η ≠ 1) :
    let r := effectiveDiscount ρ n η g
    let a := effectiveDiscount ρ n η gtilde
    let b₀ := γ * ζ ^ 2 / ϕ
    let c := a * φ / ϕ
    let T₀ := ζ * (c / b₀)
    let delayed := fun ε ↦ stationaryWarming ρ n η g ε ζ γ φ ϕ
    (∀ (f : ℝ → ℝ), DifferentiableOn ℝ f (Ioi 0) → (∀ k ∈ Ioi 0, 0 < f k) →
      ∀ l u : ℝ, 0 ≤ l → l < u →
      ∀ C E S K L M : ℝ → ℝ,
      let I := Ioo l u
      let q := fun t ↦ outputPerWorker f γ φ ϕ (K t) (E t) (ζ * S t)
      let H := fun t x e s k ↦
        currentValueHamiltonian f 0 ζ γ φ ϕ n g η δ x e s (ζ * s) k (L t) 0 (M t)
      DifferentiableOn ℝ C I → DifferentiableOn ℝ E I → DifferentiableOn ℝ S I →
      DifferentiableOn ℝ K I → DifferentiableOn ℝ L I → DifferentiableOn ℝ M I →
      (∀ t ∈ I, 0 < C t ∧ 0 < K t ∧ deriv S t = E t ∧
        deriv K t = q t - C t - (δ + n + g) * K t) →
      (∀ t ∈ I,
        deriv (fun x ↦ H t x (E t) (S t) (K t)) (C t) = 0 ∧
        deriv (fun e ↦ H t (C t) e (S t) (K t)) (E t) = 0 ∧
        deriv L t = r * L t + deriv (fun s ↦ H t (C t) (E t) s (K t)) (S t) ∧
        deriv M t = r * M t - deriv (fun k ↦ H t (C t) (E t) (S t) k) (K t)) →
      (∀ t ∈ I,
        M t = C t ^ (-η) ∧
        L t = C t ^ (-η) * q t * (φ - ϕ * E t) ∧
        deriv L t = r * L t - C t ^ (-η) * q t * γ * ζ ^ 2 * S t ∧
        deriv (fun k ↦ outputPerWorker f γ φ ϕ k (E t) (ζ * S t)) (K t) - δ =
          η * (deriv C t / C t + g) + ρ) ∧
      ((∀ t ∈ I, deriv C t / C t = gtilde - g ∧ deriv q t / q t = gtilde - g) →
        ∀ t ∈ I, deriv E t = a * (E t - φ / ϕ) + b₀ * S t ∧
          HasDerivAt (deriv S) (a * deriv S t + b₀ * S t - c) t)) ∧
    0 < b₀ ∧
    (∀ s : ℝ, 0 = a * 0 + b₀ * s - c ↔ s = c / b₀) ∧
    (gtilde = g →
      T₀ = r * φ / (ζ * γ) ∧
      (∀ ε : ℝ, 0 < ε → delayed ε = (ρ - n + ε) / ε * T₀) ∧
      (T₀ ≠ 0 → Tendsto (fun ε ↦ delayed ε / T₀) atTop (nhds 1)))

end WantedExt.Economics
