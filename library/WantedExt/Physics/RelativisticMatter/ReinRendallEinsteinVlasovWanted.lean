/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Rein–Rendall global existence for the spherically symmetric Einstein–Vlasov system

Schwarzschild coordinates: `g = -e^{2μ(t,r)} dt² + e^{2λ(t,r)} dr² + r² dΩ²`, written in Cartesian
form `g = -e^{2μ} dt² + δᵢⱼ dxⁱ dxʲ + (e^{2λ} - 1)(x · dx)²/r²`. This is continuous at the centre
when `λ(t, 0) = 0`, but `λ = r` shows that it need not be differentiable there. For solutions the
field equations give `λ = O(r²)`. The distribution function is `f(t, x, v) ≥ 0` with `x, v ∈ ℝ³`,
`v` the momentum in an orthonormal frame and particles of rest mass `1`.
-/

@[expose] public section

open Set Filter Topology Matrix Real MeasureTheory
open WantedExt.Physics.BlackHoles
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.RelativisticMatter

/-- The energy density `ρ(t, x) = ∫ √(1 + |v|²) f(t, x, v) dv`. -/
def rmVlasovEnergyDensity (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    ℝ :=
  ∫ v, √(1 + v ⬝ᵥ v) * f t x v

/-- The radial pressure `p(t, x) = ∫ ((x · v)/r)² f(t, x, v) dv / √(1 + |v|²)`, `r = |x|`. -/
def rmVlasovRadialPressure (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (t : ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  ∫ v, ((x ⬝ᵥ v) / bhEuclidRadius x) ^ 2 * f t x v / √(1 + v ⬝ᵥ v)

/-- The spherically symmetric Vlasov operator in Schwarzschild coordinates:
`∂_t f + e^{μ-λ} v/√(1+|v|²) · ∂_x f - (λ̇ (x·v)/r + e^{μ-λ} μ' √(1+|v|²)) (x/r) · ∂_v f`,
with `μ, λ` functions of `(t, r)`, `r = |x|`, dots and primes `∂_t` and `∂_r`; `∂_t` is taken within
`[0, ∞)`, so that it is one-sided at the initial time. -/
def rmVlasovOp (μ lam : ℝ → ℝ → ℝ) (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (t : ℝ)
    (x v : Fin 3 → ℝ) : ℝ :=
  let r := bhEuclidRadius x
  let e := Real.exp (μ t r - lam t r)
  let ε := √(1 + v ⬝ᵥ v)
  derivWithin (fun s => f s x v) (Ici 0) t + e * ε⁻¹ * fderiv ℝ (fun y => f t y v) x v -
    (derivWithin (fun s => lam s r) (Ici 0) t * (x ⬝ᵥ v) / r + e * deriv (fun s => μ t s) r * ε) *
      (r⁻¹ * fderiv ℝ (fun w => f t x w) v x)

/-- `(μ, λ, f)` solves the spherically symmetric Einstein–Vlasov system on `[0, T)`: `f ≥ 0` is
`C¹`, spherically symmetric (`f(t, Ax, Av) = f(t, x, v)` for orthogonal `A`) and compactly
supported in `(x, v)` at each time; `μ`, `λ` are `C¹` on `[0, T) × [0, ∞)` with regular centre
`λ(t, 0) = 0` and `λ, μ → 0` as `r → ∞`; `f` satisfies the Vlasov equation and the field
equations `e^{-2λ}(2rλ' - 1) + 1 = 8πr²ρ`, `e^{-2λ}(2rμ' + 1) - 1 = 8πr²p` hold. -/
def rmIsEinsteinVlasovSolution (T : ℝ) (μ lam : ℝ → ℝ → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => f p.1 p.2.1 p.2.2)
    (Ico 0 T ×ˢ univ) ∧
  (∀ t x v, 0 ≤ f t x v) ∧
  (∀ t x v (A : Matrix (Fin 3) (Fin 3) ℝ), Aᵀ * A = 1 → f t (A *ᵥ x) (A *ᵥ v) = f t x v) ∧
  (∀ t ∈ Ico 0 T, ∃ R, ∀ x v, R < bhEuclidRadius x ∨ R < bhEuclidRadius v → f t x v = 0) ∧
  ContDiffOn ℝ 1 (fun p : ℝ × ℝ => μ p.1 p.2) (Ico 0 T ×ˢ Ici 0) ∧
  ContDiffOn ℝ 1 (fun p : ℝ × ℝ => lam p.1 p.2) (Ico 0 T ×ˢ Ici 0) ∧
  (∀ t ∈ Ico 0 T, lam t 0 = 0 ∧ Tendsto (lam t) atTop (𝓝 0) ∧ Tendsto (μ t) atTop (𝓝 0)) ∧
  (∀ t ∈ Ico 0 T, ∀ x v, x ≠ 0 → rmVlasovOp μ lam f t x v = 0) ∧
  ∀ t ∈ Ico 0 T, ∀ x : Fin 3 → ℝ, x ≠ 0 →
    let r := bhEuclidRadius x
    Real.exp (-2 * lam t r) * (2 * r * deriv (lam t) r - 1) + 1 =
        8 * π * r ^ 2 * rmVlasovEnergyDensity f t x ∧
      Real.exp (-2 * lam t r) * (2 * r * deriv (μ t) r + 1) - 1 =
        8 * π * r ^ 2 * rmVlasovRadialPressure f t x

/-- The Cartesian form `-e^{2μ} dt² + δᵢⱼ dxⁱ dxʲ + (e^{2λ} - 1)(x · dx)²/r²` of the spherically
symmetric metric at the spacetime point `X = (t, x)`. -/
def rmVlasovSpacetimeMetric (μ lam : ℝ → ℝ → ℝ) (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let x : Fin 3 → ℝ := ![X 1, X 2, X 3]
  let r := bhEuclidRadius x
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => ℝ)
      (Fin.cases (motive := fun _ => ℝ) (-Real.exp (2 * μ (X 0) r)) (fun _ => 0) j)
      (fun a => Fin.cases (motive := fun _ => ℝ) 0
        (fun b => (if a = b then 1 else 0) + (Real.exp (2 * lam (X 0) r) - 1) * x a * x b / r ^ 2)
        j) i

/-- `f₀` is a spherically symmetric initial datum: a nonnegative `C¹` function on `ℝ⁶` with compact
support, `f₀(Ax, Av) = f₀(x, v)` for orthogonal `A`, and `2 m₀(r) < r` for all `r > 0`, where
`m₀(r) = ∫_{|y|<r} ρ₀(y) dy` and `ρ₀ = ∫ √(1+|v|²) f₀ dv`. -/
def rmIsSphericalDatum (f₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => f₀ p.1 p.2) ∧ (∀ x v, 0 ≤ f₀ x v) ∧
  (∃ R, ∀ x v, R < bhEuclidRadius x ∨ R < bhEuclidRadius v → f₀ x v = 0) ∧
  (∀ x v (A : Matrix (Fin 3) (Fin 3) ℝ), Aᵀ * A = 1 → f₀ (A *ᵥ x) (A *ᵥ v) = f₀ x v) ∧
  ∀ r > 0, 2 * (∫ y in {y : Fin 3 → ℝ | bhEuclidRadius y < r},
    ∫ v, √(1 + v ⬝ᵥ v) * f₀ y v) < r

/-- **Rein–Rendall theorem (1992; erratum 1996).** (a) For every spherically symmetric datum
`0 ≤ f° ∈ C¹_c(ℝ⁶)` with `2m°(r) < r` for all `r > 0` (`rmIsSphericalDatum`) there is a local `C¹`
solution with `f(0) = f°`; it is unique; and a solution on `[0, T)` whose momentum support
`sup{|v| : f(s, x, v) ≠ 0, s < T}` is bounded extends to `[0, T + η)` for some `η > 0`. (b) For
every `R > 0` there is `ε > 0`, depending only on `R`, such that for every such datum `f°` that is
supported in `{|x| ≤ R, |v| ≤ R}` with `f° ≤ ε`, the solution exists for all `t ≥ 0`, the matter
disperses (`sup_x ρ(t, x) → 0`), and the spacetime is future causally geodesically complete.

Sources: G. Rein and A. D. Rendall, Global existence of solutions of the spherically symmetric
Vlasov–Einstein system with small initial data, Comm. Math. Phys. 150 (1992), 561–583;
Erratum, Comm. Math. Phys. 176 (1996), 475–478. -/
public theorem_wanted rein_rendall_spherical_einstein_vlasov :
    (∀ f₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ, rmIsSphericalDatum f₀ →
      (∃ T > 0, ∃ μ lam f, rmIsEinsteinVlasovSolution T μ lam f ∧ ∀ x v, f 0 x v = f₀ x v) ∧
      (∀ T, ∀ μ₁ lam₁ f₁ μ₂ lam₂ f₂, rmIsEinsteinVlasovSolution T μ₁ lam₁ f₁ →
        rmIsEinsteinVlasovSolution T μ₂ lam₂ f₂ → (∀ x v, f₁ 0 x v = f₀ x v) →
        (∀ x v, f₂ 0 x v = f₀ x v) → ∀ t ∈ Ico 0 T, ∀ x v r, 0 ≤ r →
          f₁ t x v = f₂ t x v ∧ μ₁ t r = μ₂ t r ∧ lam₁ t r = lam₂ t r) ∧
      ∀ T > 0, ∀ μ lam f, rmIsEinsteinVlasovSolution T μ lam f → (∀ x v, f 0 x v = f₀ x v) →
        (∃ P, ∀ t ∈ Ico 0 T, ∀ x v, f t x v ≠ 0 → bhEuclidRadius v ≤ P) →
        ∃ η > 0, ∃ μ' lam' f', rmIsEinsteinVlasovSolution (T + η) μ' lam' f' ∧
          ∀ t ∈ Ico 0 T, ∀ x v r, f' t x v = f t x v ∧ μ' t r = μ t r ∧ lam' t r = lam t r) ∧
    ∀ R > 0, ∃ ε > 0, ∀ f₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ, rmIsSphericalDatum f₀ →
      (∀ x v, R < bhEuclidRadius x ∨ R < bhEuclidRadius v → f₀ x v = 0) → (∀ x v, f₀ x v ≤ ε) →
      ∃ μ lam f, (∀ T, rmIsEinsteinVlasovSolution T μ lam f) ∧ (∀ x v, f 0 x v = f₀ x v) ∧
        (∀ e > 0, ∃ t₀, ∀ t ≥ t₀, ∀ x, rmVlasovEnergyDensity f t x ≤ e) ∧
        ∀ X W : Fin 4 → ℝ, 0 ≤ X 0 → W ≠ 0 →
          Matrix.toBilin' (rmVlasovSpacetimeMetric μ lam X) W W ≤ 0 → 0 < W 0 →
          ∃ γ w : ℝ → Fin 4 → ℝ, γ 0 = X ∧ w 0 = W ∧
            bhIsGeodesicOn (rmVlasovSpacetimeMetric μ lam) γ w (Ici 0)

end WantedExt.Physics.RelativisticMatter
