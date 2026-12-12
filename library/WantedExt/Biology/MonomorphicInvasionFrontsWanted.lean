/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic

/-! # Formal monomorphic invasion fronts -/

@[expose] public section

namespace WantedExt.Biology.MonomorphicInvasionFrontsWanted

open Filter MeasureTheory Set
open scoped Topology

/-- The fitness `R(y, P) = r(y) - P / P_M`: proliferation `r` with a linear pressure penalty. -/
noncomputable def fitness (r : ℝ → ℝ) (P_M y P : ℝ) : ℝ := r y - P / P_M

/-- The WKB phase is `ε log n_ε`; it is used where the density is positive. -/
noncomputable def logarithmicPhase (ε : ℝ) (N : ℝ → ℝ → ℝ) (z y : ℝ) : ℝ :=
  ε * Real.log (N z y)

/-- The travelling WKB residual
`-(c + μ(y) P′(z)) ∂_z u - ε μ(y) P″(z) - ε ∂²_yy u - (∂_y u)² - R(y, P(z))`, with
`R(y, P) = r(y) - P / P_M`: the residual of `ε ∂_t n - ε ∂_x(n μ(y) ∂_x P) = ε² ∂²_yy n + n R(y, P)`
after substituting `n = exp(u / ε)` in `z = x - c t` and dividing by `n`. Setting `ε = 0`
gives the Hamilton–Jacobi equation at leading order. -/
noncomputable def wkbResidual (ε c P_M : ℝ) (μ r P : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (z y : ℝ) : ℝ :=
  -(c + μ y * deriv P z) * deriv (fun s => u s y) z -
    ε * μ y * deriv (deriv P) z -
    ε * deriv (deriv (u z)) y - (deriv (u z) y) ^ 2 - fitness r P_M y (P z)

/-- Realisation of a formal monomorphic profile by travelling WKB approximations: there are
`N_ε(z, y) ≥ 0` (`ε > 0`), integrable in `y` on `(0, Y)`, with `∂_y N_ε = 0` at `y = 0` and
`y = Y`, positive with `ε log N_ε(z, y) → u(z, y)` for `P(z) > 0` and `0 < y < Y`, and with
`∫ N_ε(z, y) f(y) dy → ρ(z) f(ȳ(z))` for every `z` and every `f` continuous on `[0, Y]`, as
`ε → 0⁺`. Here `z = x - c t` is the travelling coordinate and `ȳ(z)` the concentration point.
These are approximations: the model is imposed only at leading order, in the formal front. -/
def FormalApproximation (Y : ℝ) (P ρ ybar : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ N : ℝ → ℝ → ℝ → ℝ,
    (∀ ε > 0, ∀ z,
      IntegrableOn (N ε z) (Ioo 0 Y) ∧
      (∀ y ∈ Icc 0 Y, 0 ≤ N ε z y) ∧
      HasDerivAt (N ε z) 0 0 ∧ HasDerivAt (N ε z) 0 Y) ∧
    (∀ z, 0 < P z → ∀ y ∈ Ioo 0 Y,
      (∀ ε > 0, 0 < N ε z y) ∧
      Tendsto (fun ε => logarithmicPhase ε (N ε) z y)
        (𝓝[>] 0) (𝓝 (u z y))) ∧
    ∀ z, ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 Y) →
      Tendsto (fun ε => ∫ y in Ioo 0 Y, N ε z y * f y)
        (𝓝[>] 0) (𝓝 (ρ z * f (ybar z)))

/-- A formal leading-order monomorphic travelling front with speed `c`: `c > 0`, and there are
`P`, `ρ`, `ȳ` and `u` with `ȳ(z) ∈ [0, Y]`, `P(z) ∈ [0, P_M]` and `ρ(z) ∈ [0, ρ_M]` for every
`z`, a formal approximation of `(P, ρ, ȳ, u)`, `P = P_M r(ȳ)` and `ρ = Π⁻¹(P)`, `ȳ`
nondecreasing and `ρ` nonincreasing, both strictly monotone on the occupied region
`{z | P(z) > 0}`, `ȳ → 0` and `ρ → ρ_M` at `-∞`, `ȳ → Y` and `ρ → 0` at `+∞`, and, wherever
`P(z) > 0`: `ȳ(z) ∈ (0, Y)`, `u(z, ·) ≤ 0` with `u(z, ȳ(z)) = 0`, `∂_y u = 0` and
`∂²_yy u < 0` at `ȳ(z)`, the residual with `ε = 0` vanishing for `0 < y < Y`, and
`(c + μ(ȳ) P′) ȳ′ = ∂_y R(ȳ, P) / ∂²_yy u(z, ȳ)`. Classical differentiability is assumed
wherever a derivative occurs. Finite-mutation solutions are not required to converge. -/
def FormalFront (Y P_M ρ_M c : ℝ) (μ r pressureInverse : ℝ → ℝ) : Prop :=
  0 < c ∧
  ∃ (P ρ ybar : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    (∀ z, ybar z ∈ Icc 0 Y ∧ P z ∈ Icc 0 P_M ∧ ρ z ∈ Icc 0 ρ_M) ∧
    FormalApproximation Y P ρ ybar u ∧
    (∀ z, P z = P_M * r (ybar z) ∧ ρ z = pressureInverse (P z)) ∧
    Monotone ybar ∧ Antitone ρ ∧
    StrictMonoOn ybar {z | 0 < P z} ∧ StrictAntiOn ρ {z | 0 < P z} ∧
    Tendsto ybar atBot (𝓝 0) ∧ Tendsto ybar atTop (𝓝 Y) ∧
    Tendsto ρ atBot (𝓝 ρ_M) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∀ z, 0 < P z →
      ybar z ∈ Ioo 0 Y ∧
      DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ ybar z ∧
      (∀ y ∈ Icc 0 Y, u z y ≤ 0) ∧ u z (ybar z) = 0 ∧
      HasDerivAt (u z) 0 (ybar z) ∧
      DifferentiableAt ℝ (deriv (u z)) (ybar z) ∧
      deriv (deriv (u z)) (ybar z) < 0 ∧
      (∀ y ∈ Ioo 0 Y,
        DifferentiableAt ℝ (fun s => u s y) z ∧
        DifferentiableAt ℝ (u z) y ∧
        wkbResidual 0 c P_M μ r P u z y = 0) ∧
      (c + μ (ybar z) * deriv P z) * deriv ybar z =
        deriv (fun y => fitness r P_M y (P z)) (ybar z) /
          deriv (deriv (u z)) (ybar z)

/-- Formally, the pressure-driven phenotype model has a positive minimal speed
threshold, and every speed above it admits a monomorphic travelling front.
On occupied positions the phenotype strictly increases from `0` towards `Y`
and the density strictly decreases from its supremum `ρ_M` (approached at `-∞`) towards zero.
Pressure and density are slaved to phenotype. The mobility/proliferation
trade-off sorts proliferative cells into the bulk and more mobile, weakly
proliferative cells towards the leading edge.

The statement concerns the leading-order WKB system obtained by setting
`ε = 0` in `wkbResidual`; it does not assert rigorous convergence of exact
finite-mutation PDE solutions. Its approximating densities have finite mass,
zero phenotype boundary flux, pointwise logarithmic-phase convergence on
occupied positions and convergence against continuous phenotype test functions
to the weighted Dirac profile. The minimal speed is the least nonnegative
threshold above which all speeds give fronts; no front at the threshold is required.

Pressure attainability and a continuous strictly increasing inverse on the
entire pressure interval are explicit. Proliferation is continuous on the
closed phenotype interval and strictly decreasing there, with endpoint values
`r 0 = 1` and `r Y = 0`; these make the source's monotonicity and endpoint
regularity explicit. Interior differentiability interprets `∂_y R` classically.
Real parameters encode finite values. Explicitly, `Y, P_M, ρ_M > 0`; the mobility `μ` is
nondecreasing on `[0, Y]` with `0 < μ(0) < μ(Y)`; and the pressure law `Π` is continuous on
`[0, ∞)` with `Π(0) = 0` and is differentiable with `Π′ > 0` on `(0, ∞)`, with `Π(ρ_M) = P_M`.

Source: T. Lorenzi, K. J. Painter and C. Villa, "Phenotype structuring in collective
cell migration: a tutorial of mathematical models and methods", Journal of
Mathematical Biology (2025), "Concentration phenomena across travelling waves",
Equations (17), (49), (57), (58), (61)–(63), (65), (66), (68),
https://doi.org/10.1007/s00285-025-02223-y. -/
public theorem_wanted exists_monomorphic_invasion_fronts (Y P_M ρ_M : ℝ)
    (pressureLaw μ r pressureInverse : ℝ → ℝ)
    (hY : 0 < Y) (hP_M : 0 < P_M) (hρ_M : 0 < ρ_M)
    (hPressureContinuous : ContinuousOn pressureLaw (Ici 0)) (hPressureZero : pressureLaw 0 = 0)
    (hPressureDerivative : ∀ ρ > 0, DifferentiableAt ℝ pressureLaw ρ ∧ 0 < deriv pressureLaw ρ)
    (hattain : pressureLaw ρ_M = P_M)
    (hinv : ContinuousOn pressureInverse (Icc 0 P_M))
    (hinvMono : StrictMonoOn pressureInverse (Icc 0 P_M))
    (hinvRange : MapsTo pressureInverse (Icc 0 P_M) (Icc 0 ρ_M))
    (hinvRight : ∀ p ∈ Icc 0 P_M, pressureLaw (pressureInverse p) = p)
    (hinvLeft : ∀ ρ ∈ Icc 0 ρ_M, pressureInverse (pressureLaw ρ) = ρ)
    (hμ : MonotoneOn μ (Icc 0 Y)) (hμ0 : 0 < μ 0) (hμY : μ 0 < μ Y)
    (hr : StrictAntiOn r (Icc 0 Y)) (hrContinuous : ContinuousOn r (Icc 0 Y))
    (hr0 : r 0 = 1) (hrY : r Y = 0)
    (hrderiv : ∀ y ∈ Ioo 0 Y, DifferentiableAt ℝ r y) :
    ∃ cstar : ℝ, 0 < cstar ∧
      IsLeast {s : ℝ | 0 ≤ s ∧ ∀ c > s, FormalFront Y P_M ρ_M c μ r pressureInverse} cstar

end WantedExt.Biology.MonomorphicInvasionFrontsWanted
