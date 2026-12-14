/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.RealSVD
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The augmented common factor model for coherent mortality forecasts

Li and Lee extend the Lee–Carter method to a group of populations. Each population's log death
rates are its time mean plus the adjusted common effect `B(x) K(t)`, a leading component
`b(x, i) k(t, i)` of the residual matrix, and an error. The initial product `B(x) K₀(t)`, not
necessarily the adjusted product, is a leading component of the centered group matrix.
`IsAugmentedCommonFactorModel` states the fit, the time-series models of the time indices and
the forecasts.

Ages are `Fin (w + 1)` and sample years `Fin (T + 1)`. The intended group of populations is
finite, but the index type `ι` is arbitrary. Forecast years are natural numbers `t > T`, and
`Fin.last T` is the last sample year.

## References

* [N. Li and R. Lee, *Coherent mortality forecasts for a group of populations: an extension of
  the Lee–Carter method* ((1)–(4), (6), (8) and (11))][li2005coherent]
-/

@[expose] public section

namespace Domains.Economics.Actuarial.AugmentedCommonFactor

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι : Type*} {w T : ℕ}

-- The age–year matrix of log death rates centred at their time averages.
@[nolint docBlame]
noncomputable def centredLogRates (m : Fin (w + 1) → Fin (T + 1) → ℝ) :
    Matrix (Fin (w + 1)) (Fin (T + 1)) ℝ :=
  Matrix.of fun x t => Real.log (m x t) - (𝔼 s, Real.log (m x s))

-- `b(x) k(t)` is the first term `σ₁ u₁(x) v₁(t)` of a singular value decomposition
-- `M = U Σ Vᵀ` with nonnegative, nonincreasing singular values.
@[nolint docBlame]
def IsFirstSingularComponent (M : Matrix (Fin (w + 1)) (Fin (T + 1)) ℝ) (b : Fin (w + 1) → ℝ)
    (k : Fin (T + 1) → ℝ) : Prop :=
  ∃ (U : Matrix.orthogonalGroup (Fin (w + 1)) ℝ) (V : Matrix.orthogonalGroup (Fin (T + 1)) ℝ)
      (σ : Fin (T + 1) → ℝ),
    (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧ (∀ j, w + 1 ≤ j.val → σ j = 0) ∧
      M = (U : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ) *
        Matrix.of (fun i j => if i.val = j.val then σ j else 0) *
          Matrix.transpose (V : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) ∧
      ∀ x t, b x * k t = σ 0 * (U : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ) x 0 *
        (V : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) t 0

-- The forecast (11) of the log death rate at age `x` of population `i` in year `t`, from the
-- forecast time indices `K' t` and `k' i t`.
@[nolint docBlame]
noncomputable def forecastLogRate (m : ι → Fin (w + 1) → Fin (T + 1) → ℝ) (B : Fin (w + 1) → ℝ)
    (K : Fin (T + 1) → ℝ) (b : ι → Fin (w + 1) → ℝ) (k : ι → Fin (T + 1) → ℝ) (K' : ℕ → ℝ)
    (k' : ι → ℕ → ℝ) (i : ι) (x : Fin (w + 1)) (t : ℕ) : ℝ :=
  Real.log (m i x (Fin.last T)) + B x * (K' t - K (Fin.last T)) +
    b i x * (k' i t - k i (Fin.last T))

/-- **The augmented common factor model for coherent mortality forecasts.** Let `m(x, t, i) > 0`
be the death rate at age `x = 0, …, w` in year `t = 0, …, T` of population `i` (the intended group
is finite, though finiteness is not assumed),
`m_G(x, t) > 0` the death rate of the group as a whole, `e_G(t)` the group's average life
expectancy in year `t`, and `e₀` the map from a schedule of death rates by age to the life
expectancy it implies. Write `a(x, i)` for the time average of `log m(x, t, i)` and `a_G(x)` for
that of `log m_G(x, t)`. For an age–year matrix `M`, call `(b, k)` a first singular component of
`M` when `b(x) k(t) = σ₁ u₁(x) v₁(t)` for a singular value decomposition `M = U Σ Vᵀ` with
orthogonal `U`, `V` and nonnegative, nonincreasing singular values `σ₁ ≥ σ₂ ≥ ⋯`.

The model `log m(x, t, i) = a(x, i) + B(x) K(t) + b(x, i) k(t, i) + ε(x, t, i)` holds, with the
error `ε` the remainder, when

* the common factor: `B` and an initial index `K₀` are a first singular component of the
  group's centred log death rates `log m_G(x, t) - a_G(x)`, and the adjusted index `K` fits the
  group's average life expectancy, `e₀(x ↦ exp(a_G(x) + B(x) K(t))) = e_G(t)` for every year;
* the specific factor: for each population `i`, `b(·, i)` and `k(·, i)` are a first singular
  component of the residual matrix `log m(x, t, i) - a(x, i) - B(x) K(t)`, and `k(·, i)` is not
  adjusted;

and, on a probability space, the forecast indices `K'(t)` and `k'(t, i)` start at `K(T)` and
`k(T, i)` in year `T` and, for `t > T`,

* `K'` satisfies the walk recursion with drift: `K'(t) = K'(t - 1) + d + σ e(t)` with `σ ≥ 0` and
  `e(t) ~ N(0, 1)`, `E[e(s) e(t)] = 0` for `s ≠ t`;
* each `k'(·, i)` is a first-order autoregression `k'(t, i) = c₀(i) + c₁(i) k'(t - 1, i) +
  σᵢ eᵢ(t)` with `σᵢ ≥ 0`, `eᵢ(t) ~ N(0, 1)`, `E[eᵢ(s) eᵢ(t)] = 0` for `s ≠ t`, and either
  `c₁(i) < 1` or `c₀(i) = 0` and `c₁(i) = 1`, the driftless walk recursion;

the innovations in each sequence are uncorrelated standard normals, not necessarily independent;

and the forecast log death rates are, for `t > T`,
`log m(x, T, i) + B(x) [K'(t) - K(T)] + b(x, i) [k'(t, i) - k(T, i)]`. The drift `d`, the
coefficients `c₀(i)`, `c₁(i)` and the standard deviations `σ`, `σᵢ` are any values: the source
estimates them from `K` and `k` and, in its forecast trajectories (10), also draws `d`, `c₀(i)` and
`c₁(i)` around their estimates; that estimation error is not modelled here.

The group's death rates `m_G` and the life-table map `e₀` are parameters, and any map `e₀` is
accepted: the source fits the group as a whole and mentions averaging its members' death rates
unweighted as an alternative (note i), and it does not say how life expectancy is computed from
death rates. The source fixes the split
of each singular component between its age and time vectors by a normalization that is not
imposed here: `B(x) K₀(t)` and `b(x, i) k(t, i)` are constrained to be leading terms of chosen
singular value decompositions and need not be uniquely determined.

Source: [N. Li and R. Lee, *Coherent mortality forecasts for a group of populations: an
extension of the Lee–Carter method* ((1)–(4), (6), (8) and (11))][li2005coherent], with the
second stage of the Lee–Carter method, which adjusts the time index to fit life expectancy, and
the driftless walk recursion of (8) as `c₀ = 0`, `c₁ = 1` (note v), requiring uncorrelated
standard-normal innovations rather than independence. -/
def IsAugmentedCommonFactorModel (e₀ : (Fin (w + 1) → ℝ) → ℝ)
    (m : ι → Fin (w + 1) → Fin (T + 1) → ℝ) (mG : Fin (w + 1) → Fin (T + 1) → ℝ)
    (eG : Fin (T + 1) → ℝ) (B : Fin (w + 1) → ℝ) (K : Fin (T + 1) → ℝ)
    (b : ι → Fin (w + 1) → ℝ) (k : ι → Fin (T + 1) → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K' : ℕ → Ω → ℝ) (k' : ι → ℕ → Ω → ℝ)
    (f : ι → Fin (w + 1) → ℕ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i x t, 0 < m i x t) ∧ (∀ x t, 0 < mG x t) ∧
    (∃ K₀, IsFirstSingularComponent (centredLogRates mG) B K₀) ∧
    (∀ t, e₀ (fun x => Real.exp ((𝔼 s, Real.log (mG x s)) + B x * K t)) = eG t) ∧
    (∀ i, IsFirstSingularComponent (Matrix.of fun x t =>
      Real.log (m i x t) - (𝔼 s, Real.log (m i x s)) - B x * K t)
        (b i) (k i)) ∧
    (∃ (d σ : ℝ) (e : ℕ → Ω → ℝ), 0 ≤ σ ∧ (∀ t, P.map (e t) = gaussianReal 0 1) ∧
      (∀ s t, s ≠ t → ∫ ω, e s ω * e t ω ∂P = 0) ∧ (∀ ω, K' T ω = K (Fin.last T)) ∧
      ∀ t, T < t → ∀ ω, K' t ω = K' (t - 1) ω + d + σ * e t ω) ∧
    (∀ i, ∃ (c₀ c₁ σᵢ : ℝ) (eᵢ : ℕ → Ω → ℝ), (c₁ < 1 ∨ c₀ = 0 ∧ c₁ = 1) ∧ 0 ≤ σᵢ ∧
      (∀ t, P.map (eᵢ t) = gaussianReal 0 1) ∧
      (∀ s t, s ≠ t → ∫ ω, eᵢ s ω * eᵢ t ω ∂P = 0) ∧ (∀ ω, k' i T ω = k i (Fin.last T)) ∧
      ∀ t, T < t → ∀ ω, k' i t ω = c₀ + c₁ * k' i (t - 1) ω + σᵢ * eᵢ t ω) ∧
    ∀ i x t, T < t → ∀ ω,
      f i x t ω = forecastLogRate m B K b k (fun s => K' s ω) (fun j s => k' j s ω) i x t

end Domains.Economics.Actuarial.AugmentedCommonFactor
