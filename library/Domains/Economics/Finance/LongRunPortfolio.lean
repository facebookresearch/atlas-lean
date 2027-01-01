/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.LundbergStockInvestment
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Long-run portfolio choice with power utility: the model

A market has a safe asset with `dS⁰_t / S⁰_t = r(Y_t) dt` and `n` risky assets with
`dSⁱ_t / Sⁱ_t = r(Y_t) dt + dRⁱ_t`. The cumulative excess returns `R` and `k` state variables `Y`,
with values in an open connected set `E ⊆ ℝᵏ`, follow
`dR_t = μ(Y_t) dt + σ(Y_t) dZ_t`, `dY_t = b(Y_t) dt + a(Y_t) dW_t` and
`d⟨Z, W⟩_t = ρ(Y_t) dt` for multivariate Brownian motions `Z` and `W`, with
`Σ = σ σ'`, `A = a a'` and `Υ = σ ρ a'`. The standing assumptions are the regularity and
nondegeneracy of `r, b, μ, A, Σ, Υ` and the well-posedness of the martingale problem for the
generator of `(R, Y)`. A portfolio of proportions of wealth `π` has wealth
`dX^π_t / X^π_t = r(Y_t) dt + π_t' dR_t`, `X^π_0 = 1`; preferences are `U(x) = x^p / p` with
`p < 1`, `p ≠ 0`, and `q = p / (p - 1)`. Risk premia `η` give the stochastic discount factor `M^η`,
and long-run optimality of continuous functions `(π, η)` on `E` requires that the limsup of
the scaled difference of log moments `(1/(pT)) (log E[(M^η_T)^q]^{1-p} - log E[(X^π_T)^p])`
be zero on every model solution, as specified in `IsLongRunOptimal`.

## Conventions

* Vectors in `ℝⁿ` and `ℝᵏ` are `Fin n → ℝ` and `Fin k → ℝ`, and the joint state `(R, Y)` is
  `Fin n ⊕ Fin k → ℝ`; agents' and assets' indices start at `0`.
* The model is stated on any filtered probability space carrying the Brownian motions
  (`IsModelSolution`), a weak solution of the stochastic differential equations; the source's
  canonical space is the special case of the coordinate process, and the martingale problem of
  `IsWellPosed` is stated for processes, with uniqueness in finite-dimensional law.
* Stochastic integrals against the coordinates of `Z` and `W` are the repository's local Itô
  integral `Actuarial.LundbergStockInvestment.localBrownianIntegral`, summed over coordinates.
* Wealth and the discount factor are written through the source's stochastic exponential
  `ℰ(X)_t = exp(X_t - ⟨X⟩_t / 2)`, with the quadratic variations that the covariations of `Z` and
  `W` give.
* Unscaled power moments of wealth and moments of the discount factor are lower Lebesgue
  integrals in `[0, ∞]`. Their logarithms and the long-run gap are in `EReal`, so that an
  infinite moment is not read as `0`.

## Main definitions

* `MarketCoefficients`, `excessCov`, `stateCov`, `returnStateCov`, `jointDiffusionMatrix`,
  `jointDrift`: the coefficients.
* `IsLocallyHolderContDiffOn`, `IsRegularMarket`, `statePart`, `jointGenerator`,
  `IsMartingaleProblemSolution`, `IsWellPosed`, `SatisfiesStandingAssumptions`: the standing
  assumptions.
* `IsBrownianFor`, `IsModelSolution`, `safePrice`, `riskyPrice`: the market on a filtered
  probability space.
* `IsPortfolio`, `portfolioWealth`, `IsPowerUtilityExponent`, `conjugateExponent`, `expectedPower`,
  `powerValueFunction`: portfolios, wealth and preferences.
* `riskPremiaDiscountFactor`: the stochastic discount factor of risk premia.
* `longRunGap`, `IsLongRunOptimal`: long-run optimality.

## References

* [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1, (1)–(13),
  Assumptions 1 and 2, Definitions 4 and 6, pp. 3–8)][guasoni2012portfolios]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal ENNReal

namespace Domains.Economics.Finance.LongRunPortfolio

/-- **Coefficients of the market.** For `n` risky assets and `k` state variables: the interest rate
`r`, the expected excess returns `μ`, the state drift `b`, the return volatility `σ`
(`n × n`), the state volatility `a` (`k × k`) and the correlation `ρ` (`n × k`), each a
function of the state `y ∈ ℝᵏ`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1, (1)–(5),
pp. 3–4)][guasoni2012portfolios]. -/
structure MarketCoefficients (n k : ℕ) where
  /-- The interest rate `r(y)`. -/
  r : (Fin k → ℝ) → ℝ
  /-- The expected excess returns `μ(y)`. -/
  μ : (Fin k → ℝ) → Fin n → ℝ
  /-- The drift `b(y)` of the state variables. -/
  b : (Fin k → ℝ) → Fin k → ℝ
  /-- The volatility `σ(y)` of the excess returns. -/
  σ : (Fin k → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- The volatility `a(y)` of the state variables. -/
  a : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ
  /-- The correlation `ρ(y)` of the Brownian motions driving returns and state variables. -/
  ρ : (Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ

variable {n k : ℕ}

/-- **Covariance of excess returns.** `Σ(y) = σ(y) σ(y)'`, the rate `d⟨R, R⟩_t / dt`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
p. 4)][guasoni2012portfolios]. -/
def excessCov (c : MarketCoefficients n k) (y : Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  c.σ y * (c.σ y)ᵀ

/-- **Covariance of the state variables.** `A(y) = a(y) a(y)'`, the rate `d⟨Y, Y⟩_t / dt`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
p. 4)][guasoni2012portfolios]. -/
def stateCov (c : MarketCoefficients n k) (y : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  c.a y * (c.a y)ᵀ

/-- **Covariation of returns and state variables.** `Υ(y) = σ(y) ρ(y) a(y)'`, the rate
`d⟨R, Y⟩_t / dt`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
p. 4)][guasoni2012portfolios]. -/
def returnStateCov (c : MarketCoefficients n k) (y : Fin k → ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  c.σ y * c.ρ y * (c.a y)ᵀ

/-- **Diffusion matrix of `(R, Y)`.** The block matrix `Ã(y) = [[Σ, Υ], [Υ', A]]`, indexed by
`Fin n ⊕ Fin k`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1, (6),
p. 5)][guasoni2012portfolios]. -/
def jointDiffusionMatrix (c : MarketCoefficients n k) (y : Fin k → ℝ) :
    Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (excessCov c y) (returnStateCov c y) (returnStateCov c y)ᵀ (stateCov c y)

/-- **Drift of `(R, Y)`.** The vector `b̃(y) = (μ(y), b(y))`, indexed by `Fin n ⊕ Fin k`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1, (6),
p. 5)][guasoni2012portfolios]. -/
def jointDrift (c : MarketCoefficients n k) (y : Fin k → ℝ) : Fin n ⊕ Fin k → ℝ :=
  Sum.elim (c.μ y) (c.b y)

/-- **Locally Hölder `C^{m,γ}` functions on an open set.** A function `f` on an open set `E` is of
class `C^{m,γ}(E)` if it is `m` times continuously differentiable on `E` and its `m`-th derivative
is `γ`-Hölder continuous on every compact subset of `E` (locally `γ`-Hölder continuous). The `m`-th
Fréchet derivative collects the partial derivatives of order `m`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
p. 4)][guasoni2012portfolios], the classes `C^m(E, ℝ^d)` and `C^{m,γ}(E, ℝ^d)`. Local Hölder
continuity is read here as Hölder continuity on compact subsets of `E`. -/
def IsLocallyHolderContDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ)
    (γ : ℝ≥0) (f : (Fin k → ℝ) → F) (E : Set (Fin k → ℝ)) : Prop :=
  ContDiffOn ℝ m f E ∧
    ∀ K ⊆ E, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C γ (iteratedFDeriv ℝ m f) K

/-- **Assumption 1: regular and nondegenerate coefficients.** For a Hölder exponent `γ`:
`r ∈ C^γ(E)`, `b ∈ C^{1,γ}(E, ℝᵏ)`, `μ ∈ C^{1,γ}(E, ℝⁿ)`, `A ∈ C^{2,γ}(E, ℝ^{k×k})`,
`Σ ∈ C^{2,γ}(E, ℝ^{n×n})` and `Υ ∈ C^{2,γ}(E, ℝ^{n×k})`, and the symmetric matrices `A(y)` and
`Σ(y)` are positive definite for every `y ∈ E`. Matrices are differentiated entrywise, as
functions with values in `Fin _ → Fin _ → ℝ`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
Assumption 1, p. 4)][guasoni2012portfolios]. -/
def IsRegularMarket (c : MarketCoefficients n k) (E : Set (Fin k → ℝ)) (γ : ℝ≥0) : Prop :=
  IsLocallyHolderContDiffOn 0 γ c.r E ∧ IsLocallyHolderContDiffOn 1 γ c.b E ∧
    IsLocallyHolderContDiffOn 1 γ c.μ E ∧
    IsLocallyHolderContDiffOn 2 γ (fun y (i j : Fin k) ↦ stateCov c y i j) E ∧
    IsLocallyHolderContDiffOn 2 γ (fun y (i j : Fin n) ↦ excessCov c y i j) E ∧
    IsLocallyHolderContDiffOn 2 γ (fun y (i : Fin n) (j : Fin k) ↦ returnStateCov c y i j) E ∧
    ∀ y ∈ E, (stateCov c y).PosDef ∧ (excessCov c y).PosDef

/-- **State part of a joint state.** The state part `y` of a joint state `x = (r, y)` of
`Fin n ⊕ Fin k → ℝ`, with `r ∈ ℝⁿ` and `y ∈ ℝᵏ`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
p. 4)][guasoni2012portfolios], the notation `x = (r, y)`. -/
def statePart (x : Fin n ⊕ Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦ x (Sum.inr j)

/-- **Generator of `(R, Y)`.** For a function `f` on `ℝ^{n+k}`,
`L f(x) = (1/2) ∑_{i,j} Ã^{ij}(y) ∂²f/∂x_i∂x_j (x) + ∑_i b̃^i(y) ∂f/∂x_i (x)`, where `y` is the
state part of `x`; the partial derivatives are those of the Fréchet derivatives along the coordinate
vectors.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1, (6),
p. 5)][guasoni2012portfolios]. -/
noncomputable def jointGenerator (c : MarketCoefficients n k) (f : (Fin n ⊕ Fin k → ℝ) → ℝ)
    (x : Fin n ⊕ Fin k → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, jointDiffusionMatrix c (statePart x) i j *
      iteratedFDeriv ℝ 2 f x ![Pi.single i 1, Pi.single j 1] +
    ∑ i, jointDrift c (statePart x) i * fderiv ℝ f x (Pi.single i 1)

/-- **Solution of the martingale problem from `x`.** On a probability space `(Ω, P)`, a process `X`
with values in `ℝ^{n+k}` solves the martingale problem for the generator `L` on `ℝⁿ × E` from `x`
if its paths are continuous, `X_0 = x` almost surely, almost surely `X_t ∈ ℝⁿ × E` for all
`t ≥ 0`, and for every twice continuously differentiable `f` with compact support in `ℝⁿ × E`,
`f(X_t) - f(X_0) - ∫_0^t (L f)(X_u) du` is a `P`-martingale for the filtration generated by `X`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
p. 4)][guasoni2012portfolios], stated for a process: the source's definition is the case of the
coordinate process of `Ω = C([0, ∞), ℝ^{n+k})` under `P^x`. -/
def IsMartingaleProblemSolution (c : MarketCoefficients n k) (E : Set (Fin k → ℝ)) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n ⊕ Fin k → ℝ)
    (x : Fin n ⊕ Fin k → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧ (∀ᵐ ω ∂P, X 0 ω = x) ∧
    (∀ᵐ ω ∂P, ∀ t, statePart (X t ω) ∈ E) ∧
    ∃ hX : ∀ t, StronglyMeasurable (X t),
      ∀ f : (Fin n ⊕ Fin k → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        tsupport f ⊆ {x' | statePart x' ∈ E} →
        Martingale (fun t ω ↦ f (X t ω) - f (X 0 ω) -
            ∫ u in (0 : ℝ)..t, jointGenerator c f (X u.toNNReal ω))
          (Filtration.natural X hX) P

/-- **Assumption 2: well-posed martingale problem.** For every starting point `x ∈ ℝⁿ × E`, the
martingale problem for the generator of `(R, Y)` has a solution, and any two solutions, on any
probability spaces, have the same finite-dimensional laws.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
Assumption 2, pp. 4–5)][guasoni2012portfolios]. The source asks for a unique family
`(P^{(r,y)})` of laws on the canonical path space; for processes with continuous paths, a law on
that space is determined by the finite-dimensional laws. -/
def IsWellPosed (c : MarketCoefficients n k) (E : Set (Fin k → ℝ)) : Prop :=
  ∀ x : Fin n ⊕ Fin k → ℝ, statePart x ∈ E →
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n ⊕ Fin k → ℝ),
      IsMartingaleProblemSolution c E P X x) ∧
    ∀ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂) (P₁ : Measure Ω₁)
      (P₂ : Measure Ω₂) (X₁ : ℝ≥0 → Ω₁ → Fin n ⊕ Fin k → ℝ) (X₂ : ℝ≥0 → Ω₂ → Fin n ⊕ Fin k → ℝ),
      IsMartingaleProblemSolution c E P₁ X₁ x → IsMartingaleProblemSolution c E P₂ X₂ x →
        ∀ I : Finset ℝ≥0, P₁.map (fun ω (t : I) ↦ X₁ t ω) = P₂.map (fun ω (t : I) ↦ X₂ t ω)

/-- **Standing assumptions.** The state space `E` is open and connected, the Hölder exponent
satisfies `0 < γ ≤ 1`, and the coefficients satisfy Assumption 1 for `γ` and Assumption 2.
Local `γ`-Hölder continuity in the source presupposes `γ ∈ (0, 1]`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
Assumptions 1 and 2, pp. 4–5)][guasoni2012portfolios]. -/
def SatisfiesStandingAssumptions (c : MarketCoefficients n k) (E : Set (Fin k → ℝ)) (γ : ℝ≥0) :
    Prop :=
  IsOpen E ∧ IsConnected E ∧ 0 < γ ∧ γ ≤ 1 ∧ IsRegularMarket c E γ ∧ IsWellPosed c E

/-- **Brownian coordinate for a filtration.** A real process `B` is a Brownian motion under `P`,
adapted to `F`, jointly measurable, and its increments `B_t - B_s` are independent of `F_s`, the
hypotheses under which the repository integrates against Brownian motion.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1,
p. 3)][guasoni2012portfolios], a coordinate of the Brownian motions `Z` and `W`. -/
def IsBrownianFor {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianReal B P ∧ Adapted F B ∧ (Measurable fun p : ℝ≥0 × Ω ↦ B p.1 p.2) ∧
    ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P

/-- **Weak solution of the market model from state `y`.** For the covariation interpretation
assume a regular market, with `ρ(Y)` almost surely locally integrable. On a probability space
`(Ω, P)` with filtration `F`, `Z` (`n` coordinates) and `W` (`k` coordinates) are Brownian for `F`
with `d⟨Zⁱ, Z^{i'}⟩ = δ_{ii'} dt`, `d⟨Wʲ, W^{j'}⟩ = δ_{jj'} dt` and `d⟨Zⁱ, Wʲ⟩_t = ρ_{ij}(Y_t) dt`,
stated as the martingale property of `Zⁱ Z^{i'}` and `Wʲ W^{j'}` for distinct coordinates and of
`Zⁱ Wʲ - ∫_0^· ρ_{ij}(Y_u) du`; the processes `R` and `Y` are `F`-adapted with continuous paths,
`R_0 = 0` and `Y_0 = y` almost surely, almost surely `Y_t ∈ E` for all `t`, the coefficients
`σ`, `a`, `ρ`, `μ` and `b` along `Y` are `F`-progressive with, almost surely on every `[0, t]`,
integrable drifts and square-integrable volatilities, and for every `t`, almost surely,
`Rⁱ_t = ∫_0^t μ_i(Y_u) du + ∑_j ∫_0^t σ_{ij}(Y_u) dZʲ_u` and
`Yⁱ_t = yⁱ + ∫_0^t b_i(Y_u) du + ∑_j ∫_0^t a_{ij}(Y_u) dWʲ_u`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1, (3)–(5),
pp. 3–4)][guasoni2012portfolios], with `R_0 = 0` as in all of the source's models (p. 5). The
source constructs `(R, Y)` on the canonical path space under `P^y`; here the equations are
solved on a filtered probability space carrying `Z` and `W` (a weak solution, with the usual
measurability and integrability of its coefficients along `Y`), and the stochastic integrals are
the repository's local Itô integral. -/
def IsModelSolution (c : MarketCoefficients n k) (E : Set (Fin k → ℝ)) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (Z : Fin n → ℝ≥0 → Ω → ℝ)
    (W : Fin k → ℝ≥0 → Ω → ℝ) (R : ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin k → ℝ)
    (y : Fin k → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, IsBrownianFor P F (Z i)) ∧ (∀ j, IsBrownianFor P F (W j)) ∧
    (∀ i i', i ≠ i' → Martingale (fun t ω ↦ Z i t ω * Z i' t ω) F P) ∧
    (∀ j j', j ≠ j' → Martingale (fun t ω ↦ W j t ω * W j' t ω) F P) ∧
    (∀ i j, Martingale (fun t ω ↦ Z i t ω * W j t ω -
      ∫ u in (0 : ℝ)..t, c.ρ (Y u.toNNReal ω) i j) F P) ∧
    Adapted F R ∧ Adapted F Y ∧
    (∀ i j, IsProgressive F fun u ω ↦ c.σ (Y u ω) i j) ∧
    (∀ i j, IsProgressive F fun u ω ↦ c.a (Y u ω) i j) ∧
    (∀ i j, IsProgressive F fun u ω ↦ c.ρ (Y u ω) i j) ∧
    (∀ i, IsProgressive F fun u ω ↦ c.μ (Y u ω) i) ∧
    (∀ i, IsProgressive F fun u ω ↦ c.b (Y u ω) i) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∀ i, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖c.μ (Y u.toNNReal ω) i‖ₑ) < ∞) ∧
      (∀ i, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖c.b (Y u.toNNReal ω) i‖ₑ) < ∞) ∧
      (∀ i j, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖c.σ (Y u.toNNReal ω) i j‖ₑ ^ 2) < ∞) ∧
      ∀ i j, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖c.a (Y u.toNNReal ω) i j‖ₑ ^ 2) < ∞) ∧
    (∀ ω, Continuous fun t ↦ R t ω) ∧
    (∀ ω, Continuous fun t ↦ Y t ω) ∧ (∀ᵐ ω ∂P, R 0 ω = 0) ∧ (∀ᵐ ω ∂P, Y 0 ω = y) ∧
    (∀ᵐ ω ∂P, ∀ t, Y t ω ∈ E) ∧
    (∀ t, ∀ᵐ ω ∂P, ∀ i, R t ω i = (∫ u in (0 : ℝ)..t, c.μ (Y u.toNNReal ω) i) +
      ∑ j, Actuarial.LundbergStockInvestment.localBrownianIntegral P F (Z j)
        (fun u ω' ↦ c.σ (Y u ω') i j) t ω) ∧
    ∀ t, ∀ᵐ ω ∂P, ∀ i, Y t ω i = y i + (∫ u in (0 : ℝ)..t, c.b (Y u.toNNReal ω) i) +
      ∑ j, Actuarial.LundbergStockInvestment.localBrownianIntegral P F (W j)
        (fun u ω' ↦ c.a (Y u ω') i j) t ω

/-- **Price of the safe asset.** `S⁰_t = S⁰_0 exp(∫_0^t r(Y_u) du)`. On a regular model solution
with `r(Y)` almost surely locally integrable and `S⁰_0 > 0`, this is almost surely the solution of
`dS⁰_t / S⁰_t = r(Y_t) dt`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1, (1),
p. 3)][guasoni2012portfolios]; the closed form is derived here. -/
noncomputable def safePrice {Ω : Type*} (c : MarketCoefficients n k) (Y : ℝ≥0 → Ω → Fin k → ℝ)
    (s₀ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  s₀ * Real.exp (∫ u in (0 : ℝ)..t, c.r (Y u.toNNReal ω))

/-- **Price of a risky asset.**
`Sⁱ_t = Sⁱ_0 exp(∫_0^t r(Y_u) du + Rⁱ_t - (1/2) ∫_0^t Σ_{ii}(Y_u) du)`. On a regular model
solution (`IsModelSolution`, with its Brownian covariations), with `r(Y)` almost surely locally
integrable and `Sⁱ_0 > 0`, this is almost surely the stochastic exponential solving
`dSⁱ_t / Sⁱ_t = r(Y_t) dt + dRⁱ_t`, since `d⟨Rⁱ⟩_t = Σ_{ii}(Y_t) dt`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.1, (2),
p. 3)][guasoni2012portfolios]; the closed form is derived here from the source's stochastic
exponential `ℰ(X) = exp(X - ⟨X⟩/2)` (§1.3, p. 6). -/
noncomputable def riskyPrice {Ω : Type*} (c : MarketCoefficients n k) (R : ℝ≥0 → Ω → Fin n → ℝ)
    (Y : ℝ≥0 → Ω → Fin k → ℝ) (i : Fin n) (s₀ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  s₀ * Real.exp ((∫ u in (0 : ℝ)..t, c.r (Y u.toNNReal ω)) + R t ω i -
    (1 / 2) * ∫ u in (0 : ℝ)..t, excessCov c (Y u.toNNReal ω) i i)

/-- **Portfolio.** A process `π` of proportions of wealth in the risky assets is a portfolio if
each `π_t` is measurable for the σ-algebra generated by `(R_s, Y_s)`, `s ≤ t`, it is
progressively measurable for `F`, and it is `R`-integrable: almost surely, for every `t`,
`∫_0^t |π_u' μ(Y_u)| du < ∞` and `∫_0^t |π_u' σ(Y_u)|² du < ∞`. On a regular model solution
(`IsModelSolution`, with its Brownian covariations), `∫ π' μ du` and `∫ π' σ dZ` are then defined
almost surely.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.2, p. 5 and
its footnote)][guasoni2012portfolios]. Progressive measurability for `F` is required here for the
stochastic integral; the source states adaptedness to the filtration of `(R, Y)`. -/
def IsPortfolio (c : MarketCoefficients n k) {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (R : ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin k → ℝ)
    (π : ℝ≥0 → Ω → Fin n → ℝ) : Prop :=
  (∀ t, Measurable[⨆ s ≤ t, MeasurableSpace.comap (fun ω ↦ (R s ω, Y s ω)) inferInstance]
    (π t)) ∧ IsProgressive F π ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖π u.toNNReal ω ⬝ᵥ c.μ (Y u.toNNReal ω)‖ₑ) < ∞ ∧
      (∫⁻ u in Set.Ioc (0 : ℝ) t,
        ∑ j, ‖vecMul (π u.toNNReal ω) (c.σ (Y u.toNNReal ω)) j‖ₑ ^ 2) < ∞

/-- **Wealth of a portfolio.**
`X^π_t = exp(∫_0^t (r(Y_u) + π_u' μ(Y_u) - (1/2) π_u' Σ(Y_u) π_u) du + ∫_0^t π_u' σ(Y_u) dZ_u)`.
On a regular model solution (`IsModelSolution`, with its Brownian covariations), with `r(Y)` almost
surely locally integrable and a portfolio `π` in the sense of `IsPortfolio`, this is almost surely
the solution of `dX^π_t / X^π_t = r(Y_t) dt + π_t' dR_t` with `X^π_0 = 1`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.2, (8),
p. 5)][guasoni2012portfolios], with unit initial wealth as in §1.3 (p. 6). The closed form is
derived here from the source's stochastic exponential `ℰ(X) = exp(X - ⟨X⟩/2)` (§1.3, p. 6), with
`d⟨∫ π' dR⟩ = π' Σ π dt`. -/
noncomputable def portfolioWealth (c : MarketCoefficients n k) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (Z : Fin n → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → Fin k → ℝ)
    (π : ℝ≥0 → Ω → Fin n → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp ((∫ u in (0 : ℝ)..t, (c.r (Y u.toNNReal ω) +
      π u.toNNReal ω ⬝ᵥ c.μ (Y u.toNNReal ω) -
      (1 / 2) * (π u.toNNReal ω ⬝ᵥ (excessCov c (Y u.toNNReal ω) *ᵥ π u.toNNReal ω)))) +
    ∑ j, Actuarial.LundbergStockInvestment.localBrownianIntegral P F (Z j)
      (fun u ω' ↦ vecMul (π u ω') (c.σ (Y u ω')) j) t ω)

/-- **Power utility exponent.** The exponent `p` of the power utility `U(x) = x^p / p` satisfies
`p < 1` and `p ≠ 0`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.3, (9),
p. 6)][guasoni2012portfolios]. -/
def IsPowerUtilityExponent (p : ℝ) : Prop :=
  p < 1 ∧ p ≠ 0

/-- **Conjugate exponent.** `q = p / (p - 1)`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.3, (11),
p. 6)][guasoni2012portfolios]. -/
noncomputable abbrev conjugateExponent := Real.conjExponent

/-- **Moment of a positive random variable.** `E[X^s] ∈ [0, ∞]` for a positive random variable
`X` and a real exponent `s`, as a lower Lebesgue integral, so that an infinite moment is `∞`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.3, (10),
p. 6)][guasoni2012portfolios], the expectations `E^y_P[(X^π_T)^p]` and `E^y_P[(M^η_T)^q]`. -/
noncomputable def expectedPower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (X ω ^ s) ∂P

/-- **Value function at horizon `T`.** `u_T = sup_π (1/p) E[(X^π_T)^p]` over portfolios, in
`EReal`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.3, (10)
and (16), pp. 6–7)][guasoni2012portfolios]. The source writes `u_T(y)` for the value under
`P^y`; here it is taken on a solution of the model from `y`. -/
noncomputable def powerValueFunction (c : MarketCoefficients n k) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (Z : Fin n → ℝ≥0 → Ω → ℝ)
    (R : ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin k → ℝ) (p : ℝ) (T : ℝ≥0) : EReal :=
  ⨆ (π : ℝ≥0 → Ω → Fin n → ℝ) (_ : IsPortfolio c P F R Y π),
    ((1 / p : ℝ) : EReal) * (expectedPower P (portfolioWealth c P F Z Y π T) p : EReal)

/-- **Stochastic discount factor of risk premia.** On a regular model solution
(`IsModelSolution`, with its Brownian covariations), with `r(Y)` almost surely locally integrable,
and for a progressive process `η` of risk premia whose displayed stochastic integrands are locally
square integrable, almost surely
`M^η_t = exp(-∫_0^t r(Y_u) du) ℰ(N)_t` with
`N = -∫_0^· (μ' Σ⁻¹ + η' Υ' Σ⁻¹) σ dZ + ∫_0^· η' a dW`. With `θ' = μ' Σ⁻¹ + η' Υ' Σ⁻¹`,
`u = σ' θ` and `v = a' η`, the quadratic variation is `d⟨N⟩ = (u' u + v' v - 2 u' ρ v) dt`, so
`M^η_t = exp(-∫ r du - ∫ u' dZ + ∫ v' dW - (1/2) ∫ (u' u + v' v - 2 u' ρ v) du)`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.3,
(12)–(13), pp. 6–7)][guasoni2012portfolios]. The closed form of `ℰ(N)` is derived here from the
covariations of `Z` and `W`. -/
noncomputable def riskPremiaDiscountFactor (c : MarketCoefficients n k) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (Z : Fin n → ℝ≥0 → Ω → ℝ)
    (W : Fin k → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → Fin k → ℝ) (η : ℝ≥0 → Ω → Fin k → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  let θ : ℝ≥0 → Ω → Fin n → ℝ := fun u ω' ↦
    vecMul (c.μ (Y u ω') + returnStateCov c (Y u ω') *ᵥ η u ω') (excessCov c (Y u ω'))⁻¹
  let uZ : ℝ≥0 → Ω → Fin n → ℝ := fun u ω' ↦ vecMul (θ u ω') (c.σ (Y u ω'))
  let vW : ℝ≥0 → Ω → Fin k → ℝ := fun u ω' ↦ vecMul (η u ω') (c.a (Y u ω'))
  Real.exp (-(∫ u in (0 : ℝ)..t, c.r (Y u.toNNReal ω)) -
    ∑ j, Actuarial.LundbergStockInvestment.localBrownianIntegral P F (Z j)
      (fun u ω' ↦ uZ u ω' j) t ω +
    ∑ j, Actuarial.LundbergStockInvestment.localBrownianIntegral P F (W j)
      (fun u ω' ↦ vW u ω' j) t ω -
    (1 / 2) * ∫ u in (0 : ℝ)..t, (uZ u.toNNReal ω ⬝ᵥ uZ u.toNNReal ω +
      vW u.toNNReal ω ⬝ᵥ vW u.toNNReal ω -
      2 * (uZ u.toNNReal ω ⬝ᵥ (c.ρ (Y u.toNNReal ω) *ᵥ vW u.toNNReal ω))))

/-- **Long-run gap at horizon `T`.** For functions `π` and `η` on the state space, used as the
portfolio `π(Y_t)` and the risk premia `η(Y_t)`,
`(1/p) ((1/T) log E[(M^η_T)^q]^{1-p} - (1/T) log E[(X^π_T)^p])`, in `EReal`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.4,
(19)–(20) and Definition 6, p. 8)][guasoni2012portfolios], the bound on the certainty equivalent
loss. For `0 < p < 1` and `T > 0`, at a horizon where both moments are infinite the source's
expression is undefined, and here the gap is `⊤ - ⊤ = ⊥` in `EReal`. -/
noncomputable def longRunGap (c : MarketCoefficients n k) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (Z : Fin n → ℝ≥0 → Ω → ℝ)
    (W : Fin k → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → Fin k → ℝ) (p : ℝ)
    (π : (Fin k → ℝ) → Fin n → ℝ) (η : (Fin k → ℝ) → Fin k → ℝ) (T : ℝ) : EReal :=
  ((1 / p : ℝ) : EReal) *
    (((1 / T : ℝ) : EReal) * ENNReal.log
        (expectedPower P (riskPremiaDiscountFactor c P F Z W Y (fun u ω ↦ η (Y u ω)) T.toNNReal)
          (conjugateExponent p) ^ (1 - p)) -
      ((1 / T : ℝ) : EReal) * ENNReal.log
        (expectedPower P (portfolioWealth c P F Z Y (fun u ω ↦ π (Y u ω)) T.toNNReal) p))

/-- **Long-run optimality.** For a power utility exponent `p` (`p < 1`, `p ≠ 0`), a pair `(π, η)`
of Borel functions on `ℝᵏ`, continuous on `E`, with values in `ℝⁿ` and `ℝᵏ`, is long-run optimal
if for every `y ∈ E` the model has a solution from `y`, and on every solution of the model from
`y` `limsup_{T → ∞} (1/p) ((1/T) log E[(M^η_T)^q]^{1-p} - (1/T) log E[(X^π_T)^p]) = 0`.

Source: [P. Guasoni and S. Robertson, *Portfolios and risk premia for the long run* (§1.4,
Definition 6, p. 8)][guasoni2012portfolios]. The source states the condition under `P^y`, which
Assumption 2 provides; here the existence of a solution from each `y` is part of the definition,
and the condition is required on every solution, solutions on the source's canonical space
included. Solutions on probability spaces in the lowest universe are considered. The source's
pairs are continuous functions on `E`; here they are also Borel on `ℝᵏ`, so that `π(Y_t)` and
`η(Y_t)` are measurable even on the null set of paths that leave `E`. Every function continuous on
the open set `E` has a Borel extension (for example by `0` off `E`), and the condition does not
depend on the extension. The limit superior disregards horizons where the gap is `⊥` (both moments
infinite, for `p > 0`) unless they persist. For `E = ∅` every Borel pair is long-run optimal for
every power utility exponent; the standing assumptions rule this out, since a connected set is
nonempty. -/
def IsLongRunOptimal (c : MarketCoefficients n k) (E : Set (Fin k → ℝ)) (p : ℝ)
    (π : (Fin k → ℝ) → Fin n → ℝ) (η : (Fin k → ℝ) → Fin k → ℝ) : Prop :=
  IsPowerUtilityExponent p ∧ Measurable π ∧ Measurable η ∧ ContinuousOn π E ∧ ContinuousOn η E ∧
    ∀ y ∈ E,
      (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (Z : Fin n → ℝ≥0 → Ω → ℝ) (W : Fin k → ℝ≥0 → Ω → ℝ) (R : ℝ≥0 → Ω → Fin n → ℝ)
          (Y : ℝ≥0 → Ω → Fin k → ℝ), IsModelSolution c E P F Z W R Y y) ∧
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
        (Z : Fin n → ℝ≥0 → Ω → ℝ) (W : Fin k → ℝ≥0 → Ω → ℝ) (R : ℝ≥0 → Ω → Fin n → ℝ)
        (Y : ℝ≥0 → Ω → Fin k → ℝ), IsModelSolution c E P F Z W R Y y →
          limsup (longRunGap c P F Z W Y p π η) atTop = 0

end Domains.Economics.Finance.LongRunPortfolio
