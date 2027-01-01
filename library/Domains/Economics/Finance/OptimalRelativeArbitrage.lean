/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.GeneralizedLotkaVolterra
public import Domains.Economics.Actuarial.LundbergStockInvestment
public import MathlibExt.Analysis.Calculus.HigherPartials
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Instances.Matrix

/-!
# A Markovian equity market and optimal arbitrage relative to the market

Fernholz and Karatzas consider `n` stocks whose capitalizations `X(t) ∈ (0, ∞)ⁿ` follow
`dX_i = X_i (b_i(X) dt + ∑_k s_ik(X) dW_k)` with continuous coefficients and an `n`-dimensional
Brownian motion `W`, a money market with zero interest, investment strategies and their wealth,
the market portfolio, arbitrage relative to a strategy, and, under standing assumptions on the
coefficients and a function `H`, the functions `g`, `k`, `G`, the deflator `Z`, the relative
arbitrage function `U` and the operator `L̂`.

This file defines these objects. Stochastic integrals against the components `W_k` are main's
`Actuarial.LundbergStockInvestment.localBrownianIntegral`, the continuous local Itô integral
built from `ProbabilityTheory.itoIntegral`. Values that could silently be junk are avoided:
integrability is required as a `Prop`, expectations of nonnegative quantities are lower Lebesgue
integrals in `ℝ≥0∞`, and the infimum of admissible initial capitals is taken in `ℝ≥0∞`. The laws
`P_x` of weak solutions are read through all solutions on probability spaces in `Type`: a
statement about `E_{P_x}` is a statement about every solution started at `x`.

## References

[D. Fernholz and I. Karatzas, *On optimal arbitrage* (Sections 2–6, 8 and 9, pp. 2–14 of the
arXiv reprint; (1.2), (2.1), (3.1), (3.2), (4.1), (5.1), (5.2), (6.1), (6.2), (8.1)–(8.5), (8.9),
(9.1)–(9.8) and Assumptions C, D and E)][fernholz2010optimal]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Actuarial.LundbergStockInvestment
open scoped NNReal ENNReal

namespace Domains.Economics.Finance.OptimalRelativeArbitrage

variable {n : ℕ}

/-! ### The deterministic objects -/

/-- **The open orthant.** The state space `(0, ∞)ⁿ` of the capitalizations.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 8, the state space
(0, ∞)ⁿ of (8.2))][fernholz2010optimal]. -/
abbrev orthant (n : ℕ) : Set (Fin n → ℝ) :=
  Domains.Biology.Dynamics.GeneralizedLotkaVolterra.positiveOrthant (ι := Fin n)

/-- **Covariance matrix.** For a volatility matrix function `s`, `a(x) = s(x) s(x)ᵀ`.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 8, the matrix a(x) after
(8.2))][fernholz2010optimal]. -/
def covariance (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  s x * (s x)ᵀ

/-- **Market weights.** For capitalizations `x`, the market portfolio holds the weights
`μ_i = x_i / (x_1 + ⋯ + x_n)`.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 3.1, equation
(3.2))][fernholz2010optimal]. -/
noncomputable def marketWeight (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i / ∑ j, x j

/-- **Market price of risk.** `Θ(x) = s(x)⁻¹ b(x)`, with Mathlib's matrix inverse, which is the true
inverse where `s(x)` is invertible.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 8, Assumption C, the
function Θ)][fernholz2010optimal]. -/
noncomputable def marketPriceOfRisk (b : (Fin n → ℝ) → Fin n → ℝ)
    (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (s x)⁻¹ *ᵥ b x

/-- **Generator of the capitalization diffusion.** For `f` of class `C²` on the orthant,
`Lf(x) = ½ ∑_{i,j} x_i x_j a_ij(x) D²_ij f(x) + ∑_i x_i b_i(x) D_i f(x)`. Here `D_i` is
MathlibExt's coordinate-slice partial derivative `MetaMathlibExt.partialDeriv` and
`D²_ij f = D_i (D_j f)`; they are the true partial derivatives at points of the open orthant for
functions of class `C²` there.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 8, equations (8.3) and
(8.4))][fernholz2010optimal]. -/
noncomputable def generator (b : (Fin n → ℝ) → Fin n → ℝ)
    (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, x i * x j * covariance s x i j *
      MetaMathlibExt.partialDeriv (MetaMathlibExt.partialDeriv f j) i x) / 2 +
    ∑ i, x i * b x i * MetaMathlibExt.partialDeriv f i x

/-- **The function `k`.** For `H`,
`k(x) = -∑_{i,j} (x_i x_j a_ij(x) / 2) (D²_ij H(x) + D_i H(x) D_j H(x))`, with MathlibExt's
coordinate-slice partial derivatives, the true partial derivatives at points of the open orthant
for `H` of class `C²` there.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 9, equation
(9.3))][fernholz2010optimal]. -/
noncomputable def killingRate (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -∑ i, ∑ j, x i * x j * covariance s x i j / 2 *
    (MetaMathlibExt.partialDeriv (MetaMathlibExt.partialDeriv H j) i x +
      MetaMathlibExt.partialDeriv H i x * MetaMathlibExt.partialDeriv H j x)

/-- **The function `g`.** For `H`, `g(x) = e^{-H(x)} (x_1 + ⋯ + x_n)`.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 9, equation
(9.4))][fernholz2010optimal]. -/
noncomputable def terminalPayoff (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-H x) * ∑ i, x i

/-- **The operator `L̂`.** For `f` of class `C²` on the orthant,
`L̂f(x) = ½ ∑_{i,j} x_i x_j a_ij(x) D²_ij f(x) + ∑_i x_i c_i(x) D_i f(x)` with
`c_i(x) = ∑_j x_j a_ij(x) / (x_1 + ⋯ + x_n)`, with MathlibExt's coordinate-slice partial
derivatives, the true partial derivatives at points of the open orthant for `f` of class `C²`
there.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 1, equation (1.2), and
Section 9, equation (9.8))][fernholz2010optimal]. -/
noncomputable def operatorHat (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, x i * x j * covariance s x i j *
      MetaMathlibExt.partialDeriv (MetaMathlibExt.partialDeriv f j) i x) / 2 +
    ∑ i, x i * (∑ j, x j * covariance s x i j / ∑ l, x l) * MetaMathlibExt.partialDeriv f i x

/-- **Gradient condition on the drift.** `H` is of class `C²` on the orthant and
`x_i b_i(x) = ∑_j x_i x_j a_ij(x) D_j H(x)` for every `x` in the orthant and every `i`, with
MathlibExt's coordinate-slice partial derivative, the true partial derivative there.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 8, Assumption D, equation
(8.9) with the notation (8.3))][fernholz2010optimal]. -/
def IsGradientDrift (b : (Fin n → ℝ) → Fin n → ℝ) (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 2 H (orthant n) ∧ ∀ x ∈ orthant n, ∀ i,
    x i * b x i = ∑ j, x i * x j * covariance s x i j * MetaMathlibExt.partialDeriv H j x

/-! ### The market -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Capitalization process.** On a filtered probability space with real processes `W_1, …, W_n`,
`X` is a capitalization process started at `x` if: the `W_k` are independent real Brownian motions,
adapted to `F`, whose vector of increments `W(t) - W(s)`, `s ≤ t`, is independent of `F s` (the
Brownian hypotheses of `ProbabilityTheory.itoIntegral`, componentwise); `X` is progressively
measurable with continuous paths in the open orthant, `X_0 = x`; and almost surely, for all `t`
and `i`,
`X_i(t) = x_i + ∫_0^t X_i b_i(X) du + ∑_k ∫_0^t X_i s_ik(X) dW_k`,
the stochastic integrals being main's `localBrownianIntegral` and the drift being integrable on
every `[0, t]` along every path (required as a `Prop`).

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 2, the setting of (2.1),
and Section 8, (8.1) and (8.2))][fernholz2010optimal]. -/
structure IsCapitalizationProcess (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (W : Fin n → ℝ≥0 → Ω → ℝ) (b : (Fin n → ℝ) → Fin n → ℝ)
    (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (X : ℝ≥0 → Ω → Fin n → ℝ) :
    Prop where
  brownian : ∀ k, IsBrownianReal (W k) P
  brownian_adapted : ∀ k, Adapted F (W k)
  brownian_indep_components : iIndepFun (fun k (ω : Ω) (t : ℝ≥0) => W k t ω) P
  brownian_indep_increments : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω k => W k t ω - W k s ω) inferInstance) (F s) P
  progressive : IsProgressive F X
  continuous : ∀ ω, Continuous fun t => X t ω
  mem_orthant : ∀ t ω, X t ω ∈ orthant n
  start : ∀ ω, X 0 ω = x
  drift_integrable : ∀ ω (t : ℝ≥0) i,
    IntervalIntegrable (fun u : ℝ => X u.toNNReal ω i * b (X u.toNNReal ω) i) volume 0 t
  equation : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) i, X t ω i =
    x i + (∫ u in (0 : ℝ)..t, X u.toNNReal ω i * b (X u.toNNReal ω) i) +
      ∑ k, localBrownianIntegral P F (W k) (fun u ω' => X u ω' i * s (X u ω') i k) t ω

/-- **Investment strategy.** A progressively measurable `ℝⁿ`-valued process `π` with
`∫_0^T (|π' b(X)| + π' a(X) π) dt < ∞` almost surely for every `T`, the integral of the nonnegative
integrand being taken in `[0, ∞]`.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 3, the definition of an
investment strategy after (3.1), with β = b(X) and α = a(X) from (8.1))][fernholz2010optimal]. -/
def IsInvestmentStrategy (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (b : (Fin n → ℝ) → Fin n → ℝ)
    (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (π : ℝ≥0 → Ω → Fin n → ℝ) : Prop :=
  IsProgressive F π ∧ ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    (∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (|π u.toNNReal ω ⬝ᵥ b (X u.toNNReal ω)| +
      π u.toNNReal ω ⬝ᵥ (covariance s (X u.toNNReal ω) *ᵥ π u.toNNReal ω))) < ⊤

/-- **Wealth process.** For a strategy `π` and initial capital `v`, `V` is a wealth process if it is
progressively measurable with continuous paths, `V_0 = v`, and almost surely, for all `t`,
`V(t) = v + ∫_0^t V π' b(X) du + ∑_k ∫_0^t V (π' s(X))_k dW_k`,
the solution of `dV = V ∑_i π_i dX_i / X_i = V π'(b(X) dt + s(X) dW)` (the money market pays no
interest), with the drift integrable on every `[0, t]` along every path and the stochastic
integrals main's `localBrownianIntegral`. Strategies and wealth are progressive for the filtration
`F` of the given solution, not for the augmented filtration generated by `X` that the source fixes
from Section 8 on.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 3, equation
(3.1))][fernholz2010optimal]. -/
structure IsWealthProcess (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (b : (Fin n → ℝ) → Fin n → ℝ) (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (π : ℝ≥0 → Ω → Fin n → ℝ) (v : ℝ) (V : ℝ≥0 → Ω → ℝ) :
    Prop where
  progressive : IsProgressive F V
  continuous : ∀ ω, Continuous fun t => V t ω
  start : ∀ ω, V 0 ω = v
  drift_integrable : ∀ ω (t : ℝ≥0), IntervalIntegrable
    (fun u : ℝ => V u.toNNReal ω * (π u.toNNReal ω ⬝ᵥ b (X u.toNNReal ω))) volume 0 t
  equation : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, V t ω =
    v + (∫ u in (0 : ℝ)..t, V u.toNNReal ω * (π u.toNNReal ω ⬝ᵥ b (X u.toNNReal ω))) +
      ∑ k, localBrownianIntegral P F (W k)
        (fun u ω' => V u ω' * ∑ i, π u ω' i * s (X u ω') i k) t ω

/-- **The market portfolio.** The strategy holding the market weights `μ_i(X(t))`.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 3.1, equation
(3.2))][fernholz2010optimal]. -/
noncomputable def marketPortfolio (X : ℝ≥0 → Ω → Fin n → ℝ) : ℝ≥0 → Ω → Fin n → ℝ :=
  fun t ω i => marketWeight (X t ω) i

/-- **Arbitrage relative to a strategy.** For wealth processes `V^{1,π}` and `V^{1,ρ}` from initial
capital `1`, `π` is an arbitrage relative to `ρ` over `[0, T]` if `V^{1,π}(T) ≥ V^{1,ρ}(T)` almost
surely and `V^{1,π}(T) > V^{1,ρ}(T)` with positive probability.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 4, equation
(4.1))][fernholz2010optimal]. -/
def IsRelativeArbitrage (P : Measure Ω) (T : ℝ≥0) (Vπ Vρ : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, Vρ T ω ≤ Vπ T ω) ∧ 0 < P {ω | Vρ T ω < Vπ T ω}

/-- **Deflator.** `Z(t) = exp (-∫_0^t Θ(X)' dW - ½ ∫_0^t ‖Θ(X)‖² ds)`, with
`∫_0^t Θ(X)' dW = ∑_k ∫_0^t Θ_k(X) dW_k` through main's `localBrownianIntegral`, and
`∫_0^t ‖Θ(X)‖² ds` computed in `[0, ∞]` and converted to a real number; it is finite almost surely
under the standing assumptions. Where it is infinite the value is not `Z(t)`; under the standing
assumptions this happens only on a null set.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 5, equation (5.2), with the
market price of risk Θ(X) of Section 8)][fernholz2010optimal]. -/
noncomputable def deflator (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (b : (Fin n → ℝ) → Fin n → ℝ) (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(∑ k, localBrownianIntegral P F (W k)
      (fun u ω' => marketPriceOfRisk b s (X u ω') k) t ω) -
    (∫⁻ u in Set.Ioc (0 : ℝ) t,
      ENNReal.ofReal (∑ k, marketPriceOfRisk b s (X u.toNNReal ω) k ^ 2)).toReal / 2)

/-- **Smallest proportion of the initial capitalization that matches the market.** For a
capitalization process `X` started at `x` and a horizon `T`, the infimum, in `[0, ∞]`, of the
proportions `w > 0` for which some investment strategy `π` has a wealth process `V^{w X(0), π}` from
the initial capital `w (x_1 + ⋯ + x_n)` with `V(T) ≥ X_1(T) + ⋯ + X_n(T)` almost surely; it is `∞`
when there is no such `w`. The strategies range over those whose wealth drift is integrable along
every path, as `IsWealthProcess` requires, and are progressive for the filtration `F` of the given
solution.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 6, equation
(6.1))][fernholz2010optimal]. -/
noncomputable def matchingProportion (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (W : Fin n → ℝ≥0 → Ω → ℝ) (b : (Fin n → ℝ) → Fin n → ℝ)
    (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (T : ℝ≥0) : ℝ≥0∞ :=
  ⨅ (w : ℝ) (_ : 0 < w ∧ ∃ π V, IsInvestmentStrategy P F b s X π ∧
      IsWealthProcess P F W b s X π (w * ∑ i, x i) V ∧ ∀ᵐ ω ∂P, ∑ i, X T ω i ≤ V T ω),
    ENNReal.ofReal w

/-! ### The standing assumptions and the relative arbitrage function -/

/-- The image of `P` under the path map `ω ↦ (t ↦ X t ω)` into the path space `ℝ≥0 → ℝⁿ` with the
product σ-algebra. When the path map is almost everywhere measurable, this is the law of the path.
Otherwise it is the default value of `Measure.map`: a Dirac mass for `P ≠ 0`, and zero for
`P = 0`. -/
noncomputable def pathLaw (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ) :
    Measure (ℝ≥0 → Fin n → ℝ) :=
  P.map fun ω t => X t ω

/-- **The function `G` of class `C^{1,2}`.** `G : ℝ × (0, ∞)ⁿ → ℝ` is continuous on
`[0, ∞) × (0, ∞)ⁿ` and of class `C^{1,2}` on `(0, ∞) × (0, ∞)ⁿ`: it is differentiable in `τ` and
of class `C²` in `x`, and `∂_τ G`, `D_i G` and `D²_ij G` are jointly continuous there.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 9, Assumption
E)][fernholz2010optimal]; the spelling of `C^{1,2}` through these partial derivatives is the
reading here. -/
def IsC12 (G : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × (Fin n → ℝ) => G p.1 p.2) (Set.Ici 0 ×ˢ orthant n) ∧
  (∀ x ∈ orthant n, DifferentiableOn ℝ (fun τ => G τ x) (Set.Ioi 0)) ∧
  (∀ τ, 0 < τ → ContDiffOn ℝ 2 (G τ) (orthant n)) ∧
  ContinuousOn (fun p : ℝ × (Fin n → ℝ) => deriv (fun τ => G τ p.2) p.1)
    (Set.Ioi 0 ×ˢ orthant n) ∧
  (∀ i, ContinuousOn (fun p : ℝ × (Fin n → ℝ) => MetaMathlibExt.partialDeriv (G p.1) i p.2)
    (Set.Ioi 0 ×ˢ orthant n)) ∧
  ∀ i j, ContinuousOn (fun p : ℝ × (Fin n → ℝ) =>
    MetaMathlibExt.partialDeriv (MetaMathlibExt.partialDeriv (G p.1) j) i p.2)
    (Set.Ioi 0 ×ˢ orthant n)

/-- **Standing assumptions.** For continuous coefficients `b` and `s` on the orthant, a function `H`
and a function `G`:

* `s(x)` is invertible for every `x` in the orthant;
* from every `x` in the orthant the capitalization equation has a weak solution, on some
  filtered probability space, with values in the orthant, and it is unique in distribution: all
  solutions started at `x` have the same path law `P_x`;
* for every such solution, `∫_0^T ∑_i (|b_i(X)| + a_ii(X) + Θ_i²(X)) dt < ∞` almost surely for every
  `T`;
* `H` is of class `C²` and `x_i b_i(x) = ∑_j x_i x_j a_ij(x) D_j H(x)`;
* `G` is positive and of class `C^{1,2}`, solves `∂_τ G = L G - k G` on `(0, ∞) × (0, ∞)ⁿ` with
  `G(0, ·) = g`, and `G(τ, x) = E_{P_x}[g(X(τ)) exp (-∫_0^τ k(X(t)) dt)]`: for every solution
  started at `x`, `k(X)` is integrable on `[0, τ]` along every path and the expectation of the
  positive integrand, taken in `[0, ∞]`, is `G(τ, x)`.

The weak solutions and their laws `P_x` are read through all solutions on probability spaces in
`Type`; this is the reading here.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 8, (8.1) and Assumptions C
and D; Section 9, (9.3), (9.4) and Assumption E)][fernholz2010optimal]. -/
structure StandingAssumptions (b : (Fin n → ℝ) → Fin n → ℝ)
    (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (H : (Fin n → ℝ) → ℝ)
    (G : ℝ → (Fin n → ℝ) → ℝ) : Prop where
  continuous_b : ContinuousOn b (orthant n)
  continuous_s : ContinuousOn s (orthant n)
  invertible : ∀ x ∈ orthant n, IsUnit (s x).det
  exists_solution : ∀ x ∈ orthant n, ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω')
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (W : Fin n → ℝ≥0 → Ω' → ℝ)
    (X : ℝ≥0 → Ω' → Fin n → ℝ), IsProbabilityMeasure P ∧ IsCapitalizationProcess P F W b s x X
  unique_law : ∀ x ∈ orthant n, ∀ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁)
    (F₁ : Filtration ℝ≥0 ‹MeasurableSpace Ω₁›) (W₁ : Fin n → ℝ≥0 → Ω₁ → ℝ)
    (X₁ : ℝ≥0 → Ω₁ → Fin n → ℝ) (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂)
    (F₂ : Filtration ℝ≥0 ‹MeasurableSpace Ω₂›) (W₂ : Fin n → ℝ≥0 → Ω₂ → ℝ)
    (X₂ : ℝ≥0 → Ω₂ → Fin n → ℝ), IsProbabilityMeasure P₁ → IsProbabilityMeasure P₂ →
    IsCapitalizationProcess P₁ F₁ W₁ b s x X₁ → IsCapitalizationProcess P₂ F₂ W₂ b s x X₂ →
    pathLaw P₁ X₁ = pathLaw P₂ X₂
  finite_integrals : ∀ x ∈ orthant n, ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω')
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (W : Fin n → ℝ≥0 → Ω' → ℝ)
    (X : ℝ≥0 → Ω' → Fin n → ℝ), IsCapitalizationProcess P F W b s x X →
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (∑ i,
      (|b (X u.toNNReal ω) i| + covariance s (X u.toNNReal ω) i i +
        marketPriceOfRisk b s (X u.toNNReal ω) i ^ 2))) < ⊤
  gradient : IsGradientDrift b s H
  G_pos : ∀ τ, 0 ≤ τ → ∀ x ∈ orthant n, 0 < G τ x
  G_C12 : IsC12 G
  G_pde : ∀ τ, 0 < τ → ∀ x ∈ orthant n,
    deriv (fun τ' => G τ' x) τ = generator b s (G τ) x - killingRate s H x * G τ x
  G_initial : ∀ x ∈ orthant n, G 0 x = terminalPayoff H x
  G_feynmanKac : ∀ (τ : ℝ≥0), ∀ x ∈ orthant n, ∀ (Ω' : Type) (_ : MeasurableSpace Ω')
    (P : Measure Ω') (F : Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (W : Fin n → ℝ≥0 → Ω' → ℝ)
    (X : ℝ≥0 → Ω' → Fin n → ℝ), IsProbabilityMeasure P → IsCapitalizationProcess P F W b s x X →
    (∀ ω, IntervalIntegrable (fun u : ℝ => killingRate s H (X u.toNNReal ω)) volume 0 τ) ∧
    ENNReal.ofReal (G τ x) = ∫⁻ ω, ENNReal.ofReal (terminalPayoff H (X τ ω) *
      Real.exp (-∫ u in (0 : ℝ)..τ, killingRate s H (X u.toNNReal ω))) ∂P

/-- **Relative arbitrage function.** `U : [0, ∞) × (0, ∞)ⁿ → [0, ∞]` is the relative arbitrage
function if `U(T, x) = E_{P_x}[Z(T) (X_1(T) + ⋯ + X_n(T))] / (x_1 + ⋯ + x_n)` for every `T` and
every `x` in the orthant: for every solution started at `x` on a probability space in `Type`, the
expectation of the nonnegative quantity `Z(T) (X_1(T) + ⋯ + X_n(T))` (positive for `n > 0`),
taken in `[0, ∞]`, divided by
`x_1 + ⋯ + x_n`, is `U(T, x)`. The source relates its corresponding quantities under its own
hypotheses and admissibility conditions. No equality to `matchingProportion` is asserted here.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 9, equation (9.1), and
Section 6, (6.1) and (6.2))][fernholz2010optimal]. -/
def IsRelativeArbitrageFunction (b : (Fin n → ℝ) → Fin n → ℝ)
    (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : ℝ≥0 → (Fin n → ℝ) → ℝ≥0∞) : Prop :=
  ∀ (T : ℝ≥0), ∀ x ∈ orthant n, ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω')
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (W : Fin n → ℝ≥0 → Ω' → ℝ)
    (X : ℝ≥0 → Ω' → Fin n → ℝ), IsProbabilityMeasure P → IsCapitalizationProcess P F W b s x X →
    U T x = (∫⁻ ω, ENNReal.ofReal (deflator P F W b s X T ω * ∑ i, X T ω i) ∂P) /
      ENNReal.ofReal (∑ i, x i)

end Domains.Economics.Finance.OptimalRelativeArbitrage
