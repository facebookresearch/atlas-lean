/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag

/-!
# The Merton problem with proportional transaction costs

A bond of constant value `1` and a stock whose price `S_t = S₀ exp((μ - σ²/2) t + σ W_t)` is driven
by a standard Brownian motion `W` on a complete filtered probability space. Shares are bought at the
ask price `(1 + λ̄) S` and sold at the bid price `(1 - λ̲) S`. An investor who starts with `η_B`
bonds and `η_S` shares chooses a trading strategy and a consumption rate, and ranks the admissible
pairs by the expected discounted logarithmic utility of consumption. A shadow price is a
frictionless price process within the bid–ask spread that offers the same maximal expected utility.
Time runs over `ℝ≥0`.

## Main definitions

* `Market`: the market and the investor; `Market.stock`, `Market.bid` and `Market.ask` are the
  stock, bid and ask prices.
* `TradingStrategy`, `IsConsumptionRate`: trading strategies and consumption rates.
* `IsSelfFinancing`: the self-financing condition for given bid and ask price processes.
* `liquidationValue`, `IsAdmissible`, `expectedUtility`, `IsOptimal`, `maxUtility`: the liquidation
  value, admissible and optimal pairs, and the maximal expected utility.
* `IsSemimartingale`, `IsShadowPrice`: semimartingales and shadow price processes.

## Main results

* `Market.bid_pos`, `Market.bid_lt_ask`: the bid price is positive and below the ask price.
* `liquidationValue_self`: with equal bid and ask prices `S`, the liquidation value is
  `φ⁰ + φ¹ S`.
* `liquidationValue_le`: with a price `S` between the bid and the ask prices, the liquidation value
  is at most `φ⁰ + φ¹ S`.

## References

* [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
  transaction costs* (Sections 2 and 3)][kallsen2010shadow]
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal

namespace Domains.Economics.Finance.TransactionCosts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The Merton problem with proportional transaction costs**: the market and the investor. A
probability measure `P` on `Ω` with a filtration `F` indexed by time `t ∈ ℝ≥0` is complete (`P` is
complete and `F 0` contains the `P`-null sets) and carries a standard Brownian motion `W` for `F`:
Mathlib's `IsBrownianReal`, adapted to `F`, with `W t - W s` independent of `F s` for `s ≤ t`. A
bond has constant value `1` and the stock has price `S_t = S₀ exp((μ - σ²/2) t + σ W_t)`
(`Market.stock`) with `S₀ > 0`, `σ > 0` and `μ ∈ ℝ`. Purchases cost the fraction `λ̄ ≥ 0`
(`costBuy`) and sales the fraction `λ̲ ∈ [0, 1)` (`costSell`) of the amount transacted, and the two
fractions are not both zero. The investor starts with `η_B ≥ 0` bonds and `η_S ≥ 0` shares and has
the impatience rate `δ > 0`.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, (2.1) and Definition 2.3)][kallsen2010shadow]. -/
structure Market (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  /-- The probability measure. -/
  P : Measure Ω
  isProbabilityMeasure : IsProbabilityMeasure P
  isComplete : P.IsComplete
  /-- The filtration. -/
  F : Filtration ℝ≥0 mΩ
  measurableSet_of_null : ∀ s, P s = 0 → MeasurableSet[F 0] s
  /-- The Brownian motion. -/
  W : ℝ≥0 → Ω → ℝ
  isBrownianReal : IsBrownianReal W P
  adapted : Adapted F W
  indep : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P
  /-- The initial stock price `S₀`. -/
  S₀ : ℝ
  /-- The drift `μ`. -/
  μ : ℝ
  /-- The volatility `σ`. -/
  σ : ℝ
  S₀_pos : 0 < S₀
  σ_pos : 0 < σ
  /-- The fraction `λ̄` of the amount transacted that a purchase costs. -/
  costBuy : ℝ
  /-- The fraction `λ̲` of the amount transacted that a sale costs. -/
  costSell : ℝ
  costBuy_nonneg : 0 ≤ costBuy
  costSell_nonneg : 0 ≤ costSell
  costSell_lt_one : costSell < 1
  costs_ne_zero : costBuy ≠ 0 ∨ costSell ≠ 0
  /-- The initial number `η_B` of bonds. -/
  ηB : ℝ
  /-- The initial number `η_S` of shares. -/
  ηS : ℝ
  ηB_nonneg : 0 ≤ ηB
  ηS_nonneg : 0 ≤ ηS
  /-- The impatience rate `δ`. -/
  δ : ℝ
  δ_pos : 0 < δ

namespace Market

variable (M : Market Ω)

/-- The **stock price** `S_t = S₀ exp((μ - σ²/2) t + σ W_t)` of the market `M`.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, (2.1))][kallsen2010shadow]. -/
noncomputable def stock (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.S₀ * Real.exp ((M.μ - M.σ ^ 2 / 2) * t + M.σ * M.W t ω)

/-- The **bid price** `S̲ = (1 - λ̲) S` of the market `M`.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, (2.2))][kallsen2010shadow]. -/
noncomputable def bid (t : ℝ≥0) (ω : Ω) : ℝ :=
  (1 - M.costSell) * M.stock t ω

/-- The **ask price** `S̄ = (1 + λ̄) S` of the market `M`.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, (2.2))][kallsen2010shadow]. -/
noncomputable def ask (t : ℝ≥0) (ω : Ω) : ℝ :=
  (1 + M.costBuy) * M.stock t ω

-- Unfolds `Market.stock`.
theorem stock_def (t : ℝ≥0) (ω : Ω) :
    M.stock t ω = M.S₀ * Real.exp ((M.μ - M.σ ^ 2 / 2) * t + M.σ * M.W t ω) := by
  rw [stock]

-- Unfolds `Market.bid`.
theorem bid_def (t : ℝ≥0) (ω : Ω) : M.bid t ω = (1 - M.costSell) * M.stock t ω := by
  rw [bid]

-- Unfolds `Market.ask`.
theorem ask_def (t : ℝ≥0) (ω : Ω) : M.ask t ω = (1 + M.costBuy) * M.stock t ω := by
  rw [ask]

/-- The bid price of the market `M` is positive.

Source: derived here. -/
theorem bid_pos (t : ℝ≥0) (ω : Ω) : 0 < M.bid t ω :=
  mul_pos (sub_pos.2 M.costSell_lt_one) (mul_pos M.S₀_pos (Real.exp_pos _))

/-- The bid price of the market `M` is strictly below its ask price.

Source: derived here. -/
theorem bid_lt_ask (t : ℝ≥0) (ω : Ω) : M.bid t ω < M.ask t ω := by
  have hS : 0 < M.stock t ω := mul_pos M.S₀_pos (Real.exp_pos _)
  have hc : 0 < M.costBuy + M.costSell := by
    rcases M.costs_ne_zero with h | h
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne M.costBuy_nonneg (Ne.symm h))
        M.costSell_nonneg
    · exact add_pos_of_nonneg_of_pos M.costBuy_nonneg
        (lt_of_le_of_ne M.costSell_nonneg (Ne.symm h))
  rw [bid_def, ask_def]
  nlinarith

end Market

/-- The **Lebesgue–Stieltjes measure** on `ℝ` of a nondecreasing path `g` on `ℝ≥0`: the measure of
Mathlib's `Monotone.stieltjesFunction`, which takes right limits, of the path `x ↦ g (max x 0)`
extended to negative times by its initial value.

Source: introduced here, for the Stieltjes integrals of [J. Kallsen and J. Muhle-Karbe, *On using
shadow prices in portfolio optimization with transaction costs* (Section 2,
(2.4))][kallsen2010shadow]. -/
noncomputable def pathMeasure {g : ℝ≥0 → ℝ} (hg : Monotone g) : Measure ℝ :=
  (hg.comp Real.toNNReal_monotone).stieltjesFunction.measure

-- Unfolds `pathMeasure`.
theorem pathMeasure_def {g : ℝ≥0 → ℝ} (hg : Monotone g) :
    pathMeasure hg = (hg.comp Real.toNNReal_monotone).stieltjesFunction.measure := by
  rw [pathMeasure]

/-- A **trading strategy** for the filtration `F`: predictable processes `φ⁰` (`bond`) and `φ¹`
(`stock`) of holdings in bond and stock, with every path of `φ⁰` of finite variation on bounded
intervals and `φ¹ = φ↑ - φ↓` for nondecreasing processes `φ↑` (`buy`) and `φ↓` (`sell`) that do not
grow at the same time: on every path their measures `pathMeasure` are mutually singular. The source
asks only for predictable processes of finite variation (Definition 2.1); here the paths of `φ↑`
and `φ↓` are left-continuous, so that the holdings at time `t` do not yet include a trade made at
`t`.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, Definition 2.1 and the paragraph after it)][kallsen2010shadow]. -/
structure TradingStrategy (F : Filtration ℝ≥0 mΩ) where
  /-- The number `φ⁰` of bonds held. -/
  bond : ℝ≥0 → Ω → ℝ
  /-- The number `φ¹` of shares held. -/
  stock : ℝ≥0 → Ω → ℝ
  /-- The nondecreasing process `φ↑` of purchases. -/
  buy : ℝ≥0 → Ω → ℝ
  /-- The nondecreasing process `φ↓` of sales. -/
  sell : ℝ≥0 → Ω → ℝ
  isStronglyPredictable_bond : IsStronglyPredictable F bond
  isStronglyPredictable_stock : IsStronglyPredictable F stock
  locallyBoundedVariationOn_bond : ∀ ω, LocallyBoundedVariationOn (bond · ω) Set.univ
  monotone_buy : ∀ ω, Monotone (buy · ω)
  monotone_sell : ∀ ω, Monotone (sell · ω)
  stock_eq : ∀ t ω, stock t ω = buy t ω - sell t ω
  isLeftContinuous_buy : ∀ ω, IsLeftContinuous (buy · ω)
  isLeftContinuous_sell : ∀ ω, IsLeftContinuous (sell · ω)
  mutuallySingular : ∀ ω, pathMeasure (monotone_buy ω) ⟂ₘ pathMeasure (monotone_sell ω)

/-- A **consumption rate** for the filtration `F` under `P`: a nonnegative process `c`,
progressively measurable for `F`, such that for every `t` and `P`-almost every `ω`,
`∫_0^t c_s ds < ∞`, the integral being the Lebesgue integral `∫⁻` of the path. The source asks for
an adapted `c` (Definition 2.1); progressive measurability makes the paths measurable, as its
integrals `∫_0^t c_s ds` and (2.5) presuppose.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, Definition 2.1)][kallsen2010shadow]. -/
def IsConsumptionRate (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (c : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t ω, 0 ≤ c t ω) ∧ IsProgressive F c ∧
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∫⁻ x in Set.Ico (0 : ℝ) t, ENNReal.ofReal (c x.toNNReal ω) < ∞

-- Unfolds `IsConsumptionRate`.
theorem isConsumptionRate_iff (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (c : ℝ≥0 → Ω → ℝ) :
    IsConsumptionRate F P c ↔ (∀ t ω, 0 ≤ c t ω) ∧ IsProgressive F c ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∫⁻ x in Set.Ico (0 : ℝ) t, ENNReal.ofReal (c x.toNNReal ω) < ∞ :=
  Iff.rfl

/-- The pair `(φ, c)` is **self-financing** under `P` for the bid price process `S̲` (`bid`) and the
ask price process `S̄` (`ask`): `c` is a consumption rate and, for `P`-almost every `ω`, for every
`t`, `φ⁰_t = φ⁰_0 + ∫_[0,t) S̲_s dφ↓_s - ∫_[0,t) S̄_s dφ↑_s - ∫_0^t c_s ds`, where the Stieltjes
integrals are integrals of integrable functions for `pathMeasure` and the last integral is the
Lebesgue integral `∫⁻` of the path. The integrals of (2.4) are taken over `[0, t)`, matching the
left-continuous paths of `TradingStrategy`: the jump of `φ↑` or `φ↓` just after `s` is a trade
decided at `s`, so it is charged the price at `s`, which for the continuous bid and ask prices of
(2.1)–(2.2) is the `S_{s-}` of (2.4). For a frictionless price process `S`, the condition is the one
with `bid = ask = S` (Remark 2.2).

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, (2.3), (2.4) and Remark 2.2)][kallsen2010shadow]. -/
def IsSelfFinancing {F : Filtration ℝ≥0 mΩ} (P : Measure Ω) (bid ask : ℝ≥0 → Ω → ℝ)
    (φ : TradingStrategy F) (c : ℝ≥0 → Ω → ℝ) : Prop :=
  IsConsumptionRate F P c ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    IntegrableOn (fun x : ℝ ↦ bid x.toNNReal ω) (Set.Ico 0 t) (pathMeasure (φ.monotone_sell ω)) ∧
    IntegrableOn (fun x : ℝ ↦ ask x.toNNReal ω) (Set.Ico 0 t) (pathMeasure (φ.monotone_buy ω)) ∧
    φ.bond t ω = φ.bond 0 ω +
      ∫ x in Set.Ico (0 : ℝ) t, bid x.toNNReal ω ∂pathMeasure (φ.monotone_sell ω) -
      ∫ x in Set.Ico (0 : ℝ) t, ask x.toNNReal ω ∂pathMeasure (φ.monotone_buy ω) -
      (∫⁻ x in Set.Ico (0 : ℝ) t, ENNReal.ofReal (c x.toNNReal ω)).toReal

-- Unfolds `IsSelfFinancing`.
theorem isSelfFinancing_iff {F : Filtration ℝ≥0 mΩ} (P : Measure Ω) (bid ask : ℝ≥0 → Ω → ℝ)
    (φ : TradingStrategy F) (c : ℝ≥0 → Ω → ℝ) :
    IsSelfFinancing P bid ask φ c ↔ IsConsumptionRate F P c ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun x : ℝ ↦ bid x.toNNReal ω) (Set.Ico 0 t)
        (pathMeasure (φ.monotone_sell ω)) ∧
      IntegrableOn (fun x : ℝ ↦ ask x.toNNReal ω) (Set.Ico 0 t)
        (pathMeasure (φ.monotone_buy ω)) ∧
      φ.bond t ω = φ.bond 0 ω +
        ∫ x in Set.Ico (0 : ℝ) t, bid x.toNNReal ω ∂pathMeasure (φ.monotone_sell ω) -
        ∫ x in Set.Ico (0 : ℝ) t, ask x.toNNReal ω ∂pathMeasure (φ.monotone_buy ω) -
        (∫⁻ x in Set.Ico (0 : ℝ) t, ENNReal.ofReal (c x.toNNReal ω)).toReal :=
  Iff.rfl

/-- The **liquidation value** `V(φ) = φ⁰ + (φ¹)⁺ S̲ - (φ¹)⁻ S̄` of a trading strategy `φ` for the
bid price process `S̲` (`bid`) and the ask price process `S̄` (`ask`).

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, Definition 2.3)][kallsen2010shadow]. -/
noncomputable def liquidationValue {F : Filtration ℝ≥0 mΩ} (bid ask : ℝ≥0 → Ω → ℝ)
    (φ : TradingStrategy F) (t : ℝ≥0) (ω : Ω) : ℝ :=
  φ.bond t ω + (φ.stock t ω)⁺ * bid t ω - (φ.stock t ω)⁻ * ask t ω

-- Unfolds `liquidationValue`.
theorem liquidationValue_def {F : Filtration ℝ≥0 mΩ} (bid ask : ℝ≥0 → Ω → ℝ)
    (φ : TradingStrategy F) (t : ℝ≥0) (ω : Ω) :
    liquidationValue bid ask φ t ω =
      φ.bond t ω + (φ.stock t ω)⁺ * bid t ω - (φ.stock t ω)⁻ * ask t ω := by
  rw [liquidationValue]

/-- In a frictionless market with price process `S`, the liquidation value of a trading strategy
`φ` is `φ⁰ + φ¹ S`.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, Definition 2.3; Section 3, (3.6))][kallsen2010shadow], also stated on
the ATLAS roadmap page *Merton problem with proportional transaction costs*. -/
theorem liquidationValue_self {F : Filtration ℝ≥0 mΩ} (S : ℝ≥0 → Ω → ℝ) (φ : TradingStrategy F)
    (t : ℝ≥0) (ω : Ω) : liquidationValue S S φ t ω = φ.bond t ω + φ.stock t ω * S t ω := by
  rw [liquidationValue_def, add_sub_assoc, ← sub_mul, posPart_sub_negPart]

/-- If `S̲_t ≤ S_t ≤ S̄_t`, then the liquidation value at time `t` of a trading strategy `φ` for the
bid price `S̲` (`bid`) and the ask price `S̄` (`ask`) is at most `φ⁰_t + φ¹_t S_t`.

Source: derived here. -/
theorem liquidationValue_le {F : Filtration ℝ≥0 mΩ} {bid ask S : ℝ≥0 → Ω → ℝ}
    (φ : TradingStrategy F) {t : ℝ≥0} {ω : Ω} (hbid : bid t ω ≤ S t ω) (hask : S t ω ≤ ask t ω) :
    liquidationValue bid ask φ t ω ≤ φ.bond t ω + φ.stock t ω * S t ω := by
  rw [← liquidationValue_self, liquidationValue_def, liquidationValue_def]
  have h1 := mul_le_mul_of_nonneg_left hbid (posPart_nonneg (φ.stock t ω))
  have h2 := mul_le_mul_of_nonneg_left hask (negPart_nonneg (φ.stock t ω))
  linarith

/-- A pair `(φ, c)` is **admissible** in the market `M` for the bid price process `S̲` (`bid`) and
the ask price process `S̄` (`ask`) if it is self-financing for them under `M.P` and, almost surely,
`(φ⁰_0, φ¹_0) = (η_B, η_S)` and the liquidation value is nonnegative at every time.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, Definition 2.3)][kallsen2010shadow]. -/
def IsAdmissible (M : Market Ω) (bid ask : ℝ≥0 → Ω → ℝ) (φ : TradingStrategy M.F)
    (c : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSelfFinancing M.P bid ask φ c ∧ ∀ᵐ ω ∂M.P,
    φ.bond 0 ω = M.ηB ∧ φ.stock 0 ω = M.ηS ∧ ∀ t, 0 ≤ liquidationValue bid ask φ t ω

-- Unfolds `IsAdmissible`.
theorem isAdmissible_iff (M : Market Ω) (bid ask : ℝ≥0 → Ω → ℝ) (φ : TradingStrategy M.F)
    (c : ℝ≥0 → Ω → ℝ) :
    IsAdmissible M bid ask φ c ↔ IsSelfFinancing M.P bid ask φ c ∧ ∀ᵐ ω ∂M.P,
      φ.bond 0 ω = M.ηB ∧ φ.stock 0 ω = M.ηS ∧ ∀ t, 0 ≤ liquidationValue bid ask φ t ω :=
  Iff.rfl

/-- The **discounted logarithmic utility** `∫_0^∞ e^{-δt} log c_t dt` of a path `c`, in `EReal`: the
Lebesgue integral `∫⁻` of the positive part of `e^{-δt} log c_t` minus that of its negative part,
where `log c_t` is read as `-∞` when `c_t ≤ 0`. When both integrals are infinite, where the integral
is undefined, the difference `∞ - ∞` is read as `-∞` (`⊥`).

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, (2.5))][kallsen2010shadow]. -/
noncomputable def pathUtility (δ : ℝ) (c : ℝ≥0 → ℝ) : EReal :=
  ((∫⁻ x in Set.Ici (0 : ℝ), if c x.toNNReal ≤ 0 then 0 else
      ENNReal.ofReal (Real.exp (-(δ * x)) * Real.log (c x.toNNReal)) : ℝ≥0∞) : EReal) -
    ((∫⁻ x in Set.Ici (0 : ℝ), if c x.toNNReal ≤ 0 then ∞ else
      ENNReal.ofReal (-(Real.exp (-(δ * x)) * Real.log (c x.toNNReal))) : ℝ≥0∞) : EReal)

-- Unfolds `pathUtility`.
theorem pathUtility_def (δ : ℝ) (c : ℝ≥0 → ℝ) :
    pathUtility δ c =
      ((∫⁻ x in Set.Ici (0 : ℝ), if c x.toNNReal ≤ 0 then 0 else
          ENNReal.ofReal (Real.exp (-(δ * x)) * Real.log (c x.toNNReal)) : ℝ≥0∞) : EReal) -
        ((∫⁻ x in Set.Ici (0 : ℝ), if c x.toNNReal ≤ 0 then ∞ else
          ENNReal.ofReal (-(Real.exp (-(δ * x)) * Real.log (c x.toNNReal))) : ℝ≥0∞) : EReal) := by
  rw [pathUtility]

/-- The **expected utility** `E ∫_0^∞ e^{-δt} log κ_t dt` of a process `κ` in the market `M`, in
`EReal`, for its probability measure `M.P` and its impatience rate `δ = M.δ`: the expectation `∫⁻`
of the positive part of the path utility `pathUtility M.δ (κ · ω)` minus that of its negative part.
When both expectations are infinite, where the expectation is undefined, the difference `∞ - ∞` is
read as `-∞` (`⊥`).

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, (2.5))][kallsen2010shadow]. -/
noncomputable def expectedUtility (M : Market Ω) (κ : ℝ≥0 → Ω → ℝ) : EReal :=
  ((∫⁻ ω, (pathUtility M.δ (κ · ω)).toENNReal ∂M.P : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, (-pathUtility M.δ (κ · ω)).toENNReal ∂M.P : ℝ≥0∞) : EReal)

-- Unfolds `expectedUtility`.
theorem expectedUtility_def (M : Market Ω) (κ : ℝ≥0 → Ω → ℝ) :
    expectedUtility M κ = ((∫⁻ ω, (pathUtility M.δ (κ · ω)).toENNReal ∂M.P : ℝ≥0∞) : EReal) -
      ((∫⁻ ω, (-pathUtility M.δ (κ · ω)).toENNReal ∂M.P : ℝ≥0∞) : EReal) := by
  rw [expectedUtility]

/-- An admissible pair `(φ, c)` in the market `M` for the bid price process `S̲` (`bid`) and the ask
price process `S̄` (`ask`) is **optimal** if its expected utility with the impatience rate `M.δ`
is at least that of every admissible pair `(ψ, κ)`.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, Definition 2.3)][kallsen2010shadow]. -/
def IsOptimal (M : Market Ω) (bid ask : ℝ≥0 → Ω → ℝ) (φ : TradingStrategy M.F)
    (c : ℝ≥0 → Ω → ℝ) : Prop :=
  IsAdmissible M bid ask φ c ∧ ∀ (ψ : TradingStrategy M.F) (κ : ℝ≥0 → Ω → ℝ),
    IsAdmissible M bid ask ψ κ → expectedUtility M κ ≤ expectedUtility M c

-- Unfolds `IsOptimal`.
theorem isOptimal_iff (M : Market Ω) (bid ask : ℝ≥0 → Ω → ℝ) (φ : TradingStrategy M.F)
    (c : ℝ≥0 → Ω → ℝ) :
    IsOptimal M bid ask φ c ↔ IsAdmissible M bid ask φ c ∧ ∀ (ψ : TradingStrategy M.F)
      (κ : ℝ≥0 → Ω → ℝ), IsAdmissible M bid ask ψ κ →
        expectedUtility M κ ≤ expectedUtility M c :=
  Iff.rfl

/-- The **maximal expected utility** in the market `M` for the bid price process `S̲` (`bid`) and
the ask price process `S̄` (`ask`): the supremum, in `EReal`, of the expected utilities with the
impatience rate `M.δ` of the admissible pairs.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, Definition 2.3; Section 3, Definition 3.1)][kallsen2010shadow]. -/
noncomputable def maxUtility (M : Market Ω) (bid ask : ℝ≥0 → Ω → ℝ) : EReal :=
  ⨆ (ψ : TradingStrategy M.F) (κ : ℝ≥0 → Ω → ℝ) (_ : IsAdmissible M bid ask ψ κ),
    expectedUtility M κ

-- Unfolds `maxUtility`.
theorem maxUtility_def (M : Market Ω) (bid ask : ℝ≥0 → Ω → ℝ) :
    maxUtility M bid ask = ⨆ (ψ : TradingStrategy M.F) (κ : ℝ≥0 → Ω → ℝ)
      (_ : IsAdmissible M bid ask ψ κ), expectedUtility M κ := by
  rw [maxUtility]

/-- A real **semimartingale** for the filtration `F` under `P`: for `P`-almost every `ω`,
`X_t = X_0 + M_t + A_t` for every `t`, where `X_0` is measurable for `F 0`, `M` is a local
martingale (Mathlib's `Locally` of `Martingale`) and `A` is adapted with paths of finite variation
on bounded intervals, and both `M` and `A` have càdlàg paths starting at `0`.

Source: introduced here, for the semimartingales of [J. Kallsen and J. Muhle-Karbe, *On using
shadow prices in portfolio optimization with transaction costs* (Section 3, Definition
3.1)][kallsen2010shadow]. -/
def IsSemimartingale (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ M A : ℝ≥0 → Ω → ℝ, Locally (fun Y ↦ Martingale Y F P) F M P ∧ Adapted F A ∧
    (∀ ω, IsCadlag (M · ω) ∧ IsCadlag (A · ω) ∧ LocallyBoundedVariationOn (A · ω) Set.univ ∧
      M 0 ω = 0 ∧ A 0 ω = 0) ∧
    Measurable[F 0] (X 0) ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + A t ω

-- Unfolds `IsSemimartingale`.
theorem isSemimartingale_iff (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) :
    IsSemimartingale F P X ↔ ∃ M A : ℝ≥0 → Ω → ℝ,
      Locally (fun Y ↦ Martingale Y F P) F M P ∧ Adapted F A ∧
      (∀ ω, IsCadlag (M · ω) ∧ IsCadlag (A · ω) ∧ LocallyBoundedVariationOn (A · ω) Set.univ ∧
        M 0 ω = 0 ∧ A 0 ω = 0) ∧
      Measurable[F 0] (X 0) ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + A t ω :=
  Iff.rfl

/-- A **shadow price process** for the market `M`: a semimartingale `S` for `M.F` under `M.P` with
`S̲ ≤ S ≤ S̄` almost surely at every time, whose maximal expected utility as a frictionless price
process, `maxUtility M S S`, equals the maximal expected utility with transaction costs,
`maxUtility M M.bid M.ask`. The frictionless market has the trading strategies of
`TradingStrategy`, self-financing for bid and ask prices both equal to `S` (Remark 2.2), as on the
ATLAS roadmap page *Merton problem with proportional transaction costs*; the source's proof of
Lemma 4.5 drops the finite-variation restriction in its frictionless market.

Source: [J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization with
transaction costs* (Section 2, Remark 2.2; Section 3, Definition 3.1 and
(3.1))][kallsen2010shadow]. -/
def IsShadowPrice (M : Market Ω) (S : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSemimartingale M.F M.P S ∧ (∀ᵐ ω ∂M.P, ∀ t, M.bid t ω ≤ S t ω ∧ S t ω ≤ M.ask t ω) ∧
    maxUtility M S S = maxUtility M M.bid M.ask

-- Unfolds `IsShadowPrice`.
theorem isShadowPrice_iff (M : Market Ω) (S : ℝ≥0 → Ω → ℝ) :
    IsShadowPrice M S ↔ IsSemimartingale M.F M.P S ∧
      (∀ᵐ ω ∂M.P, ∀ t, M.bid t ω ≤ S t ω ∧ S t ω ≤ M.ask t ω) ∧
      maxUtility M S S = maxUtility M M.bid M.ask :=
  Iff.rfl

end Domains.Economics.Finance.TransactionCosts
