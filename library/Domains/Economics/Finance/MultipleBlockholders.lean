/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianSignalInNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Trading and intervention by multiple blockholders

Edmans and Manso's model of governance by `I ≥ 1` blockholders. The firm has one share; the
manager owns `α` of it and each blockholder `β / I`, with `α + β < 1`. In the first stage the
manager chooses an action `a ≥ 0` at cost `a`, which only he observes, and each blockholder `i`
an action `bᵢ ≥ 0` at cost `bᵢ`, which everyone observes. Firm value is
`ṽ = φ_a log (1 + a) + φ_b log (1 + ∑ᵢ bᵢ) + η̃` with `η̃ ~ N(0, σ_η²)`. In the second stage each
blockholder observes `ṽ` and submits an order `xᵢ`, noise traders submit `ε̃ ~ N(0, σ_ε²)`
independent of `η̃`, and a competitive market maker who observes the order flow
`ỹ = ∑ᵢ xᵢ + ε̃` sets the price `p̃ = E[ṽ | ỹ]`.

`BlockholderModel` holds the parameters and their restrictions. The random variables live on
`ℝ × ℝ` with the law `BlockholderModel.noiseLaw` of `(η̃, ε̃)`. A second-stage strategy profile
is a family of orders `x : Fin I → ℝ → ℝ` (blockholder `i` orders `x i v` when `ṽ = v`) and a
pricing rule `P : ℝ → ℝ`; across the subgames of the first stage, both may depend on the public
actions `b` but not on the manager's private action `a`.

* `BlockholderModel.IsTradingEquilibrium`: the trading-stage equilibrium for conjectures `â`,
  `b̂` about the first-stage actions: each blockholder's order maximizes her expected profit
  given `ṽ = v`, for every `v`, and `P (ỹ)` is a version of the conditional expectation of `ṽ`
  given `ỹ` when `ṽ` has the law the conjectures give it.
  `BlockholderModel.IsLinearTradingEquilibrium` adds that the orders and the pricing rule are
  affine.
* `BlockholderModel.managerObjective`, `BlockholderModel.blockholderObjective`: the payoffs
  `α E[p̃] - a` and `E[xᵢ (ṽ - p̃)] + E[(β / I) ṽ] - bᵢ`, each expectation read as `0` when it
  does not exist. When the price, respectively the trading profit `xᵢ (ṽ - p̃)`, is integrable,
  as at the linear trading equilibrium, they are the expected payoffs `E[α p̃ - a]` and
  `E[xᵢ (ṽ - p̃) + (β / I) ṽ - bᵢ]`.
* `BlockholderModel.priceInformativeness`: `E[dp̃ / dṽ]`, the expectation of the derivative of
  the price `P (∑ᵢ xᵢ (v) + ε̃)` in `v` at `v = ṽ`.

## Main results

* `BlockholderModel.kyle_trading_equilibrium`: for any conjectures `â`, `b̂`, with
  `μ = φ_a log (1 + â) + φ_b log (1 + ∑ᵢ b̂ᵢ)`, the linear trading equilibria are exactly the
  profile `xᵢ (v) = γ (v - μ)`, `P (y) = μ + λ y`, with `λ = √I / (I + 1) · σ_η / σ_ε` and
  `γ = 1 / √I · σ_ε / σ_η`; each blockholder's expected trading profit there is
  `σ_η σ_ε / (√I (I + 1))` when the actions equal the conjectures, and price informativeness
  is `I / (I + 1)`.

## Conventions

The restriction that makes the equilibrium actions strictly positive is taken to be
`φ_a α I / (I + 1) > 1` and `φ_b β / I > 1`: these are the conditions under which the actions
`a = φ_a α I / (I + 1) - 1` and `∑ᵢ bᵢ = φ_b β / I - 1` of the source's first-stage equilibrium
(Proposition 3, equations (7) and (8)) are strictly positive. Strategies and pricing rules are
measurable, an expectation that does not exist is read as `0`, and the derivative of a function
where it is not differentiable is read as `0`.

## References

* A. Edmans and G. Manso, "Governance Through Trading and Intervention: A Theory of Multiple
  Blockholders", *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the authors'
  manuscript marked as forthcoming in the journal (the version read): Section 2 (equation (1),
  the ownership, the trading stage and the objectives), Section 2.1 (Propositions 1 and 2,
  equations (2)–(6)), Section 2.2 (Proposition 3, equations (7), (8), (10) and (13)) and
  Appendix A (the proofs of Propositions 1 and 2 and the sufficient conditions for positive
  actions).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Domains.Economics.Finance

/-- **The Edmans–Manso model of multiple blockholders.** The number $I \ge 1$ of blockholders;
the manager's stake $\alpha$ and the blockholders' combined stake $\beta$, each blockholder
holding $\beta / I$ of the firm's one share, with $\alpha + \beta < 1$; the productivities
$\varphi_a, \varphi_b > 0$ of the manager's and the blockholders' actions; and the standard
deviations $\sigma_\eta, \sigma_\varepsilon > 0$ of the firm-value noise $\tilde\eta$ and of the
noise traders' order $\tilde\varepsilon$. The parameters satisfy
$\varphi_a \alpha I / (I + 1) > 1$ and $\varphi_b \beta / I > 1$.

Edmans and Manso restrict the parameters so that the equilibrium actions are strictly positive,
and give sufficient conditions in their Appendix A.

Source: A. Edmans and G. Manso, *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the
authors' manuscript marked as forthcoming in the journal (the version read): Section 2 and
Appendix A. -/
structure BlockholderModel where
  /-- The number of blockholders. -/
  I : ℕ
  /-- The manager's stake. -/
  α : ℝ
  /-- The blockholders' combined stake. -/
  β : ℝ
  /-- The productivity of the manager's action. -/
  φa : ℝ
  /-- The productivity of the blockholders' actions. -/
  φb : ℝ
  /-- The standard deviation of the firm-value noise. -/
  ση : ℝ
  /-- The standard deviation of the noise traders' order. -/
  σε : ℝ
  /-- `I ≥ 1`. -/
  one_le_I : 1 ≤ I
  /-- `α + β < 1`. -/
  add_lt_one : α + β < 1
  /-- `φ_a > 0`. -/
  φa_pos : 0 < φa
  /-- `φ_b > 0`. -/
  φb_pos : 0 < φb
  /-- `σ_η > 0`. -/
  ση_pos : 0 < ση
  /-- `σ_ε > 0`. -/
  σε_pos : 0 < σε
  /-- `φ_a α I / (I + 1) > 1`. -/
  one_lt_manager : 1 < φa * α * I / (I + 1)
  /-- `φ_b β / I > 1`. -/
  one_lt_blockholders : 1 < φb * β / I

namespace BlockholderModel

variable (m : BlockholderModel)

/-! ### The probability space -/

-- The variances `σ_η²` and `σ_ε²`.
def varη : ℝ≥0 := ⟨m.ση ^ 2, sq_nonneg _⟩

def varε : ℝ≥0 := ⟨m.σε ^ 2, sq_nonneg _⟩

-- The joint law of the firm-value noise `η̃` and the noise traders' order `ε̃` on `ℝ × ℝ`: the
-- product of `N(0, σ_η²)` and `N(0, σ_ε²)`, so that `η̃ = ω.1` and `ε̃ = ω.2` are independent.
def noiseLaw : Measure (ℝ × ℝ) := (gaussianReal 0 m.varη).prod (gaussianReal 0 m.varε)

instance : IsProbabilityMeasure m.noiseLaw := by
  unfold noiseLaw
  infer_instance

-- Firm value `φ_a log (1 + a) + φ_b log (1 + ∑ᵢ bᵢ) + η` after the actions `a` and `b` when the
-- firm-value noise is `η`.
def firmValue (a : ℝ≥0) (b : Fin m.I → ℝ≥0) (η : ℝ) : ℝ :=
  m.φa * Real.log (1 + a) + m.φb * Real.log (1 + ∑ i, (b i : ℝ)) + η

/-! ### The trading stage -/

-- The expected trading profit `E[q (v - P (q + ∑_{j ≠ i} x j v + ε̃))]` of blockholder `i` who
-- observes the firm value `v` and orders `q`, while the others follow `x`.
def interimProfit (x : Fin m.I → ℝ → ℝ) (P : ℝ → ℝ) (i : Fin m.I) (v q : ℝ) : ℝ :=
  ∫ e, q * (v - P (∑ j, Function.update (fun j => x j v) i q j + e)) ∂gaussianReal 0 m.varε

/-- **Trading equilibrium of the multiple-blockholder model.** In the Edmans–Manso model with
$I$ blockholders, let $\hat a \ge 0$ and $\hat b_1, \dots, \hat b_I \ge 0$ be the conjectures of
the market maker and the blockholders about the first-stage actions, and let
$\tilde\eta \sim N(0, \sigma_\eta^2)$ and $\tilde\varepsilon \sim N(0, \sigma_\varepsilon^2)$ be
independent. Blockholder $i$ orders $x_i(v)$ when firm value is $v$, and the market maker sets
the price $P(y)$ when the order flow is $y$. The profile $(x, P)$ is a trading equilibrium for
these conjectures when

* every $x_i$ and $P$ is measurable;
* for every blockholder $i$, every firm value $v$ and every order $q$,
  $$E\Bigl[q \bigl(v - P(q + \textstyle\sum_{j \ne i} x_j(v) + \tilde\varepsilon)\bigr)\Bigr]
  \le E\Bigl[x_i(v) \bigl(v - P(\textstyle\sum_j x_j(v) + \tilde\varepsilon)\bigr)\Bigr];$$
* with firm value $\tilde v = \varphi_a \log(1 + \hat a) + \varphi_b \log(1 + \sum_i \hat b_i)
  + \tilde\eta$ and order flow $\tilde y = \sum_i x_i(\tilde v) + \tilde\varepsilon$, the price
  $P(\tilde y)$ equals $E[\tilde v \mid \tilde y]$ almost surely.

An expectation that does not exist is read as $0$. Edmans and Manso state the conditions for a
linear pricing rule: each blockholder maximizes $E[(\tilde v - \tilde p) x_i \mid \tilde v = v]$,
and the market maker sets $\tilde p = E[\tilde v \mid \tilde y]$.

Source: A. Edmans and G. Manso, *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the
authors' manuscript marked as forthcoming in the journal (the version read): Section 2.1 and the
proof of Proposition 1 in Appendix A. -/
def IsTradingEquilibrium (ah : ℝ≥0) (bh : Fin m.I → ℝ≥0) (x : Fin m.I → ℝ → ℝ) (P : ℝ → ℝ) :
    Prop :=
  (∀ i, Measurable (x i)) ∧ Measurable P ∧
    (∀ i v q, m.interimProfit x P i v q ≤ m.interimProfit x P i v (x i v)) ∧
    (fun ω => P (∑ i, x i (m.firmValue ah bh ω.1) + ω.2)) =ᵐ[m.noiseLaw]
      m.noiseLaw[fun ω => m.firmValue ah bh ω.1 |
        MeasurableSpace.comap (fun ω => ∑ i, x i (m.firmValue ah bh ω.1) + ω.2) inferInstance]

/-- **Linear trading equilibrium of the multiple-blockholder model.** In the Edmans–Manso model,
a profile of orders $x_1, \dots, x_I$ and a pricing rule $P$ is a linear trading equilibrium for
the conjectures $\hat a$ and $\hat b$ when it is a trading equilibrium for them
(`BlockholderModel.IsTradingEquilibrium`) and it is linear: there are real numbers $c_i$,
$\gamma_i$, $c$ and $\lambda$ with $x_i(v) = c_i + \gamma_i v$ for all $v$ and
$P(y) = c + \lambda y$ for all $y$.

Source: A. Edmans and G. Manso, *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the
authors' manuscript marked as forthcoming in the journal (the version read): Proposition 1 and
its proof in Appendix A. -/
def IsLinearTradingEquilibrium (ah : ℝ≥0) (bh : Fin m.I → ℝ≥0) (x : Fin m.I → ℝ → ℝ)
    (P : ℝ → ℝ) : Prop :=
  m.IsTradingEquilibrium ah bh x P ∧ (∀ i, ∃ c γ : ℝ, ∀ v, x i v = c + γ * v) ∧
    ∃ c lam : ℝ, ∀ y, P y = c + lam * y

-- Blockholder `i`'s expected trading profit `E[xᵢ(ṽ) (ṽ - P(ỹ))]` when the actions are `a` and
-- `b` and the trading stage follows `x` and `P`.
def tradingProfit (x : Fin m.I → ℝ → ℝ) (P : ℝ → ℝ) (a : ℝ≥0) (b : Fin m.I → ℝ≥0)
    (i : Fin m.I) : ℝ :=
  ∫ ω, x i (m.firmValue a b ω.1) *
    (m.firmValue a b ω.1 - P (∑ j, x j (m.firmValue a b ω.1) + ω.2)) ∂m.noiseLaw

/-- **Price informativeness in the multiple-blockholder model.** In the Edmans–Manso model, let
the blockholders order $x_i(v)$ when firm value is $v$ and the market maker set the price $P(y)$
when the order flow is $y$, and let the actions be $a \ge 0$ and $b_1, \dots, b_I \ge 0$, with
$\tilde\eta \sim N(0, \sigma_\eta^2)$ and $\tilde\varepsilon \sim N(0, \sigma_\varepsilon^2)$
independent and firm value
$\tilde v = \varphi_a \log(1 + a) + \varphi_b \log(1 + \sum_i b_i) + \tilde\eta$. Price
informativeness is
$$E\left[\frac{d\tilde p}{d\tilde v}\right]
  = E\left[\frac{d}{dv} P\Bigl(\sum_i x_i(v) + \tilde\varepsilon\Bigr)\Big|_{v = \tilde v}\right],$$
with the derivative read as $0$ where it does not exist and the expectation read as $0$ when it
does not exist.

Edmans and Manso define price informativeness as $E[d\tilde p / d\tilde v]$, the expected change
in price for a given change in firm value.

Source: A. Edmans and G. Manso, *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the
authors' manuscript marked as forthcoming in the journal (the version read): Section 2.1. -/
def priceInformativeness (x : Fin m.I → ℝ → ℝ) (P : ℝ → ℝ) (a : ℝ≥0) (b : Fin m.I → ℝ≥0) :
    ℝ :=
  ∫ ω, deriv (fun v => P (∑ i, x i v + ω.2)) (m.firmValue a b ω.1) ∂m.noiseLaw

/-! ### The objectives -/

/-- **The manager's objective in the multiple-blockholder model.** In the Edmans–Manso model, let
the trading stage that follows the blockholders' public actions $b$ be given by orders
$x_i^b(v)$, when firm value is $v$, and a pricing rule $P^b(y)$, when the order flow is $y$;
neither depends on the manager's private action. With
$\tilde\eta \sim N(0, \sigma_\eta^2)$ and $\tilde\varepsilon \sim N(0, \sigma_\varepsilon^2)$
independent, firm value
$\tilde v = \varphi_a \log(1 + a) + \varphi_b \log(1 + \sum_i b_i) + \tilde\eta$ and price
$\tilde p = P^b(\sum_i x_i^b(\tilde v) + \tilde\varepsilon)$, the manager who takes the action
$a \ge 0$ obtains $\alpha E[\tilde p] - a$, with $E[\tilde p]$ read as $0$ when it does not
exist. When $\tilde p$ is integrable, this is the expected payoff $E[\alpha \tilde p - a]$.

Edmans and Manso write the manager's objective as $E[\alpha \tilde p - a]$ (their equation (10))
and evaluate it at the linear trading equilibrium.

Source: A. Edmans and G. Manso, *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the
authors' manuscript marked as forthcoming in the journal (the version read): Section 2 and
equation (10). -/
def managerObjective (x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ) (P : (Fin m.I → ℝ≥0) → ℝ → ℝ)
    (a : ℝ≥0) (b : Fin m.I → ℝ≥0) : ℝ :=
  m.α * ∫ ω, P b (∑ i, x b i (m.firmValue a b ω.1) + ω.2) ∂m.noiseLaw - a

/-- **A blockholder's objective in the multiple-blockholder model.** In the Edmans–Manso model,
let the trading stage that follows the blockholders' public actions $b$ be given by orders
$x_j^b(v)$, when firm value is $v$, and a pricing rule $P^b(y)$, when the order flow is $y$;
neither depends on the manager's private action. With
$\tilde\eta \sim N(0, \sigma_\eta^2)$ and $\tilde\varepsilon \sim N(0, \sigma_\varepsilon^2)$
independent, firm value
$\tilde v = \varphi_a \log(1 + a) + \varphi_b \log(1 + \sum_j b_j) + \tilde\eta$ and price
$\tilde p = P^b(\sum_j x_j^b(\tilde v) + \tilde\varepsilon)$, blockholder $i$ obtains her trading
profit plus the fundamental value of her $\beta / I$ shares less her cost,
$$E\bigl[x_i^b(\tilde v)(\tilde v - \tilde p)\bigr] + E\left[\frac{\beta}{I} \tilde v\right]
  - b_i,$$
with the expected trading profit read as $0$ when it does not exist. When the trading profit
$x_i^b(\tilde v)(\tilde v - \tilde p)$ is integrable, this is the expected payoff
$E[x_i^b(\tilde v)(\tilde v - \tilde p) + (\beta / I) \tilde v - b_i]$.

Edmans and Manso evaluate this objective at the linear trading equilibrium.

Source: A. Edmans and G. Manso, *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the
authors' manuscript marked as forthcoming in the journal (the version read): Section 2 and
equation (13). -/
def blockholderObjective (x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ)
    (P : (Fin m.I → ℝ≥0) → ℝ → ℝ) (a : ℝ≥0) (b : Fin m.I → ℝ≥0) (i : Fin m.I) : ℝ :=
  m.tradingProfit (x b) (P b) a b i + ∫ ω, m.β / m.I * m.firmValue a b ω.1 ∂m.noiseLaw - b i

/-! ### The trading stage with an affine pricing rule -/

variable {m}

theorem varη_coe : (m.varη : ℝ) = m.ση ^ 2 := rfl

theorem varε_coe : (m.varε : ℝ) = m.σε ^ 2 := rfl

theorem varε_ne_zero : m.varε ≠ 0 := by
  intro h
  have : (m.varε : ℝ) = 0 := by rw [h]; rfl
  rw [varε_coe] at this
  exact (pow_pos m.σε_pos 2).ne' this

theorem α_pos : 0 < m.α := by
  have h := m.one_lt_manager
  have hI : (0 : ℝ) < m.I := by exact_mod_cast m.one_le_I
  by_contra! hα
  have : m.φa * m.α * m.I / (m.I + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos m.φa_pos.le hα) hI.le)
      (by positivity)
  linarith

theorem β_pos : 0 < m.β := by
  have h := m.one_lt_blockholders
  have hI : (0 : ℝ) < m.I := by exact_mod_cast m.one_le_I
  by_contra! hβ
  have : m.φb * m.β / m.I ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos m.φb_pos.le hβ) hI.le
  linarith

theorem firmValue_eq (a : ℝ≥0) (b : Fin m.I → ℝ≥0) (η : ℝ) :
    m.firmValue a b η = m.firmValue a b 0 + η := by
  unfold firmValue
  ring

-- Against an affine pricing rule `P y = c + k y`, blockholder `i`'s expected profit from the
-- order `q` at the firm value `v` is `q (v - c - k (q + ∑_{j ≠ i} x j v))`.
theorem interimProfit_of_affine {x : Fin m.I → ℝ → ℝ} {P : ℝ → ℝ} {c k : ℝ}
    (hP : ∀ y, P y = c + k * y) (i : Fin m.I) (v q : ℝ) :
    m.interimProfit x P i v q = q * (v - c - k * (q + ((∑ j, x j v) - x i v))) := by
  have hsum : ∑ j, Function.update (fun j => x j v) i q j = q + ((∑ j, x j v) - x i v) := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => x j v)]
    ring
  have hint : Integrable (fun e : ℝ => e) (gaussianReal 0 m.varε) :=
    IsGaussian.integrable_id
  have hpt : ∀ e : ℝ, q * (v - P (∑ j, Function.update (fun j => x j v) i q j + e)) =
      q * (v - c - k * (q + ((∑ j, x j v) - x i v))) - q * k * e := fun e => by
    rw [hsum, hP]
    ring
  unfold interimProfit
  simp_rw [hpt]
  rw [integral_sub (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
    integral_id_gaussianReal]
  simp

private theorem quadratic_max {A k q₀ : ℝ} (h : ∀ q, q * (A - k * q) ≤ q₀ * (A - k * q₀)) :
    A = 2 * k * q₀ ∧ 0 ≤ k := by
  have h1 := h (q₀ + 1)
  have h2 := h (q₀ - 1)
  have hk : 0 ≤ k := by nlinarith
  refine ⟨?_, hk⟩
  by_contra hne
  have hD : A - 2 * k * q₀ ≠ 0 := sub_ne_zero.mpr hne
  have hkpos : 0 < k := by
    rcases hk.lt_or_eq with hk' | hk'
    · exact hk'
    · exfalso
      rw [← hk'] at h1 h2 hD
      apply hD
      nlinarith
  have hD2 : 0 < (A - 2 * k * q₀) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hD).symm
  have h3 := h (q₀ + (A - 2 * k * q₀) / (2 * k))
  have key : (q₀ + (A - 2 * k * q₀) / (2 * k)) * (A - k * (q₀ + (A - 2 * k * q₀) / (2 * k))) -
      q₀ * (A - k * q₀) = (A - 2 * k * q₀) ^ 2 / (4 * k) := by
    field_simp
    ring
  have : 0 < (A - 2 * k * q₀) ^ 2 / (4 * k) := by positivity
  linarith

-- If the pricing rule is affine, `P y = c + k y`, and every blockholder's order is optimal at
-- every firm value, then `k > 0` and every blockholder orders `(v - c) / (k (I + 1))` at `v`.
theorem orders_eq_of_interimProfit_le {x : Fin m.I → ℝ → ℝ} {P : ℝ → ℝ} {c k : ℝ}
    (hP : ∀ y, P y = c + k * y)
    (hopt : ∀ i v q, m.interimProfit x P i v q ≤ m.interimProfit x P i v (x i v)) :
    0 < k ∧ ∀ i v, x i v = (v - c) / (k * (m.I + 1)) := by
  have hfoc : ∀ i v, k * x i v + k * (∑ j, x j v) = v - c ∧ 0 ≤ k := by
    intro i v
    have h' : ∀ q, q * ((v - c - k * ((∑ j, x j v) - x i v)) - k * q) ≤
        x i v * ((v - c - k * ((∑ j, x j v) - x i v)) - k * x i v) := fun q => by
      have := hopt i v q
      rw [interimProfit_of_affine hP, interimProfit_of_affine hP] at this
      linarith
    obtain ⟨hA, hk⟩ := quadratic_max h'
    exact ⟨by linarith, hk⟩
  have hI : (1 : ℝ) ≤ m.I := by exact_mod_cast m.one_le_I
  have hk0 : 0 ≤ k := (hfoc ⟨0, m.one_le_I⟩ 0).2
  have hsum : ∀ v, k * (m.I + 1) * (∑ j, x j v) = m.I * (v - c) := by
    intro v
    have h := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin m.I))) =>
      (hfoc i v).1)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h
    linear_combination h
  have hkpos : 0 < k := by
    rcases hk0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hsum (c + 1)
      rw [← h] at this
      linarith
  refine ⟨hkpos, fun i v => ?_⟩
  have h1 := (hfoc i v).1
  have h2 := hsum v
  rw [eq_div_iff (by positivity)]
  linear_combination (m.I + 1) * h1 - h2

/-! ### The market maker's conditional expectation -/

-- The order flow `A + G η̃ + ε̃` takes any given value with probability zero.
private theorem noiseLaw_orderFlow_eq (A G t : ℝ) :
    m.noiseLaw {ω | A + G * ω.1 + ω.2 = t} = 0 := by
  have hms : MeasurableSet {ω : ℝ × ℝ | A + G * ω.1 + ω.2 = t} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hslice : ∀ η : ℝ, Prod.mk η ⁻¹' {ω : ℝ × ℝ | A + G * ω.1 + ω.2 = t} =
      {t - A - G * η} := fun η => by
    ext e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  have := nullSingletonClass_gaussianReal (μ := 0) m.varε_ne_zero
  unfold noiseLaw
  rw [Measure.prod_apply hms]
  simp_rw [hslice, measure_singleton]
  simp

-- Two affine functions of the order flow `A + G η̃ + ε̃` that agree almost surely have the same
-- coefficients.
private theorem coeff_eq_of_ae_eq {A G α₁ β₁ α₂ β₂ : ℝ}
    (h : ∀ᵐ ω ∂m.noiseLaw, α₁ + β₁ * (A + G * ω.1 + ω.2) = α₂ + β₂ * (A + G * ω.1 + ω.2)) :
    β₁ = β₂ ∧ α₁ = α₂ := by
  have hβ : β₁ = β₂ := by
    by_contra hne
    have hne' : β₁ - β₂ ≠ 0 := sub_ne_zero.mpr hne
    set S := {ω : ℝ × ℝ | A + G * ω.1 + ω.2 = (α₂ - α₁) / (β₁ - β₂)} with hS
    have h' : ∀ᵐ ω ∂m.noiseLaw, ω ∈ S := by
      filter_upwards [h] with ω hω
      rw [hS, Set.mem_ofPred_eq, eq_div_iff hne']
      linarith
    have h0 : m.noiseLaw S = 0 := noiseLaw_orderFlow_eq A G _
    have h1 : m.noiseLaw Sᶜ = 0 := ae_iff.mp h'
    have : m.noiseLaw Set.univ = 0 := by
      rw [← Set.union_compl_self S]
      exact measure_union_null h0 h1
    simp at this
  refine ⟨hβ, ?_⟩
  subst hβ
  obtain ⟨ω, hω⟩ := h.exists
  linarith

-- Gaussian conditioning in the model: if the orders add up to `C + G v` at every firm value `v`,
-- then, under the conjectures `ah` and `bh`, the expectation of firm value given the order flow
-- `ỹ` is `μ + G σ_η² / (G² σ_η² + σ_ε²) (ỹ - C - G μ)`, where `μ` is the conjectured mean of firm
-- value.
theorem condExp_firmValue (ah : ℝ≥0) (bh : Fin m.I → ℝ≥0) {x : Fin m.I → ℝ → ℝ} {C G : ℝ}
    (hx : ∀ v, ∑ i, x i v = C + G * v) :
    m.noiseLaw[fun ω => m.firmValue ah bh ω.1 |
        MeasurableSpace.comap (fun ω => ∑ i, x i (m.firmValue ah bh ω.1) + ω.2) inferInstance]
      =ᵐ[m.noiseLaw] fun ω => m.firmValue ah bh 0 + G * m.ση ^ 2 / (G ^ 2 * m.ση ^ 2 + m.σε ^ 2) *
        (∑ i, x i (m.firmValue ah bh ω.1) + ω.2 - C - G * m.firmValue ah bh 0) := by
  have hY : (fun ω : ℝ × ℝ => ∑ i, x i (m.firmValue ah bh ω.1) + ω.2) =
      fun ω => C + G * m.firmValue ah bh ω.1 + ω.2 := by
    funext ω
    rw [hx]
  have hVm : Measurable fun η : ℝ => m.firmValue ah bh η := by
    unfold firmValue
    fun_prop
  have hind : IndepFun (fun ω : ℝ × ℝ => m.firmValue ah bh ω.1) (fun ω : ℝ × ℝ => ω.2)
      m.noiseLaw := by
    unfold noiseLaw
    exact indepFun_prod (X := fun η => m.firmValue ah bh η) (Y := id) hVm measurable_id
  have hVl : m.noiseLaw.map (fun ω : ℝ × ℝ => m.firmValue ah bh ω.1) =
      gaussianReal (m.firmValue ah bh 0) m.varη := by
    have hfun : (fun ω : ℝ × ℝ => m.firmValue ah bh ω.1) =
        (fun η => m.firmValue ah bh 0 + η) ∘ Prod.fst := by
      funext ω
      rw [Function.comp_apply, firmValue_eq]
    rw [hfun, ← Measure.map_map (measurable_const_add _) measurable_fst]
    unfold noiseLaw
    rw [Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_add, zero_add]
  have hZl : m.noiseLaw.map (fun ω : ℝ × ℝ => ω.2) = gaussianReal 0 m.varε := by
    unfold noiseLaw
    rw [show (fun ω : ℝ × ℝ => ω.2) = Prod.snd from rfl, Measure.map_snd_prod, measure_univ,
      one_smul]
  have h := MetaMathlibExt.condExp_ae_eq_of_affine_add_gaussianReal
    (X := fun ω : ℝ × ℝ => m.firmValue ah bh ω.1) (Z := fun ω : ℝ × ℝ => ω.2)
    (hVm.comp measurable_fst) measurable_snd hind m.varε_ne_zero hVl hZl C G
  rw [hY]
  filter_upwards [h] with ω hω
  rw [hω, hx, varη_coe, varε_coe]

/-! ### Moments of the noise -/

private theorem integrable_fst_sq : Integrable (fun ω : ℝ × ℝ => ω.1 ^ 2) m.noiseLaw := by
  unfold noiseLaw
  exact ((memLp_id_gaussianReal 2).integrable_sq).comp_fst _

private theorem integrable_fst_mul_snd :
    Integrable (fun ω : ℝ × ℝ => ω.1 * ω.2) m.noiseLaw := by
  unfold noiseLaw
  exact Integrable.mul_prod (f := fun x : ℝ => x) (g := fun y : ℝ => y) IsGaussian.integrable_id
    IsGaussian.integrable_id

private theorem integral_fst_sq : ∫ ω, ω.1 ^ 2 ∂m.noiseLaw = m.ση ^ 2 := by
  unfold noiseLaw
  rw [integral_fun_fst (fun x : ℝ => x ^ 2), probReal_univ, one_smul]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := m.varη)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simp only [sub_zero] at h
  rw [h, varη_coe]

private theorem integral_fst_mul_snd : ∫ ω, ω.1 * ω.2 ∂m.noiseLaw = 0 := by
  unfold noiseLaw
  rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), integral_id_gaussianReal]
  simp

/-! ### The linear trading equilibrium -/

/-- **The linear trading equilibrium of the multiple-blockholder model.** In the Edmans–Manso
model with $I \ge 1$ blockholders, take conjectures $\hat a \ge 0$ and
$\hat b_1, \dots, \hat b_I \ge 0$ of the market maker and the blockholders about the first-stage
actions, and write
$\mu = \varphi_a \log(1 + \hat a) + \varphi_b \log(1 + \sum_i \hat b_i)$,
$$\lambda = \frac{\sqrt I}{I + 1} \frac{\sigma_\eta}{\sigma_\varepsilon}, \qquad
  \gamma = \frac{1}{\sqrt I} \frac{\sigma_\varepsilon}{\sigma_\eta}.$$
Then:

* the trading stage for these conjectures has exactly one linear equilibrium
  (`BlockholderModel.IsLinearTradingEquilibrium`), and it is symmetric: every blockholder orders
  $x_i(\tilde v) = \gamma (\tilde v - \mu)$ and the price is $\tilde p = \mu + \lambda \tilde y$;
* when the first-stage actions equal the conjectures, each blockholder's expected trading profit
  $E[x_i(\tilde v)(\tilde v - \tilde p)]$ in this equilibrium is
  $\sigma_\eta \sigma_\varepsilon / (\sqrt I (I + 1))$;
* whatever the first-stage actions, price informativeness $E[d\tilde p / d\tilde v]$ in this
  equilibrium is $I / (I + 1)$.

Source: A. Edmans and G. Manso, *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the
authors' manuscript marked as forthcoming in the journal (the version read): Propositions 1 and 2
(equations (2)–(6)) and their proofs in Appendix A. -/
theorem kyle_trading_equilibrium (ah : ℝ≥0) (bh : Fin m.I → ℝ≥0) :
    let μ := m.φa * Real.log (1 + ah) + m.φb * Real.log (1 + ∑ i, (bh i : ℝ))
    let lam := √(m.I : ℝ) / (m.I + 1) * (m.ση / m.σε)
    let γ := 1 / √(m.I : ℝ) * (m.σε / m.ση)
    (∀ x P, m.IsLinearTradingEquilibrium ah bh x P ↔
        (∀ i v, x i v = γ * (v - μ)) ∧ ∀ y, P y = μ + lam * y) ∧
      (∀ i, m.tradingProfit (fun _ v => γ * (v - μ)) (fun y => μ + lam * y) ah bh i =
        m.ση * m.σε / (√(m.I : ℝ) * (m.I + 1))) ∧
      ∀ (a : ℝ≥0) (b : Fin m.I → ℝ≥0),
        m.priceInformativeness (fun _ v => γ * (v - μ)) (fun y => μ + lam * y) a b =
          m.I / (m.I + 1) := by
  intro μ lam γ
  have hμ : m.firmValue ah bh 0 = μ := by
    simp only [firmValue, add_zero, μ]
  have hI : (1 : ℝ) ≤ m.I := by exact_mod_cast m.one_le_I
  have hIpos : (0 : ℝ) < m.I := by linarith
  have hsI : 0 < √(m.I : ℝ) := Real.sqrt_pos.mpr hIpos
  have hsI2 : √(m.I : ℝ) ^ 2 = m.I := Real.sq_sqrt hIpos.le
  have hση := m.ση_pos
  have hσε := m.σε_pos
  have hlam : 0 < lam := by positivity
  have hγ : 0 < γ := by positivity
  have hlg : lam * γ * (m.I + 1) = 1 := by
    simp only [lam, γ]
    field_simp
  have hg2 : m.I * γ ^ 2 * m.ση ^ 2 = m.σε ^ 2 := by
    simp only [γ]
    field_simp
    rw [hsI2]
  have hγdef : γ * √(m.I : ℝ) * m.ση = m.σε := by
    simp only [γ]
    field_simp
  have hlam2 : lam ^ 2 * ((m.I + 1) ^ 2 * m.σε ^ 2) = m.I * m.ση ^ 2 := by
    simp only [lam]
    field_simp
    rw [hsI2]
  clear_value μ lam γ
  have hsum : ∀ v, ∑ _i : Fin m.I, γ * (v - μ) = -(m.I * γ * μ) + m.I * γ * v := fun v => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- the profile is a linear equilibrium
  have hexist : m.IsLinearTradingEquilibrium ah bh (fun _ v => γ * (v - μ))
      (fun y => μ + lam * y) := by
    refine ⟨⟨fun _ => by fun_prop, by fun_prop, ?_, ?_⟩, fun _ => ⟨-(γ * μ), γ, fun v => by ring⟩,
      ⟨μ, lam, fun _ => rfl⟩⟩
    · intro i v q
      rw [interimProfit_of_affine (c := μ) (k := lam) (fun _ => rfl),
        interimProfit_of_affine (c := μ) (k := lam) (fun _ => rfl), hsum]
      have key : γ * (v - μ) * (v - μ - lam * (γ * (v - μ) + (-(m.I * γ * μ) + m.I * γ * v -
          γ * (v - μ)))) - q * (v - μ - lam * (q + (-(m.I * γ * μ) + m.I * γ * v -
          γ * (v - μ)))) = lam * (q - γ * (v - μ)) ^ 2 := by
        linear_combination (q * (v - μ) - γ * (v - μ) ^ 2) * hlg
      nlinarith [mul_nonneg hlam.le (sq_nonneg (q - γ * (v - μ)))]
    · have hce := m.condExp_firmValue ah bh hsum
      have hκ : m.I * γ * m.ση ^ 2 / ((m.I * γ) ^ 2 * m.ση ^ 2 + m.σε ^ 2) = lam := by
        rw [div_eq_iff (by positivity)]
        have hlam' : lam = 1 / (γ * (m.I + 1)) := by
          rw [eq_div_iff (by positivity)]
          linear_combination hlg
        rw [hlam']
        field_simp
        linear_combination hg2
      filter_upwards [hce] with ω hω
      rw [hω, hκ, hμ]
      ring
  refine ⟨fun x P => ⟨?_, ?_⟩, ?_, ?_⟩
  · -- uniqueness
    rintro ⟨⟨-, -, hopt, hprice⟩, -, c, k, hP⟩
    obtain ⟨hk, hx⟩ := orders_eq_of_interimProfit_le hP hopt
    set G : ℝ := m.I / (k * (m.I + 1)) with hG
    set C : ℝ := -(m.I * c / (k * (m.I + 1))) with hC
    set κ : ℝ := G * m.ση ^ 2 / (G ^ 2 * m.ση ^ 2 + m.σε ^ 2) with hκ
    have hxsum : ∀ v, ∑ i, x i v = C + G * v := fun v => by
      simp_rw [hx]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hG, hC]
      field_simp
      ring
    have hce := m.condExp_firmValue ah bh hxsum
    have hae : ∀ᵐ ω ∂m.noiseLaw, c + k * ((C + G * μ) + G * ω.1 + ω.2) =
        (μ - κ * (C + G * μ)) + κ * ((C + G * μ) + G * ω.1 + ω.2) := by
      filter_upwards [hprice.trans hce] with ω hω
      have hY : ∑ i, x i (m.firmValue ah bh ω.1) + ω.2 = (C + G * μ) + G * ω.1 + ω.2 := by
        rw [hxsum, firmValue_eq, hμ]
        ring
      rw [hY, hP, hμ] at hω
      linear_combination hω
    obtain ⟨hkκ, hcκ⟩ := coeff_eq_of_ae_eq hae
    have hk2 : k ^ 2 * ((m.I + 1) ^ 2 * m.σε ^ 2) = m.I * m.ση ^ 2 := by
      rw [hκ, hG] at hkκ
      field_simp at hkκ
      nlinarith [hkκ]
    have hkl : k = lam := by
      have h0 : (k - lam) * (k + lam) * ((m.I + 1) ^ 2 * m.σε ^ 2) = 0 := by
        linear_combination hk2 - hlam2
      have hpos : 0 < (k + lam) * ((m.I + 1) ^ 2 * m.σε ^ 2) := by positivity
      have := mul_eq_zero.mp (show (k - lam) * ((k + lam) * ((m.I + 1) ^ 2 * m.σε ^ 2)) = 0 by
        linear_combination h0)
      rcases this with h | h
      · linarith
      · exact absurd h hpos.ne'
    have hcμ : c = μ := by
      rw [← hkκ, hC, hG] at hcκ
      field_simp at hcκ
      nlinarith [hcκ]
    refine ⟨fun i v => ?_, fun y => by rw [hP, hcμ, hkl]⟩
    rw [hx, hcμ, hkl, div_eq_iff (by positivity)]
    linear_combination -(v - μ) * hlg
  · -- the profile is an equilibrium
    rintro ⟨hx, hP⟩
    have hx' : x = fun _ v => γ * (v - μ) := funext fun i => funext fun v => hx i v
    have hP' : P = fun y => μ + lam * y := funext hP
    rw [hx', hP']
    exact hexist
  · -- trading profit
    intro i
    unfold tradingProfit
    have hpt : ∀ ω : ℝ × ℝ, γ * (m.firmValue ah bh ω.1 - μ) * (m.firmValue ah bh ω.1 -
        (μ + lam * (∑ _j : Fin m.I, γ * (m.firmValue ah bh ω.1 - μ) + ω.2))) =
        γ * (1 - lam * m.I * γ) * ω.1 ^ 2 - γ * lam * (ω.1 * ω.2) := fun ω => by
      rw [hsum, firmValue_eq, hμ]
      ring
    simp_rw [hpt]
    rw [integral_sub (integrable_fst_sq.const_mul _) (integrable_fst_mul_snd.const_mul _),
      integral_const_mul, integral_const_mul, integral_fst_sq, integral_fst_mul_snd]
    rw [mul_zero, sub_zero, eq_div_iff (by positivity)]
    linear_combination (-(γ * m.ση ^ 2 * √(m.I : ℝ) * m.I)) * hlg + m.ση * hγdef
  · -- price informativeness
    intro a b
    unfold priceInformativeness
    have hd : ∀ e v : ℝ, deriv (fun v => μ + lam * (∑ _i : Fin m.I, γ * (v - μ) + e)) v =
        m.I / (m.I + 1) := by
      intro e v
      have hf : (fun v => μ + lam * (∑ _i : Fin m.I, γ * (v - μ) + e)) =
          fun v => (μ + lam * (e - m.I * γ * μ)) + lam * m.I * γ * v := by
        funext v
        rw [hsum]
        ring
      rw [hf]
      have h := ((hasDerivAt_id' v).const_mul (lam * m.I * γ)).const_add
        (μ + lam * (e - m.I * γ * μ))
      rw [h.deriv, mul_one, eq_div_iff (by positivity)]
      linear_combination m.I * hlg
    simp_rw [hd]
    simp

end BlockholderModel

end Domains.Economics.Finance
