/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Intergenerational wealth recursion with random returns

Households live for a period of length `T`, each followed by one child who inherits its wealth
net of an estate tax `b`. Generation `n` draws a rate of return `r_n ≥ ρ` and earnings `y_n`,
constant over its life; it has utility `c^{1-σ}/(1-σ)` for `σ > 1` and `log c` for `σ = 1`,
discount rate `ρ`, and bequest utility `χ w^{1-σ}/(1-σ)` for `σ > 1` and `χ log w` for `σ = 1`.
Following Benhabib, Bisin and Zhu, `wealthRecursion p Ω` collects:

* the effective intergenerational return `α(r)` and effective lifetime earnings `β(r, y)`, the
  coefficients of the recursion `w_{n+1} = α(r_n) w_n + β(r_n, y_n)` for initial wealth;
* the coefficients `σ_w(r, τ)` and `σ_y(r, τ)` of wealth `w_n(τ) = σ_w w_n + σ_y y_n` at age `τ`;
* the distribution function of wealth in the population, a uniform mixture over ages, when the
  measure is a probability, the draws are measurable and the age is uniform and independent of them;
* the i.i.d. case and its tail exponent.

## Main results

* `Domains.Economics.IntergenerationalWealth.wealthRecursion`: the definition.
* `Domains.Economics.IntergenerationalWealth.alpha_eq`: `α` is the closed form (5) of the source.
* `Domains.Economics.IntergenerationalWealth.alpha_pos`,
  `Domains.Economics.IntergenerationalWealth.beta_pos`,
  `Domains.Economics.IntergenerationalWealth.sigmaW_pos`: `α`, `β` (for positive earnings) and
  `σ_w` are positive.
* `Domains.Economics.IntergenerationalWealth.iIndepFun_alpha_beta`,
  `Domains.Economics.IntergenerationalWealth.identDistrib_alpha_beta` and
  `Domains.Economics.IntergenerationalWealth.indepFun_initialWealth`: in the i.i.d. case the
  pairs `(α_n, β_n)` are independent across generations and identically distributed and `w_n` is
  independent of `(r_n, y_n)`.

## Implementation notes

* The closed forms are those of the source's Appendix A with no growth of earnings within a life
  (`g = 0`, as in its main text). The source derives them from the household's problem; the
  optimization is not formalized here.
* `α` is written as on the planned page, with `∫_0^T e^{A(r) t} dt`; `alpha_eq` recovers the
  source's form (5).
* In the i.i.d. case the initial wealth `w_0` of the dynasty and the pairs `(r_n, y_n)` are
  mutually independent; the source leaves `w_0` implicit.
* The tail equation uses the Bochner integral against `P`, which is `0` when the integrand is
  not integrable, so its value can equal one only when the integrand is integrable. For
  probability `P` and measurable `R`, this integral is the expectation of `α(R)^μ` whenever
  that power is integrable, in particular at any root.

Helpers are undocumented, so that `wealthRecursion` is the one documented definition.

## References

* [J. Benhabib, A. Bisin and S. Zhu, *The distribution of wealth and fiscal policy in economies
  with finitely lived agents* (§§2–3 and Appendix A)][benhabib2011distribution].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace Domains.Economics.IntergenerationalWealth

-- The parameters of the household's problem: life length `T > 0`, relative risk aversion `σ ≥ 1`,
-- discount rate `ρ > 0`, bequest weight `χ > 0` and estate tax `b ∈ [0, 1)`.
@[nolint docBlame]
structure Params where
  /-- The length of a life. -/
  T : ℝ
  /-- The relative risk aversion of the utility of consumption and bequests. -/
  σ : ℝ
  /-- The discount rate. -/
  ρ : ℝ
  /-- The weight of the utility of bequests. -/
  χ : ℝ
  /-- The estate tax. -/
  b : ℝ
  T_pos : 0 < T
  one_le_σ : 1 ≤ σ
  ρ_pos : 0 < ρ
  χ_pos : 0 < χ
  b_nonneg : 0 ≤ b
  b_lt_one : b < 1

variable (p : Params)

-- `A(r) = r - (r - ρ)/σ`, the rate of return minus the growth rate `(r - ρ)/σ` of consumption.
@[nolint docBlame]
noncomputable def effA (r : ℝ) : ℝ := r - (r - p.ρ) / p.σ

-- `B(b) = χ^{1/σ} (1 - b)^{(1-σ)/σ}`.
@[nolint docBlame]
noncomputable def bequestB : ℝ := p.χ ^ (1 / p.σ) * (1 - p.b) ^ ((1 - p.σ) / p.σ)

-- `α(r) = e^{rT} / (χ^{-1/σ} (1 - b)^{-1/σ} ∫_0^T e^{A(r) t} dt + (1 - b)^{-1})`.
@[nolint docBlame]
noncomputable def alpha (r : ℝ) : ℝ :=
  exp (r * p.T) / (p.χ ^ (-(1 / p.σ)) * (1 - p.b) ^ (-(1 / p.σ)) *
    (∫ t in (0 : ℝ)..p.T, exp (effA p r * t)) + (1 - p.b)⁻¹)

-- The denominator `e^{A(r) T} + A(r) B(b) - 1` of the closed forms of the source.
@[nolint docBlame]
noncomputable def denom (r : ℝ) : ℝ := exp (effA p r * p.T) + effA p r * bequestB p - 1

-- `β(r, y) = (1 - b) y ((1 - e^{-rT})/r) e^{rT} A(r) B(b) / (e^{A(r) T} + A(r) B(b) - 1)`.
@[nolint docBlame]
noncomputable def beta (r y : ℝ) : ℝ :=
  (1 - p.b) * y * ((1 - exp (-(r * p.T))) / r) * exp (r * p.T) *
    (effA p r * bequestB p / denom p r)

-- `σ_w(r, τ) = e^{rτ} (e^{A(r)(T - τ)} + A(r) B(b) - 1) / (e^{A(r) T} + A(r) B(b) - 1)`.
@[nolint docBlame]
noncomputable def sigmaW (r τ : ℝ) : ℝ :=
  exp (r * τ) * ((exp (effA p r * (p.T - τ)) + effA p r * bequestB p - 1) / denom p r)

-- `σ_y(r, τ) = e^{rτ} ((1 - e^{-rT})/r)` times the difference of
-- `(e^{A(r)(T - τ)} + A(r) B(b) - 1) / (e^{A(r) T} + A(r) B(b) - 1)` and
-- `(e^{r(T - τ)} - 1) / (e^{rT} - 1)`.
@[nolint docBlame]
noncomputable def sigmaY (r τ : ℝ) : ℝ :=
  exp (r * τ) * ((1 - exp (-(r * p.T))) / r) *
    ((exp (effA p r * (p.T - τ)) + effA p r * bequestB p - 1) / denom p r -
      (exp (r * (p.T - τ)) - 1) / (exp (r * p.T) - 1))

-- The initial wealth `w_n` of generation `n` of a dynasty with initial wealth `w₀`, returns `r`
-- and earnings `y`.
@[nolint docBlame]
noncomputable def initialWealth (r y : ℕ → ℝ) (w₀ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | n + 1 => alpha p (r n) * initialWealth r y w₀ n + beta p (r n) (y n)

-- The σ-algebras of the i.i.d. case: that of `w₀` at `none`, that of `(r_n, y_n)` at `some n`.
@[nolint docBlame, instance_reducible]
def iidSigma {Ω : Type*} (w₀ : Ω → ℝ) (r y : ℕ → Ω → ℝ) : Option ℕ → MeasurableSpace Ω
  | none => MeasurableSpace.comap w₀ inferInstance
  | some n => MeasurableSpace.comap (fun ω => (r n ω, y n ω)) inferInstance

-- The notions of the intergenerational wealth recursion, on a sample space `Ω`.
@[nolint docBlame]
structure WealthNotions (Ω : Type*) [MeasurableSpace Ω] where
  /-- `A(r)`, as a function of the return `r`. -/
  A : ℝ → ℝ
  /-- `B(b)`. -/
  B : ℝ
  /-- The effective intergenerational return `α(r)`. -/
  α : ℝ → ℝ
  /-- Effective lifetime earnings `β(r, y)`. -/
  β : ℝ → ℝ → ℝ
  /-- The coefficient `σ_w(r, τ)` of initial wealth in wealth at age `τ`. -/
  σw : ℝ → ℝ → ℝ
  /-- The coefficient `σ_y(r, τ)` of earnings in wealth at age `τ`. -/
  σy : ℝ → ℝ → ℝ
  /-- Initial wealth `w_n` of generation `n`, from returns, earnings and `w_0`. -/
  initialWealth : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℕ → ℝ
  /-- Wealth at age `τ`, from the return, earnings, initial wealth and `τ`. -/
  wealthAtAge : ℝ → ℝ → ℝ → ℝ → ℝ
  /-- The distribution function of wealth in the population, from the measure and the random
  initial wealth, return and earnings of a generation. It is a CDF when the measure is a
  probability, the three are measurable, and the age is uniform and independent of them. -/
  populationWealthCDF : Measure Ω → (Ω → ℝ) → (Ω → ℝ) → (Ω → ℝ) → ℝ → ℝ
  /-- The i.i.d. case, for the measure, `w_0`, returns and earnings. -/
  IsIIDCase : Measure Ω → (Ω → ℝ) → (ℕ → Ω → ℝ) → (ℕ → Ω → ℝ) → Prop
  /-- `μ` is the tail exponent of the random return, under the measure. -/
  IsTailExponent : Measure Ω → (Ω → ℝ) → ℝ → Prop

/-- **Intergenerational wealth recursion with random returns.** Households live for a period of
length $T > 0$, each followed by one child who inherits its wealth. Generation $n$ draws a rate of
return $r_n \ge \rho$ on wealth and earnings $y_n$, constant over its life; it has momentary
utility $c^{1-\sigma}/(1 - \sigma)$ for $\sigma > 1$ and $\log c$ for $\sigma = 1$, discount rate
$\rho > 0$, bequest utility $\chi w^{1-\sigma}/(1 - \sigma)$ for $\sigma > 1$ and $\chi \log w$ for
$\sigma = 1$ of after-tax bequests $w$ with $\chi > 0$, and bequests are taxed at rate
$b \in [0, 1)$. For a sample space $\Omega$, `wealthRecursion p Ω` consists of:

* $A(r) = r - (r - \rho)/\sigma$ and $B(b) = \chi^{1/\sigma} (1 - b)^{(1-\sigma)/\sigma}$;
* the *effective intergenerational return*
  $$\alpha(r) = \frac{e^{rT}}{\chi^{-1/\sigma} (1 - b)^{-1/\sigma} \int_0^T e^{A(r) t}\, dt
  + (1 - b)^{-1}};$$
* the *effective lifetime earnings*
  $$\beta(r, y) = (1 - b)\, y\, \frac{1 - e^{-rT}}{r}\, e^{rT}\,
  \frac{A(r) B(b)}{e^{A(r) T} + A(r) B(b) - 1};$$
* the coefficients of wealth at age $\tau$,
  $$\sigma_w(r, \tau) = e^{r\tau}\, \frac{e^{A(r)(T - \tau)} + A(r) B(b) - 1}
  {e^{A(r) T} + A(r) B(b) - 1}, \qquad
  \sigma_y(r, \tau) = e^{r\tau}\, \frac{1 - e^{-rT}}{r} \Bigl(
  \frac{e^{A(r)(T - \tau)} + A(r) B(b) - 1}{e^{A(r) T} + A(r) B(b) - 1}
  - \frac{e^{r(T - \tau)} - 1}{e^{rT} - 1}\Bigr);$$
* the initial wealth $w_n$ of generation $n$ of a dynasty with initial wealth $w_0$, returns
  $(r_n)$ and earnings $(y_n)$, given by $w_{n+1} = \alpha(r_n) w_n + \beta(r_n, y_n)$;
* the wealth $w(\tau) = \sigma_w(r, \tau) w + \sigma_y(r, \tau) y$ at age $\tau$ of a household
  with return $r$, earnings $y$ and initial wealth $w$;
* for measurable random initial wealth $W$, return $R$ and earnings $Y$ of a generation under a
  probability measure $P$, the distribution function of the *wealth of the population*, the mixture
  over ages $\tau$ uniform on $[0, T]$ and independent of $(W, R, Y)$,
  $$F(w) = \frac1T \int_0^T P\{\sigma_w(R, \tau) W + \sigma_y(R, \tau) Y \le w\}\, d\tau;$$
  the formula is taken for every measure $P$, and it is $0$ for the zero measure;
* the *i.i.d. case* for random initial wealth $w_0$, returns $(r_n)$ and earnings $(y_n)$: these
  are measurable, $w_0$ and the pairs $(r_n, y_n)$ are mutually independent, the pairs are
  identically distributed, and returns are at least $\rho$;
* for a measure $P$ and a return $R$, the *tail exponent* $\mu$ is the unique positive
  solution of $\int \alpha(R(\omega))^\mu\,dP(\omega)=1$, a Bochner integral, which is $0$ when
  the integrand is not integrable. For a probability measure $P$ and measurable $R$, the
  integral is the expectation of $\alpha(R)^\mu$ whenever this power is integrable, in
  particular at any root.

Source: [J. Benhabib, A. Bisin and S. Zhu, *The distribution of wealth and fiscal policy in
economies with finitely lived agents* (§2, Assumption 1, pp. 128–129; §3, (1), pp. 129–130;
§3.1, after Theorem 1, p. 131; §3.2, p. 132; Appendix A, (4)–(6), p. 144)
][benhabib2011distribution], with $\alpha$ in the equivalent form of the source's proof of
Proposition 3, earnings that do not grow within a life ($g = 0$), and Markov returns and
earnings specialized to the i.i.d. case. The source derives the coefficients from the
household's optimal plan. -/
noncomputable def wealthRecursion (Ω : Type*) [MeasurableSpace Ω] : WealthNotions Ω where
  A := effA p
  B := bequestB p
  α := alpha p
  β := beta p
  σw := sigmaW p
  σy := sigmaY p
  initialWealth := initialWealth p
  wealthAtAge r y w τ := sigmaW p r τ * w + sigmaY p r τ * y
  populationWealthCDF P W R Y w :=
    1 / p.T * ∫ τ in (0 : ℝ)..p.T,
      (P {ω | sigmaW p (R ω) τ * W ω + sigmaY p (R ω) τ * Y ω ≤ w}).toReal
  IsIIDCase P w₀ r y :=
    Measurable w₀ ∧ (∀ n, Measurable (r n) ∧ Measurable (y n)) ∧ iIndep (iidSigma w₀ r y) P ∧
      (∀ n, IdentDistrib (fun ω => (r n ω, y n ω)) (fun ω => (r 0 ω, y 0 ω)) P P) ∧
      ∀ n ω, p.ρ ≤ r n ω
  IsTailExponent P R μ :=
    0 < μ ∧ ∫ ω, alpha p (R ω) ^ μ ∂P = 1 ∧
      ∀ μ', 0 < μ' → ∫ ω, alpha p (R ω) ^ μ' ∂P = 1 → μ' = μ

variable {p} {Ω : Type*} [MeasurableSpace Ω]

private theorem effA_pos {r : ℝ} (hr : p.ρ ≤ r) : 0 < effA p r := by
  have hσ : 0 < p.σ := lt_of_lt_of_le one_pos p.one_le_σ
  have hρ := p.ρ_pos
  have h : effA p r = r * (1 - 1 / p.σ) + p.ρ / p.σ := by
    unfold effA
    field_simp
    ring
  rw [h]
  have h1 : 0 ≤ 1 - 1 / p.σ := by
    rw [sub_nonneg, div_le_one hσ]
    exact p.one_le_σ
  have : 0 ≤ r * (1 - 1 / p.σ) := mul_nonneg (by linarith) h1
  have : 0 < p.ρ / p.σ := div_pos hρ hσ
  linarith

private theorem bequestB_pos : 0 < bequestB p := by
  have := p.χ_pos
  have : 0 < 1 - p.b := by linarith [p.b_lt_one]
  unfold bequestB
  positivity

private theorem denom_pos {r : ℝ} (hr : p.ρ ≤ r) : 0 < denom p r := by
  have hA := effA_pos hr
  have hB := bequestB_pos (p := p)
  have h1 : 1 ≤ exp (effA p r * p.T) := one_le_exp (mul_nonneg hA.le p.T_pos.le)
  have : 0 < effA p r * bequestB p := mul_pos hA hB
  unfold denom
  linarith

private theorem integral_exp_effA {r : ℝ} (hr : p.ρ ≤ r) :
    ∫ t in (0 : ℝ)..p.T, exp (effA p r * t) = (exp (effA p r * p.T) - 1) / effA p r := by
  have hA := (effA_pos hr).ne'
  rw [intervalIntegral.integral_comp_mul_left (fun t => exp t) hA, integral_exp, mul_zero,
    exp_zero, smul_eq_mul]
  field_simp

/-- **The closed form of the effective return.** For `r ≥ ρ`, the effective intergenerational
return is `α(r) = (1 - b) e^{rT} A(r) B(b) / (e^{A(r) T} + A(r) B(b) - 1)`.

Source: [J. Benhabib, A. Bisin and S. Zhu, *The distribution of wealth and fiscal policy in
economies with finitely lived agents* (Appendix A, (5), p. 144)][benhabib2011distribution]. -/
theorem alpha_eq (Ω : Type*) [MeasurableSpace Ω] {r : ℝ} (hr : p.ρ ≤ r) :
    (wealthRecursion p Ω).α r = (1 - p.b) * exp (r * p.T) *
      (effA p r * bequestB p / (exp (effA p r * p.T) + effA p r * bequestB p - 1)) := by
  change alpha p r = _
  have hA := effA_pos hr
  have hB := bequestB_pos (p := p)
  have hD := denom_pos hr
  have hb : 0 < 1 - p.b := by linarith [p.b_lt_one]
  have hσ : 0 < p.σ := lt_of_lt_of_le one_pos p.one_le_σ
  have hχ := p.χ_pos
  -- `χ^{-1/σ} (1 - b)^{-1/σ} = ((1 - b) B(b))⁻¹`
  have hcoef : p.χ ^ (-(1 / p.σ)) * (1 - p.b) ^ (-(1 / p.σ)) = ((1 - p.b) * bequestB p)⁻¹ := by
    have hsplit : (1 - p.b) * bequestB p = p.χ ^ (1 / p.σ) * (1 - p.b) ^ (1 / p.σ) := by
      unfold bequestB
      have : (1 - p.b) ^ (1 / p.σ) = (1 - p.b) * (1 - p.b) ^ ((1 - p.σ) / p.σ) := by
        have h1 : 1 + (1 - p.σ) / p.σ = 1 / p.σ := by field_simp; ring
        rw [← rpow_one_add' hb.le (by rw [h1]; positivity), h1]
      rw [this]
      ring
    rw [hsplit, rpow_neg hχ.le, rpow_neg hb.le, mul_inv]
  unfold alpha
  rw [hcoef, integral_exp_effA hr]
  have hD' : exp (effA p r * p.T) + effA p r * bequestB p - 1 = denom p r := rfl
  rw [hD']
  have hden : ((1 - p.b) * bequestB p)⁻¹ * ((exp (effA p r * p.T) - 1) / effA p r) +
      (1 - p.b)⁻¹ = denom p r / ((1 - p.b) * effA p r * bequestB p) := by
    unfold denom
    field_simp
    ring
  rw [hden]
  field_simp

/-- **The effective return is positive.** For `r ≥ ρ`, `α(r) > 0`.

Source: [J. Benhabib, A. Bisin and S. Zhu, *The distribution of wealth and fiscal policy in
economies with finitely lived agents* (§3, footnote 23, p. 130)][benhabib2011distribution]. -/
theorem alpha_pos (Ω : Type*) [MeasurableSpace Ω] {r : ℝ} (hr : p.ρ ≤ r) :
    0 < (wealthRecursion p Ω).α r := by
  rw [alpha_eq Ω hr]
  have hb : 0 < 1 - p.b := by linarith [p.b_lt_one]
  have := effA_pos hr
  have := bequestB_pos (p := p)
  have := denom_pos hr
  have hD : exp (effA p r * p.T) + effA p r * bequestB p - 1 = denom p r := rfl
  rw [hD]
  positivity

/-- **Effective lifetime earnings are positive.** For `r ≥ ρ` and earnings `y > 0`,
`β(r, y) > 0`.

Source: [J. Benhabib, A. Bisin and S. Zhu, *The distribution of wealth and fiscal policy in
economies with finitely lived agents* (§3.1, p. 130; Appendix A, (6), p. 144)
][benhabib2011distribution]. -/
theorem beta_pos (Ω : Type*) [MeasurableSpace Ω] {r y : ℝ} (hr : p.ρ ≤ r) (hy : 0 < y) :
    0 < (wealthRecursion p Ω).β r y := by
  change 0 < beta p r y
  have hb : 0 < 1 - p.b := by linarith [p.b_lt_one]
  have hr0 : 0 < r := lt_of_lt_of_le p.ρ_pos hr
  have := effA_pos hr
  have := bequestB_pos (p := p)
  have := denom_pos hr
  have he : 0 < 1 - exp (-(r * p.T)) := by
    have h := exp_lt_exp.mpr (show -(r * p.T) < 0 by nlinarith [mul_pos hr0 p.T_pos])
    rw [exp_zero] at h
    linarith
  unfold beta
  positivity

/-- **The coefficient of initial wealth is positive.** For `r ≥ ρ` and `τ ≤ T` (every age in
`[0, T]`), `σ_w(r, τ) > 0`.

Source: [J. Benhabib, A. Bisin and S. Zhu, *The distribution of wealth and fiscal policy in
economies with finitely lived agents* (Appendix A, (4), p. 144; Appendix B, proof of Theorem 2,
p. 150)][benhabib2011distribution]. -/
theorem sigmaW_pos (Ω : Type*) [MeasurableSpace Ω] {r τ : ℝ} (hr : p.ρ ≤ r) (hτ : τ ≤ p.T) :
    0 < (wealthRecursion p Ω).σw r τ := by
  change 0 < sigmaW p r τ
  have hA := effA_pos hr
  have hB := bequestB_pos (p := p)
  have := denom_pos hr
  have h1 : 1 ≤ exp (effA p r * (p.T - τ)) := one_le_exp (mul_nonneg hA.le (by linarith))
  have : 0 < exp (effA p r * (p.T - τ)) + effA p r * bequestB p - 1 := by
    have := mul_pos hA hB
    linarith
  unfold sigmaW
  positivity

private theorem measurable_alpha : Measurable (alpha p) := by
  have hint : Continuous fun r => ∫ t in (0 : ℝ)..p.T, exp (effA p r * t) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold effA
    fun_prop
  unfold alpha
  exact (continuous_exp.comp (continuous_id.mul continuous_const)).measurable.div
    ((continuous_const.mul hint).add continuous_const).measurable

private theorem measurable_beta : Measurable fun q : ℝ × ℝ => beta p q.1 q.2 := by
  unfold beta denom effA
  fun_prop

/-- **Effective pairs are independent across generations.** In the i.i.d. case the pairs
`(α(r_n), β(r_n, y_n))` are mutually independent. The two components of one pair need not be
independent of each other.

Source: [J. Benhabib, A. Bisin and S. Zhu, *The distribution of wealth and fiscal policy in
economies with finitely lived agents* (§3.1, footnote 24, p. 130)][benhabib2011distribution]. -/
theorem iIndepFun_alpha_beta {P : Measure Ω} {w₀ : Ω → ℝ} {r y : ℕ → Ω → ℝ}
    (h : (wealthRecursion p Ω).IsIIDCase P w₀ r y) :
    iIndepFun (fun n ω =>
      ((wealthRecursion p Ω).α (r n ω), (wealthRecursion p Ω).β (r n ω) (y n ω))) P := by
  obtain ⟨-, -, hind, -, -⟩ := h
  have hpairs : iIndepFun (fun n ω => (r n ω, y n ω)) P := by
    rw [iIndepFun_iff_iIndep]
    exact hind.precomp (Option.some_injective ℕ)
  exact hpairs.comp (fun _ q => (alpha p q.1, beta p q.1 q.2))
    (fun _ => (measurable_alpha.comp measurable_fst).prodMk measurable_beta)

/-- **Effective pairs are identically distributed across generations.** In the i.i.d. case the pairs
`(α(r_n), β(r_n, y_n))` have the law of `(α(r_0), β(r_0, y_0))`. The two components of one pair need
not have the same law.

Source: [J. Benhabib, A. Bisin and S. Zhu, *The distribution of wealth and fiscal policy in
economies with finitely lived agents* (§3.1, footnote 24, p. 130)][benhabib2011distribution]. -/
theorem identDistrib_alpha_beta {P : Measure Ω} {w₀ : Ω → ℝ} {r y : ℕ → Ω → ℝ}
    (h : (wealthRecursion p Ω).IsIIDCase P w₀ r y) (n : ℕ) :
    IdentDistrib
      (fun ω => ((wealthRecursion p Ω).α (r n ω), (wealthRecursion p Ω).β (r n ω) (y n ω)))
      (fun ω => ((wealthRecursion p Ω).α (r 0 ω), (wealthRecursion p Ω).β (r 0 ω) (y 0 ω))) P P :=
  (h.2.2.2.1 n).comp ((measurable_alpha.comp measurable_fst).prodMk measurable_beta)

/-- **Initial wealth is independent of the current draw.** In the i.i.d. case the initial wealth
`w_n` of generation `n` is independent of its return and earnings `(r_n, y_n)`.

Source: derived here; the source takes the stationary law of initial wealth and returns to be a
product measure in [J. Benhabib, A. Bisin and S. Zhu, *The distribution of wealth and fiscal
policy in economies with finitely lived agents* (§3.2, p. 132)][benhabib2011distribution]. -/
theorem indepFun_initialWealth {P : Measure Ω} {w₀ : Ω → ℝ} {r y : ℕ → Ω → ℝ}
    (h : (wealthRecursion p Ω).IsIIDCase P w₀ r y) (n : ℕ) :
    IndepFun (fun ω => (wealthRecursion p Ω).initialWealth (r · ω) (y · ω) (w₀ ω) n)
      (fun ω => (r n ω, y n ω)) P := by
  obtain ⟨hw₀, hry, hind, -, -⟩ := h
  set m := iidSigma w₀ r y
  have hle : ∀ i, m i ≤ ‹MeasurableSpace Ω› := by
    rintro (_ | k)
    · exact hw₀.comap_le
    · exact ((hry k).1.prodMk (hry k).2).comap_le
  -- the σ-algebra of `w₀` and the first `k` pairs
  let S : ℕ → Set (Option ℕ) := fun k => {i | ∀ j, i = some j → j < k}
  let M : ℕ → MeasurableSpace Ω := fun k => ⨆ i ∈ S k, m i
  have hmeas : ∀ k, Measurable[M k] fun ω => initialWealth p (r · ω) (y · ω) (w₀ ω) k := by
    intro k
    induction k with
    | zero =>
      have hle0 : m none ≤ M 0 := le_iSup₂ (f := fun i (_ : i ∈ S 0) => m i) none
        (fun j hj => absurd hj (Option.some_ne_none j).symm)
      exact Measurable.mono (comap_measurable w₀) hle0 le_rfl
    | succ k ih =>
      have hmono : M k ≤ M (k + 1) := iSup₂_mono' fun i hi =>
        ⟨i, fun j hj => Nat.lt_succ_of_lt (hi j hj), le_rfl⟩
      have hk : m (some k) ≤ M (k + 1) := le_iSup₂ (f := fun i (_ : i ∈ S (k + 1)) => m i)
        (some k) (fun j hj => by simp only [Option.some.injEq] at hj; omega)
      have hpair : Measurable[M (k + 1)] fun ω => (r k ω, y k ω) :=
        Measurable.mono (comap_measurable _) hk le_rfl
      have hw : Measurable[M (k + 1)] fun ω => initialWealth p (r · ω) (y · ω) (w₀ ω) k :=
        Measurable.mono ih hmono le_rfl
      have hF : Measurable fun q : ℝ × ℝ × ℝ => alpha p q.1 * q.2.2 + beta p q.1 q.2.1 :=
        ((measurable_alpha.comp measurable_fst).mul (measurable_snd.comp measurable_snd)).add
          (measurable_beta.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      have := hF.comp ((measurable_fst.comp hpair).prodMk ((measurable_snd.comp hpair).prodMk hw))
      exact this
  have hdisj : Disjoint (S n) {some n} := by
    rw [Set.disjoint_singleton_right]
    intro hn
    exact lt_irrefl n (hn n rfl)
  have hI := indep_iSup_of_disjoint hle hind hdisj
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
  · exact (hmeas n).comap_le
  · exact le_iSup₂ (f := fun i (_ : i ∈ ({some n} : Set (Option ℕ))) => m i) (some n) rfl

end Domains.Economics.IntergenerationalWealth
