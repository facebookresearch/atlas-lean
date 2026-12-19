/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Hotelling arbitrage under resource taxes

A competitive owner of a stock `S` of carbon in situ extracts at rate `R ≥ 0`, so that `Ṡ = -R`, at
the unit cost `g(S)`, sells at the consumer price `P(t)`, and discounts at the interest rate `i`
plus an expropriation hazard `π`. A cash flow tax multiplies the owner's cash flow by the factor
`θ*(t) = θ*(0) e^{θ̂* t}`, and a sales tax leaves the owner the fraction `θ` of the price. Along a
path that satisfies the stationarity system of the owner's problem, the price grows according to
the Hotelling arbitrage condition `i + π - θ̂* = Ṗ / (P - g(S)/θ)`. With an ad valorem tax at a
time-varying rate `τ`, if the producer price `P (1 - τ)` satisfies the arbitrage condition and the
absolute tax wedge `τ P` grows at the discount rate `i + π`, the tax rate grows at
`(i + π) g(S) / P`.

## Main definitions

* `ResourceTaxModel`: the owner's model, with its parameters and taxes.
* `ResourceTaxModel.IsAdmissible`, `ResourceTaxModel.IsOptimal`: extraction plans and optimal
  extraction plans, which solve the owner's problem.
* `ResourceTaxModel.hamiltonian`, `ResourceTaxModel.IsStationaryOn`,
  `ResourceTaxModel.IsTransversal`: the current-value Hamiltonian, the stationarity system and the
  transversality condition.

## Main results

* `ResourceTaxModel.hotelling_arbitrage`: the arbitrage condition along a path that satisfies the
  stationarity system, its three special cases and its two comparisons.
* `ResourceTaxModel.neutral_ad_valorem_growth`: the growth rate of the consumer price under an ad
  valorem tax, and the neutral growth rate of the tax.

The cash flow tax factor `ResourceTaxModel.cashFlowFactor`, the discount rate
`ResourceTaxModel.discountRate`, the discounted cash flow `ResourceTaxModel.discountedCashFlow`, the
present value `ResourceTaxModel.presentValue` and the identity
`ResourceTaxModel.discountedCashFlow_eq` (the discounted cash flow is the taxed cash flow discounted
at `i + π`) are helpers, with `--` comments.

## Implementation notes

* An extraction plan is a pair of an extraction path `R` and a stock path `S` on `[0, ∞)`, with
  `R ≥ 0`, `S(0) = S₀`, `S` differentiable with `Ṡ = -R` (from the right at `0`), and a discounted
  cash flow integrable on `(0, ∞)`, whose integral is the present value. The stock is not required
  to stay nonnegative.
* The source's stock stays between `0` and `S₀` on its feasible paths, while the page, and so the
  model, leave the stock unconstrained; the model therefore asks `g' < 0` at every stock.
* The source's bounds are `i + π > θ̂* > c` and `i + π > θ̂ > c` for a constant `c < 0`, where `θ̂`
  is the growth rate of its sales tax factor. For a constant `θ̂*` the lower bound `θ̂* > c` holds
  for every real `θ̂*`, and for a constant sales tax factor the second bound reads `i + π > 0`. The
  model keeps `θ̂* < i + π`, as the page does, and does not assume `i + π > 0`; the Hotelling
  theorem takes `i + π > 0` as a hypothesis of its last comparison, as the page does.
* The stationarity system is stated on a set of times; the arbitrage condition holds on every open
  set on which the system holds, `P` and `S` are differentiable and `θ P ≠ g(S)`, as the
  stationarity condition can then be differentiated.
* The ad valorem tax of the neutrality theorem is a separate time-varying rate `τ`, with producer
  price `P (1 - τ)`; growth rates `x̂ = ẋ / x` are written out as quotients.

## References

* H.-W. Sinn, "Public policies against global warming: a supply side approach", *International Tax
  and Public Finance* 15(4) (2008), 360–394, https://doi.org/10.1007/s10797-008-9082-z: Sections
  3.1, 3.3 and 5, and the Appendix; read in the publisher's version.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Domains.Economics.Resources

/-- **Resource owner's model under cash flow and sales taxes.** A competitive resource owner holds a
stock $S(t)$ of carbon in situ, with $S(0) = S_0$, and extracts at rate $R(t) \ge 0$, so that
$\dot S = -R$. Extraction costs $g(S)$ per unit, with $g$ differentiable and $g' < 0$, and the
extracted carbon sells at the consumer price $P(t)$, which the owner takes as given. The owner
discounts at the market interest rate $i$ plus a constant expropriation hazard $\pi \ge 0$. A cash
flow tax multiplies the owner's cash flow by the factor
$\theta^*(t) = \theta^*(0)\, e^{\hat\theta^* t}$, with $\theta^*(0) > 0$ and $\hat\theta^*$
constant, and a sales tax at rate $\tau$ on the
consumer price leaves the owner the fraction $\theta = 1 - \tau \in (0, 1]$ of the price. The
discount rate exceeds the growth rate of the cash flow tax factor: $i + \pi > \hat\theta^*$.

Source: introduced here, for the resource owner of H.-W. Sinn, "Public policies against global
warming: a supply side approach", *International Tax and Public Finance* 15(4) (2008), 360–394 (read
in the publisher's version), Section 3.1 (p. 366), Section 3.3 (p. 370), Section 5, (13) and (15)
(pp. 377–379), and the Appendix (pp. 389–390), which is stated there with a sales tax factor
$\theta(t)$ that may vary over time, under the bounds $i + \pi > \hat\theta^* > c$ and
$i + \pi > \hat\theta > c$ for a constant $c < 0$, where $\hat\theta$ is the growth rate of
$\theta(t)$, and with $g' < 0$ for the stock in situ, which stays between $0$ and $S_0$ on its
feasible paths. -/
structure ResourceTaxModel where
  /-- The initial stock in situ. -/
  S₀ : ℝ
  /-- The unit extraction cost as a function of the stock in situ. -/
  g : ℝ → ℝ
  /-- The consumer price at each time. -/
  P : ℝ → ℝ
  /-- The market interest rate. -/
  i : ℝ
  /-- The expropriation hazard. -/
  π : ℝ
  /-- The cash flow tax factor at time `0`. -/
  θstar₀ : ℝ
  /-- The growth rate of the cash flow tax factor. -/
  θhatStar : ℝ
  /-- The sales tax factor. -/
  θ : ℝ
  /-- The unit extraction cost is differentiable. -/
  differentiable_g : Differentiable ℝ g
  /-- The unit extraction cost decreases with the stock. -/
  deriv_g_neg : ∀ x, deriv g x < 0
  /-- The expropriation hazard is nonnegative. -/
  π_nonneg : 0 ≤ π
  /-- The cash flow tax factor is positive. -/
  θstar₀_pos : 0 < θstar₀
  /-- The sales tax factor is positive. -/
  θ_pos : 0 < θ
  /-- The sales tax factor is at most one. -/
  θ_le_one : θ ≤ 1
  /-- The discount rate exceeds the growth rate of the cash flow tax factor. -/
  θhatStar_lt : θhatStar < i + π

namespace ResourceTaxModel

variable (M : ResourceTaxModel)

-- The cash flow tax factor `θ*(t) = θ*(0) e^{θ̂* t}` at time `t`.
noncomputable def cashFlowFactor (t : ℝ) : ℝ := M.θstar₀ * Real.exp (M.θhatStar * t)

-- The discount rate `i + π - θ̂*` of the owner's problem.
def discountRate : ℝ := M.i + M.π - M.θhatStar

-- The discounted cash flow `θ*(0) (θ P(u) R(u) - g(S(u)) R(u)) e^{-(i + π - θ̂*) u}` of a plan.
noncomputable def discountedCashFlow (R S : ℝ → ℝ) (u : ℝ) : ℝ :=
  M.θstar₀ * (M.θ * M.P u * R u - M.g (S u) * R u) * Real.exp (-M.discountRate * u)

/-- **Extraction plan of the resource owner.** In the resource owner's model under cash flow and
sales taxes, the owner of a stock of carbon in situ with initial value $S_0$ faces the consumer
price path $P$, the unit extraction cost $g(S)$ at the stock $S$, the interest rate $i$, the
expropriation hazard $\pi$, a cash flow tax factor $\theta^*(t) = \theta^*(0)\, e^{\hat\theta^* t}$
and the sales tax factor $\theta$. An *extraction plan* is a pair of an extraction path $R$ and a
stock path $S$ with $R(t) \ge 0$ for $t \ge 0$, $S(0) = S_0$, and $\dot S = -R$ on $[0, \infty)$
(the stock being differentiable there, from the right at $0$), whose discounted cash flow
$$u \mapsto \theta^*(0)\bigl(\theta P(u) R(u) - g(S(u)) R(u)\bigr)\,
  e^{-(i + \pi - \hat\theta^*) u}$$
is integrable on $(0, \infty)$.

Source: introduced here, for the extraction paths of H.-W. Sinn, "Public policies against global
warming: a supply side approach", *International Tax and Public Finance* 15(4) (2008), 360–394 (read
in the publisher's version), Appendix, (A.1) (p. 389), which is stated there with $\dot S = -R$ and
$S(0) = S_0$ and no regularity class, a path that exhausts the stock in finite time being
infeasible (p. 390). -/
def IsAdmissible (R S : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 ≤ R t) ∧ S 0 = M.S₀ ∧ (∀ t, 0 ≤ t → HasDerivWithinAt S (-R t) (Ici 0) t) ∧
    IntegrableOn (M.discountedCashFlow R S) (Ioi 0)

-- The discounted cash flow is the taxed cash flow `θ*(u) (θ P(u) R(u) - g(S(u)) R(u))`,
-- discounted at `i + π`.
theorem discountedCashFlow_eq (R S : ℝ → ℝ) (u : ℝ) :
    M.discountedCashFlow R S u =
      M.cashFlowFactor u * (M.θ * M.P u * R u - M.g (S u) * R u) * Real.exp (-(M.i + M.π) * u) := by
  have h : Real.exp (-M.discountRate * u) =
      Real.exp (M.θhatStar * u) * Real.exp (-(M.i + M.π) * u) := by
    rw [← Real.exp_add, discountRate]
    ring_nf
  rw [discountedCashFlow, cashFlowFactor, h]
  ring

-- The present value of an extraction plan.
noncomputable def presentValue (R S : ℝ → ℝ) : ℝ := ∫ u in Ioi 0, M.discountedCashFlow R S u

/-- **Optimal extraction plan of the resource owner.** In the resource owner's model under cash
flow and sales taxes, the owner of a stock of carbon in situ with initial value $S_0$ faces the
consumer price path $P$, the unit extraction cost $g(S)$ at the stock $S$, the interest rate $i$,
the expropriation hazard $\pi$, a cash flow tax factor
$\theta^*(t) = \theta^*(0)\, e^{\hat\theta^* t}$ and the sales tax factor $\theta$. An extraction
plan $(R, S)$, of an extraction path $R$ and a stock path $S$, is *optimal*, solving the owner's
problem, if it maximizes the present value of the taxed cash flow,
$$\int_0^\infty \theta^*(0)\bigl(\theta P(u) R(u) - g(S(u)) R(u)\bigr)\,
  e^{-(i + \pi - \hat\theta^*) u}\, du,$$
among all extraction plans.

Source: introduced here, for the resource owner's problem of H.-W. Sinn, "Public policies against
global warming: a supply side approach", *International Tax and Public Finance* 15(4) (2008),
360–394 (read in the publisher's version), Appendix, (A.1) (p. 389), which is stated there with a
sales tax factor that may vary over time, over paths with $\dot S = -R$ and $S(0) = S_0$ and no
regularity class, a path that exhausts the stock in finite time being infeasible (p. 390). -/
def IsOptimal (R S : ℝ → ℝ) : Prop :=
  M.IsAdmissible R S ∧ ∀ R' S', M.IsAdmissible R' S' → M.presentValue R' S' ≤ M.presentValue R S

/-- **Current-value Hamiltonian of the resource owner.** In the resource owner's model under cash
flow and sales taxes, the owner faces the consumer price path $P$, the unit extraction cost $g(S)$
at the stock $S$, a cash flow tax factor with value $\theta^*(0)$ at time $0$ and the sales tax
factor $\theta$. The current-value Hamiltonian at time $t$, for extraction $R$, stock $S$ and
shadow price $\lambda$, is
$$H = \theta^*(0)\bigl(\theta P(t) R - g(S) R\bigr) - \lambda R.$$

Source: introduced here, for the current-value Hamiltonian (A.2) of H.-W. Sinn, "Public policies
against global warming: a supply side approach", *International Tax and Public Finance* 15(4)
(2008), 360–394 (read in the publisher's version), Appendix (p. 389), which is stated there with a
sales tax factor that may vary over time. -/
noncomputable def hamiltonian (t R S lam : ℝ) : ℝ :=
  M.θstar₀ * (M.θ * M.P t * R - M.g S * R) - lam * R

/-- **Stationarity system of the resource owner.** In the resource owner's model under cash flow and
sales taxes, the owner faces the consumer price path $P$, the unit extraction cost $g(S)$ at the
stock $S$, with derivative $g'$, the interest rate $i$, the expropriation hazard $\pi$, a cash flow
tax factor $\theta^*(t) = \theta^*(0)\, e^{\hat\theta^* t}$ and the sales tax factor $\theta$. A
path $(R, S, \lambda)$ of extraction, stock and shadow price satisfies the *stationarity system* on
a set $U$ of times if, at every $t \in U$, the stationarity condition and the canonical equation
hold:
$$\lambda = \theta^*(0)\bigl(\theta P - g(S)\bigr), \qquad
  \dot\lambda = (i + \pi - \hat\theta^*)\lambda + \theta^*(0)\, g'(S)\, R,$$
the shadow price being differentiable at $t$.

Source: introduced here, for the stationarity condition (A.3) and the canonical equation (A.4) of
H.-W. Sinn, "Public policies against global warming: a supply side approach", *International Tax
and Public Finance* 15(4) (2008), 360–394 (read in the publisher's version), Appendix (p. 389),
which are stated there with a sales tax factor that may vary over time, the canonical equation
written for the growth rate of the shadow price. -/
def IsStationaryOn (R S lam : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ t ∈ U, lam t = M.θstar₀ * (M.θ * M.P t - M.g (S t)) ∧
    HasDerivAt lam ((M.i + M.π - M.θhatStar) * lam t + M.θstar₀ * deriv M.g (S t) * R t) t

/-- **Transversality condition of the resource owner.** In the resource owner's model under cash
flow and sales taxes, the owner discounts at the interest rate $i$ plus the expropriation hazard
$\pi$ and faces a cash flow tax factor $\theta^*(t) = \theta^*(0)\, e^{\hat\theta^* t}$. A stock
path $S$ and a shadow price path $\lambda$ satisfy the *transversality condition* if
$$\lim_{t \to \infty} \theta^*(0)\, S(t)\, \lambda(t)\, e^{-(i + \pi - \hat\theta^*) t} = 0.$$

Source: H.-W. Sinn, "Public policies against global warming: a supply side approach",
*International Tax and Public Finance* 15(4) (2008), 360–394 (read in the publisher's version),
Appendix, (A.5) (p. 389), which is stated there as one of the necessary conditions for an optimum
of the owner's problem, in its model with a sales tax factor that may vary over time. -/
def IsTransversal (S lam : ℝ → ℝ) : Prop :=
  Tendsto (fun t => M.θstar₀ * S t * lam t * Real.exp (-(M.i + M.π - M.θhatStar) * t)) atTop
    (𝓝 0)

/-! ### Hotelling arbitrage -/

-- Along the stationarity system, `Ṗ = (i + π - θ̂*) (P - g(S)/θ)`.
private theorem deriv_P_eq {R S lam : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hsys : M.IsStationaryOn R S lam U) {t : ℝ} (ht : t ∈ U) (hP : DifferentiableAt ℝ M.P t)
    (hS : HasDerivAt S (-R t) t) :
    deriv M.P t = (M.i + M.π - M.θhatStar) * (M.P t - M.g (S t) / M.θ) := by
  obtain ⟨hlam, hlam'⟩ := hsys t ht
  have hev : (fun s => M.θstar₀ * (M.θ * M.P s - M.g (S s))) =ᶠ[𝓝 t] lam := by
    filter_upwards [hU.mem_nhds ht] with s hs using ((hsys s hs).1).symm
  have hg : HasDerivAt (fun s => M.g (S s)) (deriv M.g (S t) * (-R t)) t :=
    (M.differentiable_g (S t)).hasDerivAt.comp t hS
  have hd : HasDerivAt (fun s => M.θstar₀ * (M.θ * M.P s - M.g (S s)))
      (M.θstar₀ * (M.θ * deriv M.P t - deriv M.g (S t) * (-R t))) t :=
    (HasDerivAt.sub (hP.hasDerivAt.const_mul M.θ) hg).const_mul M.θstar₀
  have huniq := (hd.congr_of_eventuallyEq hev.symm).unique hlam'
  rw [hlam] at huniq
  have hθ := M.θ_pos
  have hθ0 := M.θstar₀_pos
  have hθP : M.θ * (M.P t - M.g (S t) / M.θ) = M.θ * M.P t - M.g (S t) := by
    field_simp
  have key : M.θstar₀ * M.θ * deriv M.P t =
      M.θstar₀ * M.θ * ((M.i + M.π - M.θhatStar) * (M.P t - M.g (S t) / M.θ)) := by
    rw [show M.θstar₀ * M.θ * ((M.i + M.π - M.θhatStar) * (M.P t - M.g (S t) / M.θ)) =
      M.θstar₀ * (M.i + M.π - M.θhatStar) * (M.θ * (M.P t - M.g (S t) / M.θ)) by ring, hθP]
    linear_combination huniq
  exact mul_left_cancel₀ (mul_pos hθ0 hθ).ne' key

/-- **Hotelling arbitrage conditions under resource taxes.** In the resource owner's model under
cash flow and sales taxes, the owner faces the consumer price path $P$, the unit extraction cost
$g(S)$ at the stock $S$, the interest rate $i$, the expropriation hazard $\pi$, a cash flow tax
factor $\theta^*(t) = \theta^*(0)\, e^{\hat\theta^* t}$ and the constant sales tax factor
$\theta \in (0, 1]$. Let a path $(R, S, \lambda)$ of extraction, stock and shadow price satisfy the
stationarity system on an open set $U$ of times, for instance an open interval, at every point of
which $P$ is differentiable, $S$ is differentiable with $\dot S = -R$, and $\theta P - g(S) \ne 0$.
Then at every $t \in U$:
$$i + \pi - \hat\theta^* = \frac{\dot P}{P - g(S)/\theta}.$$
Moreover, at every $t \in U$:
1. without a sales tax ($\theta = 1$), $i + \pi - \hat\theta^* = \dot P/(P - g(S))$;
2. with a cash flow tax at a constant rate ($\hat\theta^* = 0$),
   $i + \pi = \dot P/(P - g(S)/\theta)$;
3. with both ($\theta = 1$ and $\hat\theta^* = 0$), $i + \pi = \dot P/(P - g(S))$, the Hotelling
   rule with expropriation hazard, whatever the constant cash flow tax factor $\theta^*(0)$;
4. without a sales tax, if $\hat\theta^* < 0$ and $P - g(S) > 0$, then
   $\dot P > (i + \pi)(P - g(S))$;
5. with a cash flow tax at a constant rate, if $i + \pi > 0$, $g(S) > 0$ and $\theta < 1$, then
   $P - g(S)/\theta < P - g(S)$ and $\dot P < (i + \pi)(P - g(S))$.

Source: derived here, for (14) and (16) of H.-W. Sinn, "Public policies against global warming: a
supply side approach", *International Tax and Public Finance* 15(4) (2008), 360–394 (read in the
publisher's version), Section 5 (pp. 378–379), which are stated there for a constant sales tax and
for a changing cash flow tax respectively, and for the Hotelling rule with expropriation hazard (7)
of Section 3.3 (p. 370), which is stated there without taxes; its footnotes 19 (p. 370) and 23
(p. 378) say that these equations can also be derived from (A.3) and (A.4) of the Appendix
(p. 389). -/
theorem hotelling_arbitrage {R S lam : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hsys : M.IsStationaryOn R S lam U) (hP : ∀ t ∈ U, DifferentiableAt ℝ M.P t)
    (hS : ∀ t ∈ U, HasDerivAt S (-R t) t) (hne : ∀ t ∈ U, M.θ * M.P t - M.g (S t) ≠ 0) :
    (∀ t ∈ U, M.i + M.π - M.θhatStar = deriv M.P t / (M.P t - M.g (S t) / M.θ)) ∧
    (M.θ = 1 → ∀ t ∈ U, M.i + M.π - M.θhatStar = deriv M.P t / (M.P t - M.g (S t))) ∧
    (M.θhatStar = 0 → ∀ t ∈ U, M.i + M.π = deriv M.P t / (M.P t - M.g (S t) / M.θ)) ∧
    (M.θ = 1 → M.θhatStar = 0 → ∀ t ∈ U, M.i + M.π = deriv M.P t / (M.P t - M.g (S t))) ∧
    (M.θ = 1 → M.θhatStar < 0 → ∀ t ∈ U, 0 < M.P t - M.g (S t) →
      (M.i + M.π) * (M.P t - M.g (S t)) < deriv M.P t) ∧
    (M.θhatStar = 0 → 0 < M.i + M.π → M.θ < 1 → ∀ t ∈ U, 0 < M.g (S t) →
      M.P t - M.g (S t) / M.θ < M.P t - M.g (S t) ∧
        deriv M.P t < (M.i + M.π) * (M.P t - M.g (S t))) := by
  have hθ := M.θ_pos
  have hmain : ∀ t ∈ U, M.i + M.π - M.θhatStar = deriv M.P t / (M.P t - M.g (S t) / M.θ) := by
    intro t ht
    have hne' : M.P t - M.g (S t) / M.θ ≠ 0 := by
      intro h
      apply hne t ht
      field_simp at h
      linarith
    rw [M.deriv_P_eq hU hsys ht (hP t ht) (hS t ht), mul_div_cancel_right₀ _ hne']
  refine ⟨hmain, fun h1 t ht => ?_, fun h0 t ht => ?_, fun h1 h0 t ht => ?_,
    fun h1 hneg t ht hpos => ?_, fun h0 hr hθ1 t ht hg => ?_⟩
  · simpa [h1] using hmain t ht
  · simpa [h0] using hmain t ht
  · simpa [h0, h1] using hmain t ht
  · have hd := M.deriv_P_eq hU hsys ht (hP t ht) (hS t ht)
    rw [h1, div_one] at hd
    rw [hd]
    nlinarith
  · have hd := M.deriv_P_eq hU hsys ht (hP t ht) (hS t ht)
    rw [h0, sub_zero] at hd
    have hlt : M.g (S t) < M.g (S t) / M.θ := by
      rw [lt_div_iff₀ hθ]
      nlinarith
    refine ⟨by linarith, ?_⟩
    rw [hd]
    exact mul_lt_mul_of_pos_left (by linarith) hr

/-! ### The neutral growth rate of an ad valorem tax -/

/-- **The neutral growth rate of an ad valorem carbon tax.** In the resource owner's model under
cash flow and sales taxes, the owner faces the unit extraction cost $g(S)$ at the stock $S$, the
interest rate $i$ and the expropriation hazard $\pi$. Consider instead an ad valorem tax at the
rate $\tau(t) \in (0, 1)$ on the consumer price $P(t) > 0$, so that the producer price is
$p = P(1 - \tau)$, and let $P$ and $\tau$ be differentiable at a time $t$, with $p - g(S) \ne 0$
for the stock $S$ at that time. Write $\hat x = \dot x / x$ for growth rates.

1. If the producer price satisfies the arbitrage condition $i + \pi = \dot p/(p - g(S))$, then
   $\hat P = (i + \pi)\bigl(1 - g(S)/(P(1 - \tau))\bigr) + \dot\tau/(1 - \tau)$.
2. If in addition the absolute tax wedge $\tau P$ grows at the discount rate,
   $\hat\tau + \hat P = i + \pi$, then $\hat\tau = (i + \pi)\, g(S)/P$.

Source: H.-W. Sinn, "Public policies against global warming: a supply side approach",
*International Tax and Public Finance* 15(4) (2008), 360–394 (read in the publisher's version),
Section 5, (17) and (18) (pp. 379–380), and the Appendix, "Derivation of (18)", (A.11)–(A.17)
(p. 391), which are stated there at every time along the paths of extraction, stock and consumer
price that would prevail without the tax, which a neutral tax leaves unchanged. -/
theorem neutral_ad_valorem_growth {τ : ℝ → ℝ} {Sₜ t : ℝ} (hP : 0 < M.P t) (hτ : τ t ∈ Ioo 0 1)
    (hPd : DifferentiableAt ℝ M.P t) (hτd : DifferentiableAt ℝ τ t)
    (hne : M.P t * (1 - τ t) - M.g Sₜ ≠ 0)
    (harb : M.i + M.π = deriv (fun u => M.P u * (1 - τ u)) t / (M.P t * (1 - τ t) - M.g Sₜ)) :
    deriv M.P t / M.P t =
        (M.i + M.π) * (1 - M.g Sₜ / (M.P t * (1 - τ t))) + deriv τ t / (1 - τ t) ∧
      (deriv τ t / τ t + deriv M.P t / M.P t = M.i + M.π →
        deriv τ t / τ t = (M.i + M.π) * M.g Sₜ / M.P t) := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  have h1τ : (1 - τ t) ≠ 0 := by linarith
  have hd : deriv (fun u => M.P u * (1 - τ u)) t =
      deriv M.P t * (1 - τ t) + M.P t * (-deriv τ t) := by
    have h2 : HasDerivAt (fun u => 1 - τ u) (0 - deriv τ t) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hτd.hasDerivAt
    have h3 : HasDerivAt (fun u => M.P u * (1 - τ u))
        (deriv M.P t * (1 - τ t) + M.P t * (0 - deriv τ t)) t :=
      hPd.hasDerivAt.mul h2
    rw [h3.deriv]
    ring
  rw [hd, eq_div_iff hne] at harb
  have hP0 := hP.ne'
  have hpart1 : deriv M.P t / M.P t =
      (M.i + M.π) * (1 - M.g Sₜ / (M.P t * (1 - τ t))) + deriv τ t / (1 - τ t) := by
    field_simp
    linear_combination -harb
  refine ⟨hpart1, fun hw => ?_⟩
  rw [hpart1] at hw
  have hτne := hτ0.ne'
  field_simp at hw ⊢
  linear_combination hw

end ResourceTaxModel

end Domains.Economics.Resources
