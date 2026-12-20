/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bank runs and costly state verification

The Diamond–Dybvig bank-run theorem and the Townsend / Gale–Hellwig debt optimality theorem.
-/

set_option autoImplicit false

namespace WantedExt.Economics.FinancialIntermediationContractsWanted

open MeasureTheory

-- Diamond–Dybvig economy: return `R > 1`, discount `ρ ∈ (R⁻¹, 1]`, and a twice
-- differentiable, strictly increasing, strictly concave `u` on `(0, ∞)` with Inada conditions
-- and relative risk aversion `-c u''(c) / u'(c) > 1`.
private structure DDEconomy where
  u : ℝ → ℝ
  R : ℝ
  rho : ℝ
  one_lt_R : 1 < R
  inv_R_lt_rho : R⁻¹ < rho
  rho_le_one : rho ≤ 1
  hasDeriv : ∀ c, 0 < c → HasDerivAt u (deriv u c) c
  hasDeriv2 : ∀ c, 0 < c → HasDerivAt (deriv u) (deriv (deriv u) c) c
  cont2 : ContinuousOn (deriv (deriv u)) (Set.Ioi 0)
  strictMono : StrictMonoOn u (Set.Ioi 0)
  strictConcave : StrictConcaveOn ℝ (Set.Ioi 0) u
  inada_zero : Filter.Tendsto (deriv u) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  inada_top : Filter.Tendsto (deriv u) Filter.atTop (nhds 0)
  rra : ∀ c, 0 < c → deriv u c < -(c * deriv (deriv u) c)

-- `(c₁, c₂)` solves `u'(c₁) = ρ R u'(c₂)` and `t c₁ + (1 - t) c₂ / R = 1`.
private def IsOptimalPair (E : DDEconomy) (t c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ deriv E.u c1 = E.rho * E.R * deriv E.u c2 ∧
    t * c1 + (1 - t) * c2 / E.R = 1

-- Allocation `cTi`: consumption of type `i` at date `T`.
private structure DDAllocation where
  c11 : ℝ
  c21 : ℝ
  c12 : ℝ
  c22 : ℝ

-- Feasibility: nonnegative, `c11 > 0`, `c12 + c22 > 0`, and
-- `t c11 + (1 - t) c12 + (t c21 + (1 - t) c22) / R ≤ 1`.
private def IsFeasible (E : DDEconomy) (t : ℝ) (a : DDAllocation) : Prop :=
  0 < a.c11 ∧ 0 ≤ a.c21 ∧ 0 ≤ a.c12 ∧ 0 ≤ a.c22 ∧ 0 < a.c12 + a.c22 ∧
    t * a.c11 + (1 - t) * a.c12 + (t * a.c21 + (1 - t) * a.c22) / E.R ≤ 1

-- Ex ante welfare `t u(c11) + (1 - t) ρ u(c12 + c22)`.
private noncomputable def welfare (E : DDEconomy) (t : ℝ) (a : DDAllocation) : ℝ :=
  t * E.u a.c11 + (1 - t) * E.rho * E.u (a.c12 + a.c22)

-- Utility in `EReal`, with zero consumption worth `⊥`.
private noncomputable def utilE (E : DDEconomy) (c : ℝ) : EReal :=
  if 0 < c then (E.u c : EReal) else ⊥

-- Probability of being served at `T = 1` when the fraction `f` withdraws: `min 1 (1/(r₁ f))`.
private noncomputable def servedProb (r1 f : ℝ) : ℝ :=
  if r1 * f ≤ 1 then 1 else 1 / (r1 * f)

-- `V₂(f, r₁) = max (R (1 - r₁ f) / (1 - f)) 0` for `f < 1` and `V₂(1, r₁) = 0`.
private noncomputable def depositV2 (E : DDEconomy) (r1 f : ℝ) : ℝ :=
  if f < 1 then max (E.R * (1 - r1 * f) / (1 - f)) 0 else 0

-- Expected utility of withdrawing: payment `r₁` with probability `p`, nothing otherwise.
private noncomputable def withdrawEU (E : DDEconomy) (r1 p : ℝ) : EReal :=
  (p : EReal) * utilE E r1 + ((1 - p : ℝ) : EReal) * ⊥

-- Nash equilibrium of the withdrawal game in which fractions `a₁`, `a₂` of types 1, 2
-- withdraw, `f = t a₁ + (1 - t) a₂`, `prob f` is the probability of service and `v2 f` the
-- date-2 payment.
private def IsWithdrawalNE (E : DDEconomy) (t r1 : ℝ) (prob v2 : ℝ → ℝ) (a1 a2 : ℝ) : Prop :=
  (a1 < 1 → withdrawEU E r1 (prob (t * a1 + (1 - t) * a2)) ≤ ⊥) ∧
  (0 < a2 → (E.rho : EReal) * utilE E (v2 (t * a1 + (1 - t) * a2)) ≤
    (E.rho : EReal) * withdrawEU E r1 (prob (t * a1 + (1 - t) * a2))) ∧
  (a2 < 1 → (E.rho : EReal) * withdrawEU E r1 (prob (t * a1 + (1 - t) * a2)) ≤
    (E.rho : EReal) * utilE E (v2 (t * a1 + (1 - t) * a2)))

-- Payment probability under suspension of convertibility at `f̂`.
private noncomputable def suspProb (fhat f : ℝ) : ℝ := if f ≤ fhat then 1 else fhat / f

-- Date-2 payment under suspension at `f̂`: `R (1 - r₁ m) / (1 - m)`, `m = min f f̂`.
private noncomputable def suspV2 (E : DDEconomy) (r1 fhat f : ℝ) : ℝ :=
  E.R * (1 - r1 * min f fhat) / (1 - min f fhat)

-- Date-2 payment to a waiting depositor under deposit insurance paying `v1 f` at date 1: the
-- reinvested remainder `(1 - f v1 f) R / (1 - f)` for `f < 1`, and at `f = 1` the left limit
-- of the same payment.
private noncomputable def insuredWait (E : DDEconomy) (v1 : ℝ → ℝ) (f : ℝ) : ℝ :=
  if f < 1 then E.R * (1 - f * v1 f) / (1 - f) else
    Filter.limUnder (nhdsWithin 1 (Set.Iio 1)) (fun g => E.R * (1 - g * v1 g) / (1 - g))

-- Nash equilibrium of the insured withdrawal game: every withdrawer receives `v1 f`, every
-- waiter `insuredWait E v1 f`, with `f = t a₁ + (1 - t) a₂`.
private def IsInsuredNE (E : DDEconomy) (t : ℝ) (v1 : ℝ → ℝ) (a1 a2 : ℝ) : Prop :=
  (a1 < 1 → utilE E (v1 (t * a1 + (1 - t) * a2)) ≤ ⊥) ∧
  (0 < a2 → utilE E (insuredWait E v1 (t * a1 + (1 - t) * a2)) ≤
    utilE E (v1 (t * a1 + (1 - t) * a2))) ∧
  (a2 < 1 → utilE E (v1 (t * a1 + (1 - t) * a2)) ≤
    utilE E (insuredWait E v1 (t * a1 + (1 - t) * a2)))

/-- **Diamond–Dybvig bank runs and demand-deposit contracts.** Diamond and Dybvig (1983, the
sections and Propositions 1 and 2 named for each part under Source; not read; unverified) state that
a demand-deposit contract can provide optimal risk sharing but also admits a bank-run equilibrium,
that suspension of convertibility removes the run when the fraction of early consumers is known,
that no contract obeying sequential service attains optimal risk sharing when that fraction is
random, and that deposit insurance financed by an optimal tax attains it as the unique equilibrium.
The statement to prove here: let $R\gt 1$ and $R^{-1}\lt\rho\le 1$, and let
$u\colon\mathbb{R}\to\mathbb{R}$ be differentiable at every $c\gt 0$
with derivative $u'$ differentiable at every $c\gt 0$, $u''$ continuous on $(0,\infty)$, $u$
strictly increasing and strictly concave on $(0,\infty)$, $u'(c)\to\infty$ as $c\downarrow 0$,
$u'(c)\to 0$ as $c\to\infty$, and relative risk aversion above one, $u'(c)\lt -c\,u''(c)$ for every
$c\gt 0$. For $t\in(0,1)$, a pair $(c_1,c_2)$ is an optimal pair for $t$ if $c_1,c_2\gt 0$,
$u'(c_1)=\rho R\,u'(c_2)$ and $t c_1+(1-t)c_2/R=1$. An allocation is a quadruple
$(c^1_1,c^1_2,c^2_1,c^2_2)$, where $c^i_T$ is the consumption of type $i$ at date $T$; it is
feasible for $t$ if $c^1_1\gt 0$, $c^1_2,c^2_1,c^2_2\ge 0$, $c^2_1+c^2_2\gt 0$ and
$t c^1_1+(1-t)c^2_1+(t c^1_2+(1-t)c^2_2)/R\le 1$, and its welfare is
$t\,u(c^1_1)+(1-t)\rho\,u(c^2_1+c^2_2)$.

Utilities of payments are taken in the extended reals, with $\hat u(c)=u(c)$ for $c\gt 0$ and
$\hat u(c)=-\infty$ for $c\le 0$, and with $0\cdot(-\infty)=0$. A depositor who is paid $r_1$ at
date 1 with probability $p$ and nothing otherwise gets $w(r_1,p)=p\,\hat u(r_1)+(1-p)(-\infty)$.
Given a payment $r_1$, a service probability $q(f)$ and a date-2 payment $V(f)$ as functions of
the withdrawn fraction $f$, a profile in which the fractions $a_1,a_2\in[0,1]$ of types 1 and 2
withdraw at date 1 is a Nash equilibrium if, with $f=t a_1+(1-t)a_2$: $a_1\lt 1$ implies
$w(r_1,q(f))=-\infty$; $a_2\gt 0$ implies $\rho\,\hat u(V(f))\le\rho\,w(r_1,q(f))$; and $a_2\lt 1$
implies $\rho\,w(r_1,q(f))\le\rho\,\hat u(V(f))$. The demand-deposit contract serves with
probability $q(f)=1$ if $r_1 f\le 1$ and $q(f)=1/(r_1 f)$ otherwise, and pays at date 2
$V_2(f)=\max\{R(1-r_1f)/(1-f),0\}$ for $f\lt 1$ and $V_2(f)=0$ for $f\ge 1$. Suspension of
convertibility at $\hat f$ serves with probability $1$ if $f\le\hat f$ and $\hat f/f$ otherwise,
and pays at date 2 $S(f)=R(1-r_1m)/(1-m)$ with $m=\min\{f,\hat f\}$.

1. (Optimal risk sharing.) For every $t\in(0,1)$: an optimal pair for $t$ exists; a feasible
   allocation maximizes welfare among feasible allocations if and only if $c^1_2=0$, $c^2_1=0$
   and $(c^1_1,c^2_2)$ is an optimal pair for $t$; and every optimal pair satisfies
   $1\lt c_1\lt c_2\lt R$, $u(c_1)\le u(c_2)$ and
   $t\,u(1)+(1-t)\rho\,u(R)\lt t\,u(c_1)+(1-t)\rho\,u(c_2)$.
2. (Good equilibrium, bank run, suspension.) For every $t\in(0,1)$ and every optimal pair
   $(c_1,c_2)$ for $t$, with $r_1=c_1$: under the demand-deposit contract, the profile
   $(a_1,a_2)=(1,0)$ is a Nash equilibrium and $V_2(t)=c_2$; the profile $(1,1)$ is a Nash
   equilibrium, and, with $w_1=w(c_1,q(1))$, its ex ante utility satisfies
   $t\,w_1+(1-t)\rho\,w_1\lt t\,u(1)+(1-t)\rho\,u(R)$; and under suspension at $\hat f=t$,
   $c_1\le S(f)$ for every $f\in[0,1]$, $S(t)=c_2$, and a profile $(a_1,a_2)\in[0,1]^2$ is a Nash
   equilibrium if and only if $(a_1,a_2)=(1,0)$.
3. (Random withdrawals and deposit insurance.) Let $\mu$ be a probability measure on $\mathbb{R}$
   with $\mu((0,1))=1$ and $\mu(\{s\})\lt 1$ for every $s$, and let $c^{1*},c^{2*}$ be functions
   such that $(c^{1*}(t),c^{2*}(t))$ is an optimal pair for $t$ for every $t\in(0,1)$. Then, for
   all functions $p_1,p_2\colon\mathbb{R}\to\mathbb{R}$, it is not the case that for
   $\mu$-almost every $t$ both $p_1(x)=c^{1*}(t)$ for Lebesgue-almost every $x\in[0,t)$
   (the depositor's place in line) and $p_2(t)=c^{2*}(t)$. Moreover there are
   $r_1\in\mathbb{R}$ and a tax $\tau\colon\mathbb{R}\to\mathbb{R}$ such that, with date-1 payment
   $v_1(f)=r_1(1-\tau(f))$ and date-2 payment $v_2(f)=R(1-f\,v_1(f))/(1-f)$ for $f\lt 1$:
   $f\,v_1(f)\le 1$ for every $f\in[0,1]$; $v_2(g)$ has a limit $L$ as $g\uparrow 1$, and
   $v_2(1)$ is defined as $L$; $0\lt v_1(f)\lt v_2(f)$ for every $f\in[0,1]$; and for every
   $t\in(0,1)$, $v_1(t)=c^{1*}(t)$, $v_2(t)=c^{2*}(t)$, and a profile $(a_1,a_2)\in[0,1]^2$
   satisfies, with $f=t a_1+(1-t)a_2$, [$a_1\lt 1$ implies $\hat u(v_1(f))=-\infty$; $a_2\gt 0$
   implies $\hat u(v_2(f))\le\hat u(v_1(f))$; $a_2\lt 1$ implies
   $\hat u(v_1(f))\le\hat u(v_2(f))$] if and only if $(a_1,a_2)=(1,0)$.

Source: Douglas W. Diamond and Philip H. Dybvig, *Bank runs, deposit insurance, and
liquidity*, Journal of Political Economy 91(3):401–419, 1983, https://doi.org/10.1086/261155:
for part 1, the section *The Bank's Role in Providing Liquidity*; for part 2, the same section
(the demand-deposit contract, its good equilibrium and the bank run) and the section *Improving
on Demand Deposits: Suspension of Convertibility*; for part 3, Proposition 1 (in the subsection
*Optimal Contracts With Stochastic Withdrawals*) for the impossibility under random withdrawals
and Proposition 2 (in the section *Government Deposit Insurance*) for deposit insurance
(not read; unverified).
-/
public theorem_wanted diamondDybvig_bank_run_theorem (E : DDEconomy) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∃ c1 c2, IsOptimalPair E t c1 c2) ∧
      (∀ a, IsFeasible E t a →
        ((∀ b, IsFeasible E t b → welfare E t b ≤ welfare E t a) ↔
          a.c21 = 0 ∧ a.c12 = 0 ∧ IsOptimalPair E t a.c11 a.c22)) ∧
      ∀ c1 c2, IsOptimalPair E t c1 c2 → 1 < c1 ∧ c1 < c2 ∧ c2 < E.R ∧ E.u c1 ≤ E.u c2 ∧
        t * E.u 1 + (1 - t) * E.rho * E.u E.R < t * E.u c1 + (1 - t) * E.rho * E.u c2) ∧
    (∀ t c1 c2, t ∈ Set.Ioo 0 1 → IsOptimalPair E t c1 c2 →
      IsWithdrawalNE E t c1 (servedProb c1) (depositV2 E c1) 1 0 ∧ depositV2 E c1 t = c2 ∧
      IsWithdrawalNE E t c1 (servedProb c1) (depositV2 E c1) 1 1 ∧
      (t : EReal) * withdrawEU E c1 (servedProb c1 1) +
          ((1 - t : ℝ) : EReal) * ((E.rho : EReal) * withdrawEU E c1 (servedProb c1 1)) <
        ((t * E.u 1 + (1 - t) * E.rho * E.u E.R : ℝ) : EReal) ∧
      (∀ f ∈ Set.Icc (0 : ℝ) 1, c1 ≤ suspV2 E c1 t f) ∧ suspV2 E c1 t t = c2 ∧
      ∀ a1 ∈ Set.Icc (0 : ℝ) 1, ∀ a2 ∈ Set.Icc (0 : ℝ) 1,
        IsWithdrawalNE E t c1 (suspProb t) (suspV2 E c1 t) a1 a2 ↔ a1 = 1 ∧ a2 = 0) ∧
    ∀ (μ : Measure ℝ) (c1s c2s : ℝ → ℝ), IsProbabilityMeasure μ → μ (Set.Ioo 0 1) = 1 →
      (∀ x, μ {x} < 1) → (∀ t ∈ Set.Ioo (0 : ℝ) 1, IsOptimalPair E t (c1s t) (c2s t)) →
      (∀ pay1 pay2 : ℝ → ℝ, ¬ ∀ᵐ t ∂μ,
        (∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ico 0 t)), pay1 x = c1s t) ∧
          pay2 t = c2s t) ∧
      ∃ (r1 : ℝ) (τ : ℝ → ℝ),
        (∀ f ∈ Set.Icc (0 : ℝ) 1, f * (r1 * (1 - τ f)) ≤ 1) ∧
        (∃ L, Filter.Tendsto (fun g => E.R * (1 - g * (r1 * (1 - τ g))) / (1 - g))
          (nhdsWithin 1 (Set.Iio 1)) (nhds L) ∧
          insuredWait E (fun g => r1 * (1 - τ g)) 1 = L) ∧
        (∀ f ∈ Set.Icc (0 : ℝ) 1, 0 < r1 * (1 - τ f) ∧
          r1 * (1 - τ f) < insuredWait E (fun g => r1 * (1 - τ g)) f) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, r1 * (1 - τ t) = c1s t ∧
          insuredWait E (fun g => r1 * (1 - τ g)) t = c2s t ∧
          ∀ a1 ∈ Set.Icc (0 : ℝ) 1, ∀ a2 ∈ Set.Icc (0 : ℝ) 1,
            IsInsuredNE E t (fun g => r1 * (1 - τ g)) a1 a2 ↔ a1 = 1 ∧ a2 = 0

-- Costly state verification model: returns on `X = [x₀, x₁]` with law `ν = g · Lebesgue`,
-- `g` measurable and positive on `X`, verification cost `c > 0`, required return `K`, borrower
-- utility `u` strictly increasing and concave.
private structure CSVModel where
  xlo : ℝ
  xhi : ℝ
  c : ℝ
  K : ℝ
  lo_lt_hi : xlo < xhi
  c_pos : 0 < c
  g : ℝ → ENNReal
  g_meas : Measurable g
  g_pos : ∀ x ∈ Set.Icc xlo xhi, 0 < g x
  g_zero : ∀ x ∉ Set.Icc xlo xhi, g x = 0
  isProb : IsProbabilityMeasure ((volume : Measure ℝ).withDensity g)
  u : ℝ → ℝ
  u_mono : StrictMono u
  u_concave : ConcaveOn ℝ Set.univ u

-- Incentive compatibility of `(S, R)`: in no state `x` can the borrower gain by announcing an
-- unverified `x̂ ∉ S` whose payment `R x̂ ≤ x` is affordable.
private def IsIC (M : CSVModel) (S : Set ℝ) (Rp : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc M.xlo M.xhi, ∀ y ∈ Set.Icc M.xlo M.xhi \ S, Rp y ≤ x → Rp x ≤ Rp y

-- Admissible contract: measurable `S ⊆ X`, measurable integrable `R`, limited liability
-- `R x ≤ x`, incentive compatible, and `E[R(x) - c 1_S(x)] ≥ K`.
private def IsAdmissible (M : CSVModel) (S : Set ℝ) (Rp : ℝ → ℝ) : Prop :=
  MeasurableSet S ∧ S ⊆ Set.Icc M.xlo M.xhi ∧ Measurable Rp ∧
    Integrable Rp ((volume : Measure ℝ).withDensity M.g) ∧
    (∀ x ∈ Set.Icc M.xlo M.xhi, Rp x ≤ x) ∧ IsIC M S Rp ∧
    M.K ≤ ∫ x, (Rp x - S.indicator (fun _ => M.c) x) ∂((volume : Measure ℝ).withDensity M.g)

-- Optimal contract: admissible and maximizing `E[u(x - R(x))]` among admissible contracts.
private def IsOptimalContract (M : CSVModel) (S : Set ℝ) (Rp : ℝ → ℝ) : Prop :=
  IsAdmissible M S Rp ∧ ∀ S' Rp', IsAdmissible M S' Rp' →
    ∫ x, M.u (x - Rp' x) ∂((volume : Measure ℝ).withDensity M.g) ≤
      ∫ x, M.u (x - Rp x) ∂((volume : Measure ℝ).withDensity M.g)

-- Lender's expected net return from standard debt with face value `D`:
-- `E[min x D] - c P(x < D)` under the law `ν = M.g · Lebesgue` of the return.
private noncomputable def lenderNetReturn (M : CSVModel) (D : ℝ) : ℝ :=
  (∫ x, min x D ∂((volume : Measure ℝ).withDensity M.g)) -
    M.c * (((volume : Measure ℝ).withDensity M.g) (Set.Iio D)).toReal

/-- **Optimality of standard debt under costly state verification.** Townsend (1979, Section 2,
Lemma 2.1; not read; unverified) states that a contract is consistent, that is, incentive
compatible, if and only if its payment is a constant off the verification region and the payment
plus the verification cost is bounded by that constant on that region; Gale and Hellwig (1985,
Proposition 3; not read; unverified) state that every contract is weakly dominated by a standard
debt contract. The statement to prove here: let $\underline{x}\lt\overline{x}$ and
$X=[\underline{x},\overline{x}]$, and let the project return $x$ have the probability law $\nu$ with
Lebesgue density $f$, where $f$ is measurable, positive on $X$ and zero off $X$. Let $c\gt 0$ be the
verification cost, $K\in\mathbb{R}$ the lender's required expected return, and
$u\colon\mathbb{R}\to\mathbb{R}$ the borrower's utility, strictly increasing and concave. For a set
$S\subseteq\mathbb{R}$ and a function $R\colon\mathbb{R}\to\mathbb{R}$, the contract $(S,R)$ is
incentive compatible if, for every $x\in X$ and every $y\in X\setminus S$ with $R(y)\le x$, one has
$R(x)\le R(y)$. It is admissible if $S\subseteq X$ is measurable, $R$ is measurable and
$\nu$-integrable, $R(x)\le x$ for every $x\in X$ (limited liability), $(S,R)$ is incentive
compatible, and $\int\bigl(R(x)-c\,\mathbf{1}_S(x)\bigr)\,\nu(dx)\ge K$ (the lender's
participation). It is optimal if it is admissible and
$\int u(x-R'(x))\,\nu(dx)\le\int u(x-R(x))\,\nu(dx)$ for every admissible $(S',R')$.

1. For every $S\subseteq X$ with $X\setminus S$ nonempty and every $R$ with $R(x)\le x$ for all
   $x\in X$, the contract $(S,R)$ is incentive compatible if and only if there is a number $D$
   such that $R(x)=D$ for every $x\in X\setminus S$ and $R(x)\le D$ for every $x\in S$ with
   $x\ge D$.
2. Let $g(D)=\int\min(x,D)\,\nu(dx)-c\,\nu\bigl((-\infty,D)\bigr)$, the lender's expected net
   return $\mathbb{E}[\min(x,D)]-c\,P(x\lt D)$ from standard debt with face value $D$, and
   suppose the borrower is risk neutral, $u(y)=ay+b$ for some $a\gt 0$ and $b\in\mathbb{R}$.
   If $g(D)\lt K$ for every $D\in\mathbb{R}$, then no admissible contract exists. If some
   admissible contract exists, then there is a least face value $D^*$ meeting the participation
   constraint, that is, $g(D^*)\ge K$ and $D^*\le D$ for every $D\in\mathbb{R}$ with
   $g(D)\ge K$, and the standard debt contract with face value $D^*$, verification set
   $\{x\in X:x\lt D^*\}$ and repayment $R(x)=x$ for $x\lt D^*$ and $R(x)=D^*$ for $x\ge D^*$, is
   optimal.

Sources:
- Robert M. Townsend, *Optimal contracts and competitive markets with costly state
  verification*, Journal of Economic Theory 21(2):265–293, 1979,
  https://doi.org/10.1016/0022-0531(79)90031-0, Section 2, Lemma 2.1 (p. 270), for part 1
  (not read; unverified).
- Douglas Gale and Martin Hellwig, *Incentive-compatible debt contracts: the one-period
  problem*, The Review of Economic Studies 52(4):647–663, 1985,
  https://doi.org/10.2307/2297737, Proposition 3, for part 2 (not read; unverified).
-/
public theorem_wanted townsend_galeHellwig_debt (M : CSVModel) :
    (∀ (S : Set ℝ) (Rp : ℝ → ℝ), S ⊆ Set.Icc M.xlo M.xhi →
      (∃ x ∈ Set.Icc M.xlo M.xhi, x ∉ S) → (∀ x ∈ Set.Icc M.xlo M.xhi, Rp x ≤ x) →
      (IsIC M S Rp ↔ ∃ D : ℝ, (∀ x ∈ Set.Icc M.xlo M.xhi \ S, Rp x = D) ∧
        ∀ x ∈ S, D ≤ x → Rp x ≤ D)) ∧
    ((∃ a b : ℝ, 0 < a ∧ ∀ y, M.u y = a * y + b) →
      ((∀ D : ℝ, lenderNetReturn M D < M.K) → ¬ ∃ S Rp, IsAdmissible M S Rp) ∧
      ((∃ S Rp, IsAdmissible M S Rp) →
        ∃ D : ℝ, M.K ≤ lenderNetReturn M D ∧
          (∀ D' : ℝ, M.K ≤ lenderNetReturn M D' → D ≤ D') ∧
          IsOptimalContract M (Set.Icc M.xlo M.xhi ∩ Set.Iio D)
            (fun x => if x < D then x else D)))

end WantedExt.Economics.FinancialIntermediationContractsWanted
