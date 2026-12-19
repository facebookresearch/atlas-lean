/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# Directed search markets with several applications per worker

This file defines the data of a labor market with directed search in which each worker sends
several applications, and the conditions under which such data form a directed search market: the
populations of workers and firms, the posted wages, the workers' common application strategy,
the queues and Poisson arrivals at the posted wages, the firms' uniform choice of an applicant,
the workers' choice of a highest offered wage, and the resulting payoffs.

## Main definitions

* `DirectedSearchMarket`: the type of the directed search markets with a given worker mass and
  number of applications per worker.

## Implementation notes

The declarations use the namespace `WantedExt.Economics.DirectedSearchMarketWanted`, so their full
names are unchanged. The auxiliary declarations have no docstrings: the docstring of
`DirectedSearchMarket` describes them.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace WantedExt.Economics.DirectedSearchMarketWanted

abbrev ApplicationProfile (N : ℕ) := (Fin N → unitInterval) × Fin N

structure MarketData (N : ℕ) where
  workers : Measure ℝ
  firms : Measure ℝ
  wage : ℝ → unitInterval
  strategy : (ℝ → unitInterval) → ProbabilityMeasure (Fin N → ℝ)
  queue : unitInterval → ℝ≥0
  arrivals : unitInterval → ProbabilityMeasure ℕ
  selection : (n : ℕ) → Measure (Fin n)
  q : unitInterval → unitInterval
  p : unitInterval → unitInterval
  offers : (Fin N → unitInterval) → ProbabilityMeasure (Fin N → Bool)
  acceptance : (Fin N → unitInterval) → (Fin N → Bool) → Measure (Fin N)
  applicantProfile : unitInterval → ProbabilityMeasure (ApplicationProfile N)
  chosenApplicant : unitInterval → ProbabilityMeasure (ApplicationProfile N × (Fin N → Bool))
  output : ℝ
  workerPayoff : unitInterval → ℝ
  firmPayoff : unitInterval → ℝ
  utility : (Fin N → unitInterval) → ℝ
  psi : unitInterval → unitInterval
  profit : unitInterval → ℝ

def postedWages (N : ℕ) (M : MarketData N) : Set unitInterval :=
  (M.firms.map M.wage).support

def bestOffers (N : ℕ) (a : Fin N → unitInterval) (o : Fin N → Bool) : Set (Fin N) :=
  {k | o k = true ∧ ∀ l, o l = true → a l ≤ a k}

def acceptedPayoff (N : ℕ) (M : MarketData N)
    (a : Fin N → unitInterval) (o : Fin N → Bool) : ℝ :=
  ∫ k, M.workerPayoff (a k) ∂M.acceptance a o

def otherOfferLaw (N : ℕ) (M : MarketData N) (t : ApplicationProfile N) :
    Measure (Fin N → Bool) :=
  Measure.pi (fun k => bernoulliMeasure true false
    (if k = t.2 then 1 else M.p (t.1 k)))

structure IsDirectedSearchMarket (b : ℝ) (N : ℕ) (M : MarketData N) : Prop where
  worker_population : M.workers = volume.restrict (Icc 0 b)
  firm_population : M.firms = volume.restrict (Icc (0 : ℝ) 1)
  measurable_wages : Measurable M.wage
  applications_to_firms : ∀ σ : ℝ → unitInterval,
    ∀ᵐ a ∂(M.strategy σ : Measure (Fin N → ℝ)),
      (∀ k, a k ∈ Icc (0 : ℝ) 1) ∧ Function.Injective a
  anonymous_strategy : ∀ (σ : ℝ → unitInterval) (e : ℝ ≃ ℝ),
    Measurable σ → Measurable e → Measurable e.symm →
    MeasurePreserving e M.firms M.firms →
    (M.strategy (σ ∘ e.symm) : Measure (Fin N → ℝ)) =
      (M.strategy σ : Measure (Fin N → ℝ)).map (fun a k => e (a k))
  wage_portfolio_response : ∀ (σ τ : ℝ → unitInterval),
    Measurable σ → Measurable τ → M.firms.map σ = M.firms.map τ →
    (M.strategy σ : Measure (Fin N → ℝ)).map (fun a k => σ (a k)) =
      (M.strategy τ : Measure (Fin N → ℝ)).map (fun a k => τ (a k))
  integrable_queues : Integrable (fun f => (M.queue (M.wage f) : ℝ)) M.firms
  application_flow : ∀ s : Set ℝ, MeasurableSet s →
    (∫ f in s, (M.queue (M.wage f) : ℝ) ∂M.firms) =
      b * ∫ a, (∑ k : Fin N, s.indicator (fun _ => (1 : ℝ)) (a k))
        ∂(M.strategy M.wage : Measure (Fin N → ℝ))
  measurable_profiles : ∀ s : Set (ApplicationProfile N), MeasurableSet s →
    Measurable (fun w => (M.applicantProfile w : Measure (ApplicationProfile N)) s)
  marked_application_flow : ∀ s : Set (ℝ × ApplicationProfile N), MeasurableSet s →
    b * (∫ a, (∑ k : Fin N,
      s.indicator (fun _ => (1 : ℝ)) (a k, (fun l => M.wage (a l)), k))
        ∂(M.strategy M.wage : Measure (Fin N → ℝ))) =
      ∫ f, (M.queue (M.wage f) : ℝ) *
        (∫ t, s.indicator (fun _ => (1 : ℝ)) (f, t)
          ∂(M.applicantProfile (M.wage f) : Measure (ApplicationProfile N))) ∂M.firms
  poisson_arrivals : ∀ w ∈ postedWages N M,
    HasLaw id (poissonMeasure (M.queue w)) (M.arrivals w : Measure ℕ)
  uniform_selection : ∀ n, M.selection n = uniformOn (univ : Set (Fin n))
  applicant_probability : ∀ w ∈ postedWages N M,
    (M.q w : ℝ) = (M.arrivals w : Measure ℕ).real {n | 0 < n}
  applicant_formula : ∀ w ∈ postedWages N M,
    (M.q w : ℝ) = 1 - Real.exp (-(M.queue w : ℝ))
  tagged_offer_probability : ∀ w ∈ postedWages N M,
    (M.p w : ℝ) = ∫ n : ℕ, (M.selection (n + 1)).real {(0 : Fin (n + 1))}
      ∂(M.arrivals w : Measure ℕ)
  offer_formula : ∀ w ∈ postedWages N M,
    (M.p w : ℝ) = if M.queue w = 0 then 1
      else (1 - Real.exp (-(M.queue w : ℝ))) / (M.queue w : ℝ)
  offer_laws : ∀ a : Fin N → unitInterval, (∀ k, a k ∈ postedWages N M) →
    ∀ k, HasLaw (fun o => o k) (bernoulliMeasure true false (M.p (a k)))
      (M.offers a : Measure (Fin N → Bool))
  independent_offers : ∀ a : Fin N → unitInterval, (∀ k, a k ∈ postedWages N M) →
    iIndepFun (fun k (o : Fin N → Bool) => o k) (M.offers a : Measure (Fin N → Bool))
  highest_wage_acceptance : ∀ a o, M.acceptance a o = uniformOn (bestOffers N a o)
  match_output : M.output = 1
  worker_payoff : ∀ w, M.workerPayoff w = (w : ℝ)
  firm_payoff : ∀ w, M.firmPayoff w = 1 - (w : ℝ)
  expected_utility : ∀ a : Fin N → unitInterval, (∀ k, a k ∈ postedWages N M) →
    M.utility a = ∫ o, acceptedPayoff N M a o ∂(M.offers a : Measure (Fin N → Bool))
  ordered_utility_formula : ∀ a : Fin N → unitInterval,
    (∀ k, a k ∈ postedWages N M) → Monotone a →
    M.utility a = ∑ k : Fin N, (M.p (a k) : ℝ) * (a k : ℝ) *
      ∏ l ∈ Finset.univ.filter (fun l : Fin N => k < l), (1 - (M.p (a l) : ℝ))
  applicant_profile_support : ∀ w ∈ postedWages N M,
    ∀ᵐ t ∂(M.applicantProfile w : Measure (ApplicationProfile N)),
      t.1 t.2 = w ∧ ∀ k, t.1 k ∈ postedWages N M
  chosen_applicant_law : ∀ w ∈ postedWages N M,
    ∀ s : Set (ApplicationProfile N × (Fin N → Bool)), MeasurableSet s →
      (M.chosenApplicant w : Measure (ApplicationProfile N × (Fin N → Bool))).real s =
        ∫ t, (otherOfferLaw N M t).real {o | (t, o) ∈ s}
          ∂(M.applicantProfile w : Measure (ApplicationProfile N))
  rejection_probability : ∀ w ∈ postedWages N M,
    (M.psi w : ℝ) = ∫ t, (M.acceptance t.1.1 t.2).real {k | k ≠ t.1.2}
      ∂(M.chosenApplicant w : Measure (ApplicationProfile N × (Fin N → Bool)))
  profit_formula : ∀ w ∈ postedWages N M,
    M.profit w = (M.q w : ℝ) * (1 - (M.psi w : ℝ)) * (1 - (w : ℝ))

-- The docstring of `DirectedSearchMarket` describes these declarations.
attribute [nolint docBlame] ApplicationProfile MarketData MarketData.workers MarketData.firms
  MarketData.wage MarketData.strategy MarketData.queue MarketData.arrivals MarketData.selection
  MarketData.q MarketData.p MarketData.offers MarketData.acceptance MarketData.applicantProfile
  MarketData.chosenApplicant MarketData.output MarketData.workerPayoff MarketData.firmPayoff
  MarketData.utility MarketData.psi MarketData.profit postedWages bestOffers acceptedPayoff
  otherOfferLaw IsDirectedSearchMarket

/-- **Directed search market with several applications per worker.**

Let $b>0$ be the worker mass and let $N\ge 1$ be the number of applications per worker.
Workers and one-vacancy firms have Lebesgue measure on $[0,b]$ and $[0,1]$, respectively.
Firms post a measurable wage profile with values in $[0,1]$. Let $F$ be the resulting wage
distribution and $W$ its support. After observing the postings, each worker uses the same
mixed strategy to apply to $N$ distinct firms; those firms may post equal wages. The law of
the application wages depends only on $F$. Relabelling firms by a measurable, measure-preserving
bijection with measurable inverse relabels the applications in the same way.

For a wage $w$, let $\lambda(w)$ be its nonnegative queue length. The queue is integrable
over firms. For every measurable set of firms, its integrated queue equals $b$ times the
expected number of one worker's applications to that set. Mark each application by the
worker's entire wage portfolio and the index of that application. The law of this marked
profile varies measurably with the firm's wage. Weighting that law by the firm's queue
and integrating over firms gives the incoming marked application flow, on every measurable
set of firm–mark pairs. At $w\in W$ the tagged wage is $w$ and all portfolio wages lie in $W$
almost surely under this law.

For $w\in W$, arrivals are Poisson with mean $\lambda(w)$. A firm receiving applications
offers its vacancy to one uniformly chosen applicant; it makes no offer if there are none.
The probability of receiving any application is $q(w)=1-e^{-\lambda(w)}$. A tagged applicant
faces a Poisson number of other applicants with that mean. Its offer probability is
$p(w)=(1-e^{-\lambda(w)})/\lambda(w)$ for $\lambda(w)>0$, and $p(w)=1$ for $\lambda(w)=0$.

For a portfolio of wages in $W$, offers are independent Bernoulli draws with their respective
probabilities. The worker accepts a highest offered wage, uniformly among ties; no offer
means no acceptance. A match produces one unit: the worker gets the wage and the firm gets
the remainder. A worker's expected utility is the expected accepted wage, zero without an
offer. For ordered wages $w_1\le\cdots\le w_N$ it is

$$U(w_1,\ldots,w_N)=\sum_{k=1}^N p(w_k)w_k\prod_{l>k}(1-p(w_l)).$$

For a firm at $w\in W$, draw the marked profile from its applicant-profile law, force the
tagged offer and draw the other offers independently at their portfolio wages. Let $\psi(w)$
be the probability under this law that the worker accepts a different offer. The firm's
expected profit is $q(w)(1-\psi(w))(1-w)$. These conditions define the market data; they
do not impose equilibrium, an off-support deviation rule or an existence assertion.

Source: M. Galenianos and P. Kircher, "Directed search with multiple job applications",
Journal of Economic Theory 144(2), 445–471 (2009),
https://doi.org/10.1016/j.jet.2008.06.007; accepted manuscript,
https://researchonline.lse.ac.uk/id/eprint/29702/, Section 2, equations (1)–(4).
The noise-firm construction and the equilibrium notion of Definition 2.1 are outside this
definition's scope. -/
def DirectedSearchMarket (b : ℝ) (_hb : 0 < b) (N : ℕ) (_hN : 1 ≤ N) :
  {T : Type // T = {M : MarketData N // IsDirectedSearchMarket b N M}} :=
  ⟨_, rfl⟩

end WantedExt.Economics.DirectedSearchMarketWanted
