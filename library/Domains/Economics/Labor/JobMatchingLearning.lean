/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.ItoIntegral
public import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.Tactic.FieldSimp

/-!
# Job matching with learning from output

`Learning` describes the common observation of a single match, before stopping. The posterior
is a version of the conditional probability given the output history. The filtering equation
is part of the model, not a claim here that it follows from the observation law.

`Economy` adds the market and the value equations. The unit mass of workers is split into
searchers of mass `a` and employed workers of mass `1 - a`. There is no bound on vacancy
supply. Risk neutrality appears in the linear flow payoffs of both parties. `ValueEquations`
and `NashSharing` can also be used at a given job-finding rate, before imposing free entry.

## References

* ATLAS, `af_b0592ea33eaee82dc4b54e62`, which credits
  [G. Moscarini, *Job Matching and the Wage Distribution*
  (§§2, 3.1, 3.2, 7)][moscarini2005jobmatching] (not read; unverified).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace Domains.Economics.Labor.JobMatchingLearning

/-- Positive common discount rate `r` and destruction rate `δ`, qualities `μL < μH`, positive
noise level `σ` and vacancy cost `κ`. The prior `p₀`, matching elasticity `η` and worker
bargaining weight `β` lie strictly between zero and one. Unemployment income `b` lies between
low output and mean output of a new match, both endpoints included. -/
structure Parameters where
  r : ℝ
  δ : ℝ
  μL : ℝ
  μH : ℝ
  σ : ℝ
  p₀ : ℝ
  b : ℝ
  κ : ℝ
  η : ℝ
  β : ℝ
  r_pos : 0 < r
  δ_pos : 0 < δ
  quality_lt : μL < μH
  σ_pos : 0 < σ
  prior_mem : p₀ ∈ Ioo 0 1
  income_mem : b ∈ Icc μL (p₀ * μH + (1 - p₀) * μL)
  κ_pos : 0 < κ
  elasticity_mem : η ∈ Ioo 0 1
  weight_mem : β ∈ Ioo 0 1

namespace Parameters

variable (e : Parameters)

/-- Mean flow output when the high quality has probability `p`. -/
def expectedOutput (p : ℝ) : ℝ := p * e.μH + (1 - p) * e.μL

/-- The quality gap in units of the output noise. -/
def signalToNoise : ℝ := (e.μH - e.μL) / e.σ

/-- Coefficient of the innovation in the posterior dynamics at belief `p`. -/
def volatility (p : ℝ) : ℝ := e.signalToNoise * p * (1 - p)

/-- Half the instantaneous variance of beliefs, the coefficient of the second derivative. -/
def halfVariance (p : ℝ) : ℝ := e.volatility p ^ 2 / 2

/-- Aggregate meeting rate with `a` searchers and `v` vacancies. -/
def meetings (a v : ℝ) : ℝ := a ^ e.η * v ^ (1 - e.η)

/-- Contact rate of a searching worker at positive tightness `θ`. -/
def jobFindingRate (θ : ℝ) : ℝ := θ ^ (1 - e.η)

/-- Contact rate of a vacancy at positive tightness `θ`. -/
def vacancyFillingRate (θ : ℝ) : ℝ := θ ^ (-e.η)

/-- Dividing meetings by the size of each side gives the two rates at tightness `v / a`. -/
theorem meeting_rates {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    e.meetings a v / a = e.jobFindingRate (v / a) ∧
    e.meetings a v / v = e.vacancyFillingRate (v / a) := by
  unfold meetings jobFindingRate vacancyFillingRate
  rw [Real.div_rpow hv.le ha.le, Real.rpow_sub ha, Real.rpow_one,
    Real.rpow_sub hv, Real.rpow_one, Real.rpow_neg (div_pos hv ha).le,
    Real.div_rpow hv.le ha.le]
  have haη := Real.rpow_pos_of_pos ha e.η
  have hvη := Real.rpow_pos_of_pos hv e.η
  constructor <;> field_simp

end Parameters

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Learning the binary quality `μ` from cumulative output `X`, with prior `e.p₀` and
independent Brownian noise `Z`. Both parties observe only the output history `F`. The
continuous posterior `p` solves the driftless Itô equation driven by the normalized output
innovation, Brownian in `F`. At each time, the change from the prior agrees almost surely
with the Itô integral of `e.volatility` evaluated along the posterior.

Source: ATLAS `af_b0592ea33eaee82dc4b54e62`, crediting
[G. Moscarini, *Job Matching and the Wage Distribution*
(§§2, 3.1, (3.1))][moscarini2005jobmatching] (not read; unverified). -/
structure Learning (e : Parameters) (P : Measure Ω) where
  probability : IsProbabilityMeasure P
  μ : Ω → ℝ
  Z : ℝ≥0 → Ω → ℝ
  X : ℝ≥0 → Ω → ℝ
  p : ℝ≥0 → Ω → ℝ
  innovation : ℝ≥0 → Ω → ℝ
  F : Filtration ℝ≥0 mΩ
  quality_measurable : Measurable μ
  binary : ∀ᵐ ω ∂P, μ ω = e.μL ∨ μ ω = e.μH
  prior : P.real {ω | μ ω = e.μH} = e.p₀
  noise : IsBrownianReal Z P
  independent : IndepFun μ (fun ω t ↦ Z t ω) P
  output : ∀ᵐ ω ∂P, ∀ t, X t ω = μ ω * t + e.σ * Z t ω
  observed : ∀ t, StronglyMeasurable (X t)
  information : F = Filtration.natural X observed
  initial : ∀ᵐ ω ∂P, p 0 ω = e.p₀
  beliefs : ∀ᵐ ω ∂P, ∀ t, p t ω ∈ Icc 0 1
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ p t ω
  adapted : StronglyAdapted F p
  posterior : ∀ t, P[({ω | μ ω = e.μH} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) | F t] =ᵐ[P] p t
  innovation_eq : ∀ᵐ ω ∂P, ∀ t, innovation t ω =
    (X t ω - ∫ u in (0 : ℝ)..t, e.expectedOutput (p u.toNNReal ω)) / e.σ
  brownian : IsBrownianReal innovation P
  innovation_adapted : Adapted F innovation
  increments : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω ↦ innovation t ω - innovation s ω) inferInstance) (F s) P
  approximable : ∀ t, IsItoApproximable P F (fun u ω ↦ e.volatility (p u ω)) t
  diffusion : ∀ t, ∀ᵐ ω ∂P, p t ω = e.p₀ +
    itoIntegral P F innovation (fun u x ↦ e.volatility (p u x)) t ω

/-- The common posterior is a martingale in the output filtration. -/
theorem Learning.martingale {e : Parameters} {P : Measure Ω} (L : Learning e P) :
    Martingale L.p L.F P := by
  let := L.probability
  exact (martingale_condExp _ L.F P).congr L.adapted L.posterior

/-- Risk-neutral value equations at job-finding rate `lam` on a continuation set `S`.
`U` is the unemployment value, `W` and `J` the two match values, and `w` the wage. Where the
second-order term is active, both values must have first and second derivatives. -/
structure ValueEquations (e : Parameters) (lam U : ℝ) (W J w : ℝ → ℝ) (S : Set ℝ) : Prop where
  unemployed : e.r * U = e.b + lam * (W e.p₀ - U)
  regular : ∀ p ∈ S, e.halfVariance p ≠ 0 →
    DifferentiableAt ℝ W p ∧ DifferentiableAt ℝ (deriv W) p ∧
    DifferentiableAt ℝ J p ∧ DifferentiableAt ℝ (deriv J) p
  worker : ∀ p ∈ S, e.r * W p = w p + e.halfVariance p * deriv (deriv W) p - e.δ * (W p - U)
  firm : ∀ p ∈ S, e.r * J p = e.expectedOutput p - w p +
    e.halfVariance p * deriv (deriv J) p - e.δ * J p

/-- Generalized Nash sharing at belief `p`, with worker weight `e.β` and outside option `U`. -/
def NashSharing (e : Parameters) (U : ℝ) (W J : ℝ → ℝ) (p : ℝ) : Prop :=
  e.β * J p = (1 - e.β) * (W p - U)

/-- A job-matching economy with learning, for a unit labor force and unrestricted vacancy
supply. The `a ∈ (0, 1]` searching workers and `v > 0` vacancies determine tightness `v / a`.
Free entry equates expected rents per vacancy per unit time to the flow cost. A Poisson clock
of rate `e.δ` destroys matches. At a cutoff between zero and the prior (endpoints included),
the firm value and its right derivative vanish. Above it, through belief one, the value
equations and continuously renegotiated Nash sharing hold.

Source: ATLAS `af_b0592ea33eaee82dc4b54e62`, crediting
[G. Moscarini, *Job Matching and the Wage Distribution* (§§2, 3.1, 3.2, 7, (3.1)–(3.5),
(7.2)–(7.3))][moscarini2005jobmatching] (not read; unverified). -/
structure Economy (e : Parameters) (P : Measure Ω) extends Learning e P where
  a : ℝ
  v : ℝ
  searchers : a ∈ Ioc 0 1
  vacancies : 0 < v
  N : ℝ≥0 → Ω → ℕ
  destruction : IsPoissonProcess N ⟨e.δ, e.δ_pos.le⟩ P
  U : ℝ
  W : ℝ → ℝ
  J : ℝ → ℝ
  w : ℝ → ℝ
  cutoff : ℝ
  cutoff_mem : cutoff ∈ Icc 0 e.p₀
  values : ValueEquations e (e.jobFindingRate (v / a)) U W J w (Ioc cutoff 1)
  sharing : ∀ p ∈ Ioc cutoff 1, NashSharing e U W J p
  entry : e.vacancyFillingRate (v / a) * J e.p₀ = e.κ
  matching : J cutoff = 0
  pasting : HasDerivWithinAt J 0 (Ici cutoff) cutoff

/-- Match duration is the earlier of the first belief at or below the cutoff and the first
Poisson destruction. A clock that never rings contributes `⊤`. -/
def Economy.duration {e : Parameters} {P : Measure Ω} (E : Economy e P) (ω : Ω) : WithTop ℝ≥0 :=
  min (hittingAfter E.p (Iic E.cutoff) 0 ω) (hittingAfter E.N (Ioi 0) 0 ω)

end Domains.Economics.Labor.JobMatchingLearning
