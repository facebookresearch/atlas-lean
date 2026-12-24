/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SellkeFinalSize
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import MathlibExt.Probability.MinimalCTMC
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Degree-heterogeneous stochastic SIR epidemics

The two paths in a trial use the same initial infectives, degrees and periods. One uses
pairwise Poisson contacts and the other uses exponential resistances. Counts by degree have
finite support even when the degree law does not. The limiting vector field uses finitely
many classes, including degree zero.

## References

* [T. House, *Non-Markovian stochastic epidemics in extremely heterogeneous populations*
  (arXiv:1403.2878, §§2.1–2.3)][house2014heterogeneous] (not read; unverified).
-/

@[expose] public noncomputable section

namespace Biology.Epidemiology.Sellke

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted (Unstable)

abbrev Pair (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

structure Trial (N : ℕ) where
  Ω : Type
  space : MeasurableSpace Ω
  P : @Measure Ω space
  seed : Ω → Finset (Fin N)
  K : Ω → Fin N → ℕ
  T : Ω → Fin N → ℝ≥0
  Q : Ω → Fin N → ℝ≥0∞
  C : Ω → Pair N → ℝ≥0 → ℕ
  contact : Ω → Fin N → ℝ≥0∞
  sellke : Ω → Fin N → ℝ≥0∞

variable {N : ℕ} (X : Trial N)

attribute [local instance] Trial.space

-- Each pair has one clock, used in either direction. A never-reached count has hitting
-- time zero and cannot satisfy the strict requirement that j was infected earlier.
def Trial.IsContactPath (ω : X.Ω) : Prop :=
  let A := X.contact ω
  (∀ i ∈ X.seed ω, A i = 0) ∧ ∀ i ∉ X.seed ω, A i = sInf {t : ℝ≥0∞ |
    ∃ (j : Fin N) (p : Pair N) (n : ℕ), (p.val = (i, j) ∨ p.val = (j, i)) ∧
      A j < t ∧ t < A j + X.T ω j ∧
      t = PoissonProcess.hittingTime (fun u w => X.C w p u) (n + 1) ω}

-- The period/resistance vector has product law, independent of the family of independent
-- Poisson clocks, on every positive-mass fibre of the initial set and degree vector.
def Trial.Follows (D : Measure ℕ) (Γ : Measure ℝ≥0) (τ : ℝ≥0)
    (ρ : Measure (Finset (Fin N))) : Prop :=
  IsProbabilityMeasure X.P ∧
  HasLaw (fun ω => (X.seed ω, X.K ω)) (ρ.prod (Measure.pi fun _ => D)) X.P ∧
  Measurable X.seed ∧ Measurable X.K ∧ Measurable X.T ∧ Measurable X.Q ∧ Measurable X.C ∧
  Measurable X.contact ∧ Measurable X.sellke ∧
  (∀ s k,
    let E := {ω | X.seed ω = s ∧ X.K ω = k}
    X.P E ≠ 0 →
    let μ := ProbabilityTheory.cond X.P E
    HasLaw (fun ω => (X.T ω, X.Q ω)) ((Measure.pi fun _ => Γ).prod
      (Measure.pi fun i => if i ∈ s then Measure.dirac 0 else minimalCTMCHoldingMeasure (k i))) μ ∧
    (∀ p : Pair N, IsPoissonProcess (fun t ω => X.C ω p t) (τ * k p.val.1 * k p.val.2) μ) ∧
    iIndepFun (fun p ω => X.C ω p) μ ∧ IndepFun (fun ω => (X.T ω, X.Q ω)) X.C μ) ∧
  ∀ᵐ ω ∂X.P, X.IsContactPath ω ∧
    IsSellke τ (X.K ω) (X.T ω) (X.sellke ω) (X.Q ω) (X.seed ω)

-- Counts (susceptible, infectious) by degree, on a countable discrete state space.
abbrev Counts := ℕ →₀ ℕ × ℕ

local instance countsSpace : MeasurableSpace Counts := ⊤

def Trial.counts (ω : X.Ω) (t : ℝ≥0) : Counts :=
  ∑ i, Finsupp.single (X.K ω i) (match state (X.T ω) (X.contact ω) t i with
    | .susceptible => (1, 0)
    | .infectious => (0, 1)
    | .recovered => (0, 0))

def infectionRate (τ : ℝ≥0) (x : Counts) (k : ℕ) : ℝ≥0 :=
  τ * k * (x k).1 * ∑ l ∈ x.support, (l : ℝ≥0) * (x l).2

def exitRate (τ γ : ℝ≥0) (x : Counts) : ℝ≥0 :=
  ∑ k ∈ x.support, (infectionRate τ x k + γ * (x k).2)

def generator (τ γ : ℝ≥0) (x y : Counts) : ℝ :=
  if x = y then -(exitRate τ γ x : ℝ) else
    ∑ k ∈ x.support,
      ((if y = x.update k ((x k).1 - 1, (x k).2 + 1) then (infectionRate τ x k : ℝ) else 0) +
      (if y = x.update k ((x k).1, (x k).2 - 1) then (γ : ℝ) * (x k).2 else 0))

-- Match the whole count path to the minimal continuous-time chain, not just its marginals.
def Trial.IsCountChain (τ γ : ℝ≥0) : Prop :=
  ∃ (ρ : ProbabilityMeasure Counts) (μ : Measure ((ℕ → Counts) × (ℕ → ℝ≥0∞))),
    HasLaw (fun ω => X.counts ω 0) (ρ : Measure Counts) X.P ∧
    HasMinimalCTMCInputLaw (generator τ γ) (exitRate τ γ) ρ μ ∧
    IdentDistrib (fun ω t => Sum.inl (X.counts ω t)) minimalCTMCPath X.P μ

def Trial.SameLawAndSize (τ : ℝ≥0) : Prop :=
  IdentDistrib (fun ω => state (X.T ω) (X.contact ω))
    (fun ω => state (X.T ω) (X.sellke ω)) X.P X.P ∧
  ∀ᵐ ω ∂X.P, ∀ rank, Ordered (X.Q ω) (X.seed ω) rank →
    ∃ z, IsLeast (stops τ (X.K ω) (X.T ω) (X.Q ω) rank) z ∧
      Tendsto (removed (X.T ω) (X.sellke ω)) atTop (𝓝 z)

def Trial.MarkovModel (D : Measure ℕ) (τ γ : ℝ≥0) (m : ℕ) : Prop :=
  X.Follows D ((expMeasure γ).map Real.toNNReal) τ (uniformOn {s | s.card = m})

abbrev Fractions (L : ℕ) := (Fin L → ℝ) × (Fin L → ℝ)

variable {L : ℕ}

def field (β γ : ℝ≥0) (x : Fractions L) : Fractions L :=
  let incidence := fun k : Fin L => (β : ℝ) * k.val * x.1 k * ∑ l, (l.val : ℝ) * x.2 l
  (fun k => -incidence k, fun k => incidence k - γ * x.2 k)

def Trial.meanFractions (L : ℕ) (t : ℝ≥0) : Fractions L :=
  (fun k => ∫ ω, ((X.counts ω t k.val).1 : ℝ) / N ∂X.P,
   fun k => ∫ ω, ((X.counts ω t k.val).2 : ℝ) / N ∂X.P)

-- Fixed m and β; no condition on the irrelevant initial segment N < m or N = 0.
def MeanLimit (D : Measure ℕ) (β γ : ℝ≥0) (m L : ℕ) : Prop :=
  let d := fun k : Fin L => D.real {k.val}
  ∃ x : ℝ → Fractions L, x 0 = (d, 0) ∧ IsIntegralCurveOn x (fun _ => field β γ) (Set.Ici 0) ∧
    ∀ Y : (n : ℕ) → Trial n, (∀ᶠ n in atTop, (Y n).MarkovModel D (β / n) γ m) →
      ∀ t : ℝ≥0, Tendsto (fun n => (Y n).meanFractions L t) atTop (𝓝 (x t))

def Growth (D : Measure ℕ) (β γ : ℝ≥0) (L : ℕ) : Prop :=
  let d := fun k : Fin L => D.real {k.val}
  let e : Fractions L := (d, 0)
  let r := (β : ℝ) * (∑ k : Fin L, d k * (k.val : ℝ) ^ 2) - γ
  let weight := fun v : Fractions L => ∑ k, (k.val : ℝ) * v.2 k
  field β γ e = 0 ∧ (0 < r →
    Unstable (field β γ) {x | ∀ k, 0 ≤ x.1 k ∧ 0 ≤ x.2 k ∧ x.1 k + x.2 k ≤ d k} e ∧
    ∃ J : Fractions L →L[ℝ] Fractions L, HasFDerivAt (field β γ) J e ∧
      Module.End.HasEigenvalue J.toLinearMap r ∧ ∀ v, weight (J v) = r * weight v)

end Biology.Epidemiology.Sellke
