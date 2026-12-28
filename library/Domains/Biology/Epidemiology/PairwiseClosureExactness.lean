/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PoissonTypeDegreeDistributions
public import Domains.Biology.Epidemiology.ConfigurationModelSIR
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Data.Matrix.Basic
import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.GroupTheory.GroupAction.MultiplePrimitivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Exactness of the pairwise closure on configuration-model networks

This module defines the pair and triple counts of an SIR epidemic on a configuration-model graph,
the process itself, the closure residual, and the closed pairwise, edge-based, Volz and
dynamical-survival-analysis systems, and proves when the pairwise closure is exact.

## Main results

* `WantedExt.Biology.PairwiseClosureExactnessWanted.pairwiseClosure_exactness`: for uniformly paired
  degree sequences that converge in law and in second moment to a degree law of positive mean, with
  independent seeding of susceptible probability in `(0, 1)`, positive rates `β` and `γ`, `κ ≥ 0`,
  and a generating function `ψ` that is either `u ^ n` with `n > 0` or satisfies `ψ(0) > 0`,
  `ψ'(0) > 0` with a finite second moment, the closure with coefficient `κ` is exact if and only if
  the degree law is of Poisson type with coefficient `κ`. The theorem also gives the coefficients of
  the binomial, regular, Poisson and negative binomial laws, the vanishing of every `[ASI]` triple
  count when the degrees are at most one, and the equivalence of the four systems when the closure
  is exact.

## Proof

Permuting the half-edges of the susceptible vertices preserves the joint law of the pairing and the
state, yielding a concentration estimate relating truncated triple counts (`tripleTrunc`) to the
numbers of pairs. For `a > 0`, `profileLyap d s₀ K (a * N) (driftConst K a)` has nonincreasing
expectation along the epidemic; while `susDegree d x ≥ a * N`, it keeps the susceptible degree
counts divided by `N` for `k < K` close to `θ ↦ (s₀ p_k θ ^ k)_k`.
Both estimates hold on a finite grid of times, and few vertices change between grid times. The
closure is therefore exact if and only if `ψ'' ψ = κ ψ' ^ 2` on `[0, 1]`.

Source: proof derived here for the exactness characterization stated in
`WantedExt.Biology.PairwiseClosureExactnessWanted` (I. Z. Kiss, E. Kenah and G. A. Rempała,
"Necessary and sufficient conditions for exact closures of epidemic equations on configuration model
networks", Journal of Mathematical Biology (2023),
Eqs. (4), (8)–(17), (24), Table 2, Theorem 2 and Lemma 1 (not read; unverified)).
-/

@[expose] public section

namespace WantedExt.Biology.PairwiseClosureExactnessWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability
open WantedExt.Biology.PoissonTypeDegreeDistributionsWanted
open WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
open scoped BigOperators Topology

/-- The pair count `[AB]`: the number of ordered edges `(v, w)` with `v ≠ w`, `v` in state `A` and
`w` in state `B` under the configuration `x`. Self-loops are excluded; parallel edges count with
their multiplicity. -/
noncomputable def pairs (N : ℕ) (d : Fin N → ℕ) (p : Matching d)
    (x : Fin N → Fin 3) (A B : Fin 3) : ℕ := by
  classical
  exact ∑ v : Fin N, ∑ w : Fin N,
    if v ≠ w ∧ x v = A ∧ x w = B then mult p v w else 0

/-- The triple count `[ABC]`: the number of paths `v – w – z` through three distinct vertices with
`v` in state `A`, `w` in state `B` and `z` in state `C` under the configuration `x`; each choice of
an edge between `v` and `w` and of an edge between `w` and `z` counts once, so parallel edges count
with their multiplicity. -/
noncomputable def triples (N : ℕ) (d : Fin N → ℕ) (p : Matching d)
    (x : Fin N → Fin 3) (A B C : Fin 3) : ℕ := by
  classical
  exact ∑ v : Fin N, ∑ w : Fin N, ∑ z : Fin N,
    if v ≠ w ∧ w ≠ z ∧ v ≠ z ∧ x v = A ∧ x w = B ∧ x z = C
      then mult p v w * mult p w z else 0

/-- Right-continuous finite-state paths with left limits on nonnegative time. -/
def StepPaths (Ω : Type*) (N : ℕ) (X : ℝ → Ω → Fin N → Fin 3) : Prop :=
  (∀ ω t, 0 ≤ t → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ Set.Ico t (t + δ), X u ω = X t ω) ∧
  (∀ ω t, 0 < t → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ Set.Ioo (max 0 (t - δ)) t,
      ∀ v ∈ Set.Ioo (max 0 (t - δ)) t, X u ω = X v ω)

/-- The SIR epidemic on a uniform random configuration-model graph, with vertex states coded `0`
(susceptible), `1` (infectious) and `2` (recovered). The pairing `G` is uniform over all pairings of
the half-edges and independent of the initial states, in which each vertex is independently
susceptible with probability `s₀` and otherwise infectious (none recovered). Sample paths are
right-continuous with left limits on `t ≥ 0`. Given the pairing and the states at any finitely many
earlier times `u_j ≤ s`, the state at time `s + t` has transition matrix `exp(t Q)` from the state
at time `s`, where `Q` is the rate matrix in which a susceptible vertex becomes infectious at rate
`β` times its number of edges to infectious vertices and an infectious vertex recovers at rate `γ`.
-/
def ConfigurationSIR (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ) (d : Fin N → ℕ) (G : Ω → Matching d)
    (X : ℝ → Ω → Fin N → Fin 3) (β γ s₀ : ℝ) : Prop :=
  StepPaths Ω N X ∧
  (∀ p, MeasurableSet {ω | G ω = p}) ∧
  (∀ t, 0 ≤ t → ∀ x, MeasurableSet {ω | X t ω = x}) ∧
  (∀ p x, P.real {ω | G ω = p ∧ X 0 ω = x} =
    (1 / (Nat.card (Matching d) : ℝ)) *
      ∏ v : Fin N, (if x v = 0 then s₀ else if x v = 1 then 1 - s₀ else 0)) ∧
  ∀ (m : ℕ) (u : Fin m → ℝ) (a : Fin m → Fin N → Fin 3)
    (s t : ℝ) (p : Matching d) (x y : Fin N → Fin 3),
    0 ≤ s → 0 ≤ t → (∀ j, 0 ≤ u j ∧ u j ≤ s) →
    P.real {ω | G ω = p ∧ X s ω = x ∧ (∀ j, X (u j) ω = a j) ∧ X (s + t) ω = y} =
      P.real {ω | G ω = p ∧ X s ω = x ∧ ∀ j, X (u j) ω = a j} *
        NormedSpace.exp (t • sirRateMatrix (mult p) β γ) x y

/-- A sequence of degree sequences approximating the degree law `ν`: every graph has at least one
vertex and an even number of half-edges, the number of vertices tends to infinity, for every `k` the
fraction of vertices of degree `k` tends to `ν {k}`, and the mean squared degree tends to the second
moment of `ν`. The second-moment condition excludes a vanishing fraction of very high degrees that
the degree law cannot see. -/
def DegreeApproximation (ν : Measure ℕ) (size : ℕ → ℕ)
    (d : (j : ℕ) → Fin (size j) → ℕ) : Prop :=
  (∀ j, 0 < size j ∧ Even (∑ v, d j v)) ∧
  Filter.Tendsto size Filter.atTop Filter.atTop ∧
  (∀ k : ℕ, Filter.Tendsto
    (fun j => (∑ v : Fin (size j), if d j v = k then (1 : ℝ) else 0) / size j)
    Filter.atTop (𝓝 (ν.real {k}))) ∧
  Filter.Tendsto (fun j => (∑ v : Fin (size j), (d j v : ℝ) ^ 2) / size j)
    Filter.atTop (𝓝 (∫ k : ℕ, (k : ℝ) ^ 2 ∂ν))

/-- Uniform convergence in probability on compact time intervals: `f_j → g` uniformly on `[0, T]` in
probability, for every `T ≥ 0`. The event formulation avoids taking a real supremum of a potentially
unbounded family. -/
def UCP (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → ℝ → Ω → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun j => P {ω | ∃ t ∈ Set.Icc 0 T, ε ≤ |f j t ω - g t|})
      Filter.atTop (𝓝 0)

/-- The pairwise closure term `κ · [AS] · [SI] / [S]`, set to `0` when `[S] = 0`. -/
noncomputable def closureTerm (κ S AS SI : ℝ) : ℝ := if S = 0 then 0 else κ * AS * SI / S

def ExactClosure (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (size : ℕ → ℕ) (d : (j : ℕ) → Fin (size j) → ℕ)
    (G : (j : ℕ) → Ω → Matching (d j))
    (X : (j : ℕ) → ℝ → Ω → Fin (size j) → Fin 3) (κ : ℝ) : Prop :=
  ∀ A ∈ ({0, 1} : Set (Fin 3)), UCP Ω P
    (fun j t ω =>
      ((triples (size j) (d j) (G j ω) (X j t ω) A 0 1 : ℝ) -
        closureTerm κ (count 0 (X j t ω))
          (pairs (size j) (d j) (G j ω) (X j t ω) A 0)
          (pairs (size j) (d j) (G j ω) (X j t ω) 0 1)) / size j)
    (fun _ => 0)

noncomputable def ψ₁ (ν : Measure ℕ) : ℝ → ℝ :=
  derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1)

noncomputable def ψ₂ (ν : Measure ℕ) : ℝ → ℝ :=
  derivWithin (ψ₁ ν) (Set.Icc (0 : ℝ) 1)

structure PairCurve where
  s : ℝ → ℝ
  ss : ℝ → ℝ
  si : ℝ → ℝ
  i : ℝ → ℝ

structure EdgeCurve where
  θ : ℝ → ℝ
  φI : ℝ → ℝ
  i : ℝ → ℝ

structure VolzCurve where
  θ : ℝ → ℝ
  pS : ℝ → ℝ
  pI : ℝ → ℝ
  i : ℝ → ℝ

structure DSACurve where
  xθ : ℝ → ℝ
  xSS : ℝ → ℝ
  xSI : ℝ → ℝ
  xS : ℝ → ℝ
  xI : ℝ → ℝ

def SamePairs (x y : PairCurve) : Prop :=
  ∀ t, 0 ≤ t → x.s t = y.s t ∧ x.ss t = y.ss t ∧ x.si t = y.si t ∧ x.i t = y.i t

def SameVolz (v w : VolzCurve) : Prop :=
  ∀ t, 0 ≤ t → v.θ t = w.θ t ∧ v.pS t = w.pS t ∧ v.pI t = w.pI t ∧ v.i t = w.i t

def SameDSA (z w : DSACurve) : Prop :=
  ∀ t, 0 ≤ t → z.xθ t = w.xθ t ∧ z.xSS t = w.xSS t ∧ z.xSI t = w.xSI t ∧
    z.xS t = w.xS t ∧ z.xI t = w.xI t

def PairInitial (s₀ μ : ℝ) (x : PairCurve) : Prop :=
  x.s 0 = s₀ ∧ x.ss 0 = s₀ ^ 2 * μ ∧ x.si 0 = s₀ * (1 - s₀) * μ ∧
    x.i 0 = 1 - s₀ ∧ ∀ t, 0 ≤ t → 0 < x.s t ∧ 0 ≤ x.ss t ∧ 0 ≤ x.si t ∧ 0 ≤ x.i t

def UnclosedPairwise (β γ : ℝ) (x : PairCurve) (ssi isi : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt x.s (-β * x.si t) (Set.Ici 0) t ∧
    HasDerivWithinAt x.si (β * (ssi t - isi t) - (β + γ) * x.si t) (Set.Ici 0) t ∧
    HasDerivWithinAt x.ss (-2 * β * ssi t) (Set.Ici 0) t ∧
    HasDerivWithinAt x.i (β * x.si t - γ * x.i t) (Set.Ici 0) t

def ClosedPairwise (κ β γ s₀ μ : ℝ) (x : PairCurve) : Prop :=
  PairInitial s₀ μ x ∧ UnclosedPairwise β γ x
    (fun t => closureTerm κ (x.s t) (x.ss t) (x.si t))
    (fun t => closureTerm κ (x.s t) (x.si t) (x.si t))

noncomputable def EdgeBased (ν : Measure ℕ) (β γ s₀ : ℝ) (e : EdgeCurve) : Prop :=
  e.θ 0 = 1 ∧ e.φI 0 = 1 - s₀ ∧ e.i 0 = 1 - s₀ ∧
  ∀ t, 0 ≤ t →
    0 < e.θ t ∧ e.θ t ≤ 1 ∧ 0 ≤ e.φI t ∧ 0 ≤ e.i t ∧
    HasDerivWithinAt e.θ (-β * e.φI t) (Set.Ici 0) t ∧
    HasDerivWithinAt e.φI
      (β * e.φI t * s₀ * ψ₂ ν (e.θ t) / ψ₁ ν 1 - (β + γ) * e.φI t) (Set.Ici 0) t ∧
    HasDerivWithinAt e.i
      (β * s₀ * ψ₁ ν (e.θ t) * e.φI t - γ * e.i t) (Set.Ici 0) t

noncomputable def edgePairs (ν : Measure ℕ) (s₀ : ℝ) (e : EdgeCurve) : PairCurve :=
  ⟨fun t => s₀ * pgf id ν (e.θ t),
   fun t => s₀ ^ 2 * (ψ₁ ν (e.θ t)) ^ 2 / ψ₁ ν 1,
   fun t => s₀ * ψ₁ ν (e.θ t) * e.φI t, e.i⟩

noncomputable def edgeVolz (ν : Measure ℕ) (s₀ : ℝ) (e : EdgeCurve) : VolzCurve :=
  ⟨e.θ, fun t => s₀ * ψ₁ ν (e.θ t) / (ψ₁ ν 1 * e.θ t),
    fun t => e.φI t / e.θ t, e.i⟩

noncomputable def Volz (ν : Measure ℕ) (β γ s₀ : ℝ) (v : VolzCurve) : Prop :=
  v.θ 0 = 1 ∧ v.pS 0 = s₀ ∧ v.pI 0 = 1 - s₀ ∧ v.i 0 = 1 - s₀ ∧
  ∀ t, 0 ≤ t →
    0 < v.θ t ∧ v.θ t ≤ 1 ∧ 0 ≤ v.pS t ∧ 0 ≤ v.pI t ∧ 0 ≤ v.i t ∧
    HasDerivWithinAt v.θ (-β * v.θ t * v.pI t) (Set.Ici 0) t ∧
    HasDerivWithinAt v.pS
      (β * v.pS t * v.pI t * (1 - v.θ t * ψ₂ ν (v.θ t) / ψ₁ ν (v.θ t)))
      (Set.Ici 0) t ∧
    HasDerivWithinAt v.pI
      (β * v.pI t * (v.pS t * v.θ t * ψ₂ ν (v.θ t) / ψ₁ ν (v.θ t) + v.pI t - 1) -
        γ * v.pI t) (Set.Ici 0) t ∧
    HasDerivWithinAt v.i
      (β * s₀ * v.θ t * ψ₁ ν (v.θ t) * v.pI t - γ * v.i t) (Set.Ici 0) t

def dsaPairs (z : DSACurve) : PairCurve :=
  ⟨z.xS, z.xSS, z.xSI, z.xI⟩

noncomputable def edgeDSA (ν : Measure ℕ) (s₀ : ℝ) (e : EdgeCurve) : DSACurve :=
  ⟨e.θ, fun t => s₀ ^ 2 * (ψ₁ ν (e.θ t)) ^ 2 / ψ₁ ν 1,
    fun t => s₀ * ψ₁ ν (e.θ t) * e.φI t,
    fun t => s₀ * pgf id ν (e.θ t), e.i⟩

/-- The dynamical survival analysis (DSA) system written with densities per vertex of the graph,
under independent susceptible seeding with probability `s₀` (`ψ` the degree generating function,
right derivatives at `t = 0`): `x_θ' = −β x_SI / (s₀ ψ'(x_θ))`,
`x_SS' = −2β x_SS x_SI ψ''(x_θ) / (s₀ ψ'(x_θ)²)`,
`x_SI' = β (x_SS − x_SI) x_SI ψ''(x_θ) / (s₀ ψ'(x_θ)²) − (β + γ) x_SI`, `x_S' = −β x_SI`,
`x_I' = β x_SI − γ x_I`, with `x_θ(0) = 1`, `x_SS(0) = s₀² ψ'(1)`, `x_SI(0) = s₀ (1 − s₀) ψ'(1)`,
`x_S(0) = s₀`, `x_I(0) = 1 − s₀`, and `0 < x_θ ≤ 1`, `x_S > 0`, `x_SS, x_SI, x_I ≥ 0` for `t ≥ 0`.
Kiss, Kenah and Rempała (2023), Eqs. (8)–(9), state the system per initially susceptible vertex,
with coefficients `ψ''(x_θ)/ψ'(x_θ)²` and `1/ψ'(x_θ)` and initial values `x_S(0) = 1`, `x_I(0) = ρ`,
`x_SS(0) = μ`, `x_SI(0) = μρ`. -/
noncomputable def DSA (ν : Measure ℕ) (β γ s₀ : ℝ) (z : DSACurve) : Prop :=
  z.xθ 0 = 1 ∧ z.xSS 0 = s₀ ^ 2 * ψ₁ ν 1 ∧
  z.xSI 0 = s₀ * (1 - s₀) * ψ₁ ν 1 ∧ z.xS 0 = s₀ ∧ z.xI 0 = 1 - s₀ ∧
  ∀ t, 0 ≤ t →
    0 < z.xθ t ∧ z.xθ t ≤ 1 ∧ 0 < z.xS t ∧
    0 ≤ z.xSS t ∧ 0 ≤ z.xSI t ∧ 0 ≤ z.xI t ∧
    HasDerivWithinAt z.xθ
      (-β * z.xSI t / (s₀ * ψ₁ ν (z.xθ t))) (Set.Ici 0) t ∧
    HasDerivWithinAt z.xSS
      (-2 * β * z.xSS t * z.xSI t / s₀ *
        (ψ₂ ν (z.xθ t) / (ψ₁ ν (z.xθ t)) ^ 2)) (Set.Ici 0) t ∧
    HasDerivWithinAt z.xSI
      (β * (z.xSS t - z.xSI t) * z.xSI t / s₀ *
        (ψ₂ ν (z.xθ t) / (ψ₁ ν (z.xθ t)) ^ 2) - (β + γ) * z.xSI t)
      (Set.Ici 0) t ∧
    HasDerivWithinAt z.xS (-β * z.xSI t) (Set.Ici 0) t ∧
    HasDerivWithinAt z.xI (β * z.xSI t - γ * z.xI t) (Set.Ici 0) t

noncomputable def EquivalentSystems (ν : Measure ℕ) (κ β γ s₀ : ℝ) : Prop :=
  (∀ x : PairCurve, ClosedPairwise κ β γ s₀ (ψ₁ ν 1) x ↔
    ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e ∧ SamePairs x (edgePairs ν s₀ e)) ∧
  (∀ v : VolzCurve, Volz ν β γ s₀ v ↔
    ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e ∧ SameVolz v (edgeVolz ν s₀ e)) ∧
  (∀ x : PairCurve, ClosedPairwise κ β γ s₀ (ψ₁ ν 1) x ↔
    ∃ z : DSACurve, DSA ν β γ s₀ z ∧ SamePairs x (dsaPairs z)) ∧
  (∀ z : DSACurve, DSA ν β γ s₀ z ↔
    ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e ∧ SameDSA z (edgeDSA ν s₀ e))

/-! ### Power series on the unit interval -/

private lemma abs_pow_sub_pow_le_mul {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : |y ^ k - x ^ k| ≤ k * |y - x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : y ^ (k + 1) - x ^ (k + 1) = y * (y ^ k - x ^ k) + (y - x) * x ^ k := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hy.1, abs_of_nonneg (pow_nonneg hx.1 k)]
    have h2 := mul_le_mul hy.2 ih (abs_nonneg _) zero_le_one
    have h3 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2 (n := k)) (abs_nonneg (y - x))
    push_cast
    linarith

private lemma summable_mul_pow_of_moment {c : ℕ → ℝ} (hc : Summable fun k : ℕ => (k : ℝ) * |c k|)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Summable fun k : ℕ => c k * x ^ k := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1).2 hc) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2 (n := k + 1)) (abs_nonneg (c (k + 1)))
  have h2 : 0 ≤ (k : ℝ) * |c (k + 1)| := by positivity
  push_cast
  linarith

private lemma hasDerivWithinAt_tsum_mul_pow {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ => (k : ℝ) * |c k|) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => ∑' k, c k * u ^ k) (∑' k : ℕ, c k * (k * x ^ (k - 1)))
      (Set.Icc 0 1) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have key : Filter.Tendsto (fun y => ∑' k : ℕ, c k * slope (fun z : ℝ => z ^ k) x y)
      (𝓝[Set.Icc 0 1 \ {x}] x) (𝓝 (∑' k : ℕ, c k * (k * x ^ (k - 1)))) := by
    refine tendsto_tsum_of_dominated_convergence hc (fun k => ?_) ?_
    · exact (((hasDerivAt_pow k x).tendsto_slope).mono_left
        (nhdsWithin_mono x (Set.sdiff_subset_compl _ _))).const_mul _
    · filter_upwards [self_mem_nhdsWithin] with y hy k
      have hne : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hy.2)
      rw [Real.norm_eq_abs, abs_mul, slope_def_field, abs_div, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_le_iff₀ hne]
      exact abs_pow_sub_pow_le_mul hx hy.1 k
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field, ← (summable_mul_pow_of_moment hc hy.1).tsum_sub
    (summable_mul_pow_of_moment hc hx), ← tsum_div_const]
  refine tsum_congr fun k => ?_
  rw [slope_def_field]
  ring

/-! ### The generating function and its two derivatives -/

private lemma tsum_shift {f : ℕ → ℝ} (h0 : f 0 = 0) (hf : Summable f) :
    ∑' k, f k = ∑' k, f (k + 1) := by
  rw [hf.tsum_eq_zero_add, h0, zero_add]

private lemma real_singleton_nonneg (ν : Measure ℕ) (k : ℕ) : 0 ≤ ν.real {k} :=
  measureReal_nonneg

private lemma hasSum_integral_nat {ν : Measure ℕ} {f : ℕ → ℝ} (hf : Integrable f ν) :
    HasSum (fun k => ν.real {k} * f k) (∫ k, f k ∂ν) := by
  have hf' := hf
  rw [← Measure.sum_smul_dirac ν] at hf'
  have h := hasSum_integral_measure hf'
  rw [Measure.sum_smul_dirac] at h
  simpa [integral_smul_measure, integral_dirac, measureReal_def] using h

private lemma hasSum_real_singleton (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    HasSum (fun k => ν.real {k}) 1 := by
  simpa using hasSum_integral_nat (ν := ν) (f := fun _ : ℕ => (1 : ℝ)) (integrable_const _)

private lemma pgf_eq (ν : Measure ℕ) [IsProbabilityMeasure ν] {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : pgf id ν u = ∑' k, ν.real {k} * u ^ k := by
  rw [pgf_eq_tsum id ν measurable_id (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)]
  refine tsum_congr fun k => ?_
  rw [mul_comm]
  rfl

section Moments

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private lemma summable_sq_mul (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) :
    Summable fun k : ℕ => (k : ℝ) ^ 2 * ν.real {k} := by
  simpa [mul_comm] using (hasSum_integral_nat h).summable

/-- A weight bounded by `1 + k ^ 2` is summable against `ν`. -/
private lemma summable_weight (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) {w : ℕ → ℝ}
    (hw : ∀ k, |w k| ≤ 1 + (k : ℝ) ^ 2) : Summable fun k : ℕ => ν.real {k} * w k := by
  refine Summable.of_norm_bounded ((hasSum_real_singleton ν).summable.add (summable_sq_mul h))
    fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (real_singleton_nonneg ν k)]
  nlinarith [mul_le_mul_of_nonneg_left (hw k) (real_singleton_nonneg ν k)]

private lemma nat_le_sq (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
  exact_mod_cast Nat.le_self_pow two_ne_zero k

private lemma summable_first (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) :
    Summable fun k : ℕ => (k : ℝ) * |ν.real {k}| := by
  have := summable_weight h (w := fun k => (k : ℝ)) fun k => by
    rw [abs_of_nonneg (Nat.cast_nonneg k)]; linarith [nat_le_sq k]
  refine this.congr fun k => ?_
  rw [abs_of_nonneg (real_singleton_nonneg ν k), mul_comm]

private lemma hasDerivWithinAt_pgf (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt (pgf id ν) (ψ₁ ν u) (Set.Icc 0 1) u ∧
      ψ₁ ν u = ∑' k : ℕ, ν.real {k} * (k * u ^ (k - 1)) := by
  have h1 := (hasDerivWithinAt_tsum_mul_pow (summable_first h) hu).congr
    (fun y hy => pgf_eq ν hy) (pgf_eq ν hu)
  have h2 : ψ₁ ν u = ∑' k : ℕ, ν.real {k} * (k * u ^ (k - 1)) :=
    h1.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
  exact ⟨h2 ▸ h1, h2⟩

private lemma summable_deriv_term (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun k : ℕ => ν.real {k} * (k * u ^ (k - 1)) := by
  refine summable_weight h fun k => ?_
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hu.1 _))]
  have := mul_le_mul_of_nonneg_left (pow_le_one₀ hu.1 hu.2 (n := k - 1))
    (Nat.cast_nonneg (α := ℝ) k)
  linarith [nat_le_sq k]

private lemma mul_pred_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | k
  · simp
  · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma summable_deriv_two_term (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun k : ℕ => ν.real {k} * (k * ((k : ℝ) - 1) * u ^ (k - 2)) := by
  refine summable_weight h fun k => ?_
  rw [abs_of_nonneg (mul_nonneg (mul_pred_nonneg k) (pow_nonneg hu.1 _))]
  have := mul_le_mul_of_nonneg_left (pow_le_one₀ hu.1 hu.2 (n := k - 2)) (mul_pred_nonneg k)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma hasDerivWithinAt_psi_one (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt (ψ₁ ν) (ψ₂ ν u) (Set.Icc 0 1) u ∧
      ψ₂ ν u = ∑' k : ℕ, ν.real {k} * (k * ((k : ℝ) - 1) * u ^ (k - 2)) := by
  let c : ℕ → ℝ := fun k => ν.real {k + 1} * ((k : ℝ) + 1)
  have hc0 (k : ℕ) : 0 ≤ c k := mul_nonneg (real_singleton_nonneg ν _) (by positivity)
  have hc : Summable fun k : ℕ => (k : ℝ) * |c k| := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_nat_add_iff 1).2 (summable_sq_mul h))
    rw [abs_of_nonneg (hc0 k)]
    have := real_singleton_nonneg ν (k + 1)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3 : 0 ≤ ν.real {k + 1} * ((k : ℝ) + 1) := by positivity
    push_cast
    nlinarith
  have e1 (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : ψ₁ ν y = ∑' k, c k * y ^ k := by
    rw [(hasDerivWithinAt_pgf h hy).2, tsum_shift (by simp) (summable_deriv_term h hy)]
    refine tsum_congr fun k => ?_
    simp only [c, Nat.add_sub_cancel]
    push_cast
    ring
  have h1 := (hasDerivWithinAt_tsum_mul_pow hc hu).congr e1 (e1 u hu)
  have h2 : ψ₂ ν u = ∑' k : ℕ, c k * (k * u ^ (k - 1)) :=
    h1.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
  refine ⟨h2 ▸ h1, ?_⟩
  rw [h2, tsum_shift (f := fun k : ℕ => ν.real {k} * (k * ((k : ℝ) - 1) * u ^ (k - 2))) (by simp)
    (summable_deriv_two_term h hu)]
  refine tsum_congr fun k => ?_
  have e : k + 1 - 2 = k - 1 := by omega
  simp only [c, e]
  push_cast
  ring

private lemma continuousOn_psi_two (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) :
    ContinuousOn (ψ₂ ν) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun u : ℝ => ∑' k : ℕ, ν.real {k} * (k * ((k : ℝ) - 1) * u ^ (k - 2)))
      (Set.Icc 0 1) := by
    refine continuousOn_tsum (u := fun k => ν.real {k} * (1 + (k : ℝ) ^ 2))
      (fun k => by fun_prop) (summable_weight h fun k => ?_) fun k u hu => ?_
    · rw [abs_of_nonneg (by positivity)]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (real_singleton_nonneg ν k)]
      refine mul_le_mul_of_nonneg_left ?_ (real_singleton_nonneg ν k)
      rw [abs_of_nonneg (mul_nonneg (mul_pred_nonneg k) (pow_nonneg hu.1 _))]
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ hu.1 hu.2 (n := k - 2)) (mul_pred_nonneg k)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact h1.congr fun u hu => (hasDerivWithinAt_psi_one h hu).2

private lemma psi_two_nonneg (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ψ₂ ν u := by
  rw [(hasDerivWithinAt_psi_one h hu).2]
  exact tsum_nonneg fun k => mul_nonneg (real_singleton_nonneg ν k)
    (mul_nonneg (mul_pred_nonneg k) (pow_nonneg hu.1 _))

private lemma exists_pos_mass (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) (hm : 0 < ψ₁ ν 1) :
    ∃ k : ℕ, 0 < k ∧ 0 < ν.real {k} := by
  by_contra hne
  push Not at hne
  have : ψ₁ ν 1 = 0 := by
    rw [(hasDerivWithinAt_pgf h ⟨zero_le_one, le_rfl⟩).2, ← tsum_zero (α := ℝ) (β := ℕ)]
    refine tsum_congr fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [le_antisymm (hne k hk) (real_singleton_nonneg ν k), zero_mul]
  exact hm.ne' this

private lemma psi_one_pos (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) (hm : 0 < ψ₁ ν 1) {u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) : 0 < ψ₁ ν u := by
  obtain ⟨k, hk, hp⟩ := exists_pos_mass h hm
  rw [(hasDerivWithinAt_pgf h ⟨hu.le, hu1⟩).2]
  refine (summable_deriv_term h ⟨hu.le, hu1⟩).tsum_pos (fun k => mul_nonneg
    (real_singleton_nonneg ν k) (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hu.le _))) k ?_
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  positivity

private lemma pgf_pos (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) (hm : 0 < ψ₁ ν 1) {u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) : 0 < pgf id ν u := by
  obtain ⟨k, hk, hp⟩ := exists_pos_mass h hm
  rw [pgf_eq ν ⟨hu.le, hu1⟩]
  refine (summable_mul_pow_of_moment (summable_first h) ⟨hu.le, hu1⟩).tsum_pos (fun k => mul_nonneg
    (real_singleton_nonneg ν k) (pow_nonneg hu.le _)) k ?_
  positivity

private lemma strictMonoOn_pgf (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) (hm : 0 < ψ₁ ν 1) :
    StrictMonoOn (pgf id ν) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨k, hk, hp⟩ := exists_pos_mass h hm
  rw [pgf_eq ν hx, pgf_eq ν hy]
  refine Summable.tsum_lt_tsum (i := k) (fun k => ?_) ?_
    (summable_mul_pow_of_moment (summable_first h) hx)
    (summable_mul_pow_of_moment (summable_first h) hy)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le k) (real_singleton_nonneg ν k)
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 hk.ne') hp

end Moments

/-! ### Poisson-type laws and the identity `ψ'' ψ = κ ψ' ^ 2` -/

/-- The identity `ψ'' ψ = κ (ψ') ^ 2` on `[0, 1]`. -/
private def DegreeIdentity (ν : Measure ℕ) (κ : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ₂ ν u * pgf id ν u = κ * ψ₁ ν u ^ 2

section Identity

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private lemma continuousOn_pgf (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) :
    ContinuousOn (pgf id ν) (Set.Icc 0 1) :=
  fun _ hu => (hasDerivWithinAt_pgf h hu).1.continuousWithinAt

private lemma continuousOn_psi_one (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) :
    ContinuousOn (ψ₁ ν) (Set.Icc 0 1) :=
  fun _ hu => (hasDerivWithinAt_psi_one h hu).1.continuousWithinAt

private lemma identity_of_Ioo (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) {κ : ℝ}
    (hid : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ψ₂ ν u * pgf id ν u = κ * ψ₁ ν u ^ 2) :
    DegreeIdentity ν κ := by
  have h1 : ContinuousOn (fun u => ψ₂ ν u * pgf id ν u) (Set.Icc 0 1) :=
    (continuousOn_psi_two h).mul (continuousOn_pgf h)
  have h2 : ContinuousOn (fun u => κ * ψ₁ ν u ^ 2) (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_psi_one h).pow 2)
  refine Set.EqOn.of_subset_closure (s := Set.Ioo 0 1) hid h1 h2 Set.Ioo_subset_Icc_self ?_
  rw [closure_Ioo zero_ne_one]

private lemma analyticOnNhd_tsum {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) :
    AnalyticOnNhd ℝ (fun u : ℝ => ∑' k, c k * u ^ k) (Set.Ioo 0 1) := by
  intro x hx
  let q := FormalMultilinearSeries.ofScalars ℝ c
  obtain ⟨r, hxr, hr1⟩ := exists_between hx.2
  have hr0 : 0 ≤ r := hx.1.le.trans hxr.le
  lift r to NNReal using hr0
  have hr0 : (0 : ℝ) ≤ r := r.2
  have hrad : ENNReal.ofNNReal r ≤ q.radius := by
    refine q.le_radius_of_summable ?_
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    rw [FormalMultilinearSeries.ofScalars_norm]
    simpa using mul_le_mul_of_nonneg_right (hc k) (pow_nonneg hr0 k)
  have hpos : 0 < q.radius := lt_of_lt_of_le (ENNReal.coe_pos.2 (hx.1.trans hxr)) hrad
  have hball := q.hasFPowerSeriesOnBall hpos
  have hsum : q.sum = fun u : ℝ => ∑' k, c k * u ^ k := by
    funext u
    exact FormalMultilinearSeries.ofScalars_sum_eq c u
  rw [hsum] at hball
  refine hball.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ hrad
  rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs,
    abs_of_pos hx.1]
  exact hxr

private lemma identity_of_interval (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) {κ a : ℝ}
    (ha0 : 0 ≤ a) (ha : a < 1)
    (hid : ∀ u ∈ Set.Ioo a 1, ψ₂ ν u * pgf id ν u = κ * ψ₁ ν u ^ 2) : DegreeIdentity ν κ := by
  refine identity_of_Ioo h ?_
  let F : ℝ → ℝ := fun u => ∑' k, ν.real {k} * u ^ k
  have hF : AnalyticOnNhd ℝ F (Set.Ioo 0 1) := analyticOnNhd_tsum fun k => by
    rw [abs_of_nonneg (real_singleton_nonneg ν k)]
    exact measureReal_le_one
  have hnhds (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 ∈ 𝓝 u :=
    Icc_mem_nhds hu.1 hu.2
  have e0 : Set.EqOn F (pgf id ν) (Set.Ioo 0 1) :=
    fun u hu => (pgf_eq ν (Set.Ioo_subset_Icc_self hu)).symm
  have e1 : Set.EqOn (deriv F) (ψ₁ ν) (Set.Ioo 0 1) := fun u hu => by
    rw [(e0.eventuallyEq_of_mem (Ioo_mem_nhds hu.1 hu.2)).deriv_eq]
    exact ((hasDerivWithinAt_pgf h (Set.Ioo_subset_Icc_self hu)).1.hasDerivAt (hnhds u hu)).deriv
  have e2 : Set.EqOn (deriv (deriv F)) (ψ₂ ν) (Set.Ioo 0 1) := fun u hu => by
    rw [(e1.eventuallyEq_of_mem (Ioo_mem_nhds hu.1 hu.2)).deriv_eq]
    exact ((hasDerivWithinAt_psi_one h
      (Set.Ioo_subset_Icc_self hu)).1.hasDerivAt (hnhds u hu)).deriv
  have hG : AnalyticOnNhd ℝ (fun u => deriv (deriv F) u * F u - κ * deriv F u ^ 2)
      (Set.Ioo 0 1) :=
    (hF.deriv.deriv.mul hF).sub (analyticOnNhd_const.mul (hF.deriv.pow 2))
  obtain ⟨z, hz⟩ := exists_between ha
  have hz0 : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hz.1, hz.2⟩
  have h0 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hz0 (by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
    have hu0 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hu.1, hu.2⟩
    rw [e2 hu0, e1 hu0, e0 hu0, hid u hu]
    simp)
  intro u hu
  have h3 := h0 hu
  simp only [Pi.zero_apply] at h3
  rw [e2 hu, e1 hu, e0 hu] at h3
  linarith

private lemma identity_of_poissonType (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hm : 0 < ψ₁ ν 1) {α κ : ℝ} (hP : PoissonType ν α κ) : DegreeIdentity ν κ := by
  refine identity_of_Ioo h fun u hu => ?_
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hu' := Set.Ioo_subset_Icc_self hu
  have e1 (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : ψ₁ ν y = α * pgf id ν y ^ κ :=
    (hP y hy).derivWithin (hud y hy)
  have hpos := pgf_pos h hm hu.1 hu.2.le
  have h2 := (((hasDerivWithinAt_pgf h hu').1.rpow_const (p := κ) (Or.inl hpos.ne')).const_mul
    α).congr e1 (e1 u hu')
  have h3 : ψ₂ ν u = α * (ψ₁ ν u * κ * pgf id ν u ^ (κ - 1)) := h2.derivWithin (hud u hu')
  have h4 : pgf id ν u ^ (κ - 1) * pgf id ν u = pgf id ν u ^ κ := by
    rw [Real.rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne']
  calc ψ₂ ν u * pgf id ν u
      = κ * ψ₁ ν u * (α * (pgf id ν u ^ (κ - 1) * pgf id ν u)) := by rw [h3]; ring
    _ = κ * ψ₁ ν u ^ 2 := by rw [h4, ← e1 u hu']; ring

private lemma poissonType_of_identity (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hm : 0 < ψ₁ ν 1) (h0 : 0 < pgf id ν 0) {κ : ℝ} (hid : DegreeIdentity ν κ) :
    PoissonType ν (ψ₁ ν 1) κ := by
  have hpos (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < pgf id ν u :=
    h0.trans_le ((strictMonoOn_pgf h hm).monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1)
  let q : ℝ → ℝ := fun u => ψ₁ ν u * pgf id ν u ^ (-κ)
  have hq (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt q 0 (Set.Icc 0 1) u := by
    have h1 := (hasDerivWithinAt_psi_one h hu).1.mul
      ((hasDerivWithinAt_pgf h hu).1.rpow_const (p := -κ) (Or.inl (hpos u hu).ne'))
    refine h1.congr_deriv ?_
    have h2 : pgf id ν u ^ (-κ) = pgf id ν u ^ (-κ - 1) * pgf id ν u := by
      rw [Real.rpow_sub_one (hpos u hu).ne', div_mul_cancel₀ _ (hpos u hu).ne']
    have h3 := hid u hu
    rw [h2]
    linear_combination (pgf id ν u ^ (-κ - 1)) * h3
  have hconst := constant_of_derivWithin_zero (fun u hu => (hq u hu).differentiableWithinAt)
    fun u hu => (hq u ⟨hu.1, hu.2.le⟩).derivWithin
      (uniqueDiffOn_Icc (zero_lt_one' ℝ) u ⟨hu.1, hu.2.le⟩)
  intro u hu
  refine (hasDerivWithinAt_pgf h hu).1.congr_deriv ?_
  have h1 : q u = ψ₁ ν 1 := by
    rw [hconst u hu, ← hconst 1 ⟨zero_le_one, le_rfl⟩]
    simp [q]
  rw [← h1]
  simp only [q]
  rw [mul_assoc, ← Real.rpow_add (hpos u hu), neg_add_cancel, Real.rpow_zero, mul_one]

omit [IsProbabilityMeasure ν] in
/-- Closed forms for the generating function and its derivatives identify `ψ₁` and `ψ₂`. -/
private lemma identity_iff_of_forms {ψ f g : ℝ → ℝ}
    (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, pgf id ν u = ψ u)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (f u) u)
    (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g u) u) {κ₀ κ : ℝ}
    (hκ₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u * ψ u = κ₀ * f u ^ 2) (hf1 : f 1 ≠ 0) :
    DegreeIdentity ν κ ↔ κ = κ₀ := by
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have e1 (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : ψ₁ ν u = f u :=
    ((hf u hu).hasDerivWithinAt.congr h0 (h0 u hu)).derivWithin (hud u hu)
  have e2 (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : ψ₂ ν u = g u :=
    ((hg u hu).hasDerivWithinAt.congr e1 (e1 u hu)).derivWithin (hud u hu)
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · intro hid
    have h2 := hid 1 h1
    rw [e1 1 h1, e2 1 h1, h0 1 h1, hκ₀ 1 h1] at h2
    exact (mul_right_cancel₀ (pow_ne_zero 2 hf1) h2).symm
  · rintro rfl u hu
    rw [e1 u hu, e2 u hu, h0 u hu, hκ₀ u hu]

end Identity

private lemma pgf_binomial (n : ℕ) (p : unitInterval) (u : ℝ) :
    pgf id (binomial n p) u = (1 - p + p * u) ^ n := by
  rw [pgf, integral_binomial, add_comm (1 - (p : ℝ)), add_pow, ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, id_eq, mul_pow]
  ring

private lemma identity_binomial_iff {n : ℕ} {p : unitInterval} (hn : 0 < n) (hp : 0 < (p : ℝ))
    {κ : ℝ} : DegreeIdentity (binomial n p) κ ↔ κ = ((n : ℝ) - 1) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hlin (u : ℝ) : HasDerivAt (fun u : ℝ => 1 - (p : ℝ) + p * u) (p : ℝ) u := by
    simpa using ((hasDerivAt_id u).const_mul (p : ℝ)).const_add (1 - (p : ℝ))
  refine identity_iff_of_forms (f := fun u => n * (1 - p + p * u) ^ (n - 1) * p)
    (g := fun u => n * (((n - 1 : ℕ) : ℝ) * (1 - p + p * u) ^ (n - 1 - 1) * p) * p)
    (fun u _ => pgf_binomial n p u) (fun u _ => (hlin u).fun_pow n)
    (fun u _ => (((hlin u).fun_pow (n - 1)).const_mul (n : ℝ)).mul_const _) (fun u _ => ?_) ?_
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast at hn' ⊢
      field_simp
      ring
  · simp only [mul_one, sub_add_cancel, one_pow]
    exact mul_ne_zero hn' hp.ne'

private lemma pgf_poisson (rate : NNReal) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (poissonMeasure rate) u = Real.exp (rate * (u - 1)) := by
  rw [pgf_eq _ hu]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((rate : ℝ) * u)).mul_left (Real.exp (-rate))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  rw [show (rate : ℝ) * (u - 1) = -rate + rate * u by ring, ← h.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [poissonMeasure_real_singleton, mul_pow]
  ring

private lemma identity_poisson_iff {rate : NNReal} (hr : 0 < rate) {κ : ℝ} :
    DegreeIdentity (poissonMeasure rate) κ ↔ κ = 1 := by
  have hr' : (0 : ℝ) < rate := hr
  have hlin (u : ℝ) : HasDerivAt (fun u : ℝ => (rate : ℝ) * (u - 1)) (rate : ℝ) u := by
    simpa using ((hasDerivAt_id u).sub_const 1).const_mul (rate : ℝ)
  refine identity_iff_of_forms (f := fun u => Real.exp (rate * (u - 1)) * rate)
    (g := fun u => Real.exp (rate * (u - 1)) * rate * rate)
    (fun u hu => pgf_poisson rate hu) (fun u _ => (hlin u).exp)
    (fun u _ => (hlin u).exp.mul_const _) (fun u _ => by ring) ?_
  positivity

private lemma pgf_negBinomial {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    letI := isProbabilityMeasure_negBinomialMeasure hr
      (div_nonneg (mul_pos hr hp).le (sub_pos.2 hp1).le)
    pgf id (negBinomialMeasure r (r * p / (1 - p))) u = (1 - p) ^ r * (1 - p * u) ^ (-r) := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have hμ : 0 ≤ r * p / (1 - p) := div_nonneg (mul_pos hr hp).le hq.le
  let instLocalAuto1 := isProbabilityMeasure_negBinomialMeasure hr hμ
  have hpu : p * u < 1 := by nlinarith [hu.1, hu.2]
  have hq' : 0 < 1 - p * u := sub_pos.2 hpu
  have hμ' : 0 ≤ r * (p * u) / (1 - p * u) :=
    div_nonneg (mul_nonneg hr.le (mul_nonneg hp.le hu.1)) hq'.le
  have hform (s : ℝ) (hs : 0 < 1 - s) (k : ℕ) : negBinomialReal r (r * s / (1 - s)) k =
      (ascPochhammer ℝ k).eval r / k.factorial * (1 - s) ^ r * s ^ k := by
    have h1 : r / (r + r * s / (1 - s)) = 1 - s := by field_simp; ring
    have h2 : r * s / (1 - s) / (r + r * s / (1 - s)) = s := by field_simp; ring
    rw [negBinomialReal, h1, h2]
  have hsum := (hasSum_negBinomialReal hr hμ').mul_left ((1 - p) ^ r * (1 - p * u) ^ (-r))
  rw [mul_one] at hsum
  rw [pgf_eq _ hu, ← hsum.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [negBinomialMeasure_real_singleton hr hμ, hform p hq, hform (p * u) hq', mul_pow]
  have h3 : (1 - p * u) ^ (-r) * (1 - p * u) ^ r = 1 := by
    rw [← Real.rpow_add hq', neg_add_cancel, Real.rpow_zero]
  linear_combination (-(ascPochhammer ℝ k).eval r / k.factorial * (1 - p) ^ r * p ^ k * u ^ k) * h3

private lemma identity_negBinomial_iff {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) {κ : ℝ} :
    DegreeIdentity (negBinomialMeasure r (r * p / (1 - p))) κ ↔ κ = (r + 1) / r := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  let instLocalAuto2 :=
    isProbabilityMeasure_negBinomialMeasure hr (div_nonneg (mul_pos hr hp).le hq.le)
  have hpos (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - p * u := by nlinarith [hu.1, hu.2]
  have hlin (u : ℝ) : HasDerivAt (fun u : ℝ => 1 - p * u) (-p) u := by
    simpa using ((hasDerivAt_id u).const_mul p).const_sub 1
  have hr1 : -r * (-p) * (1 - p) ^ r ≠ 0 := by
    have := Real.rpow_pos_of_pos hq r
    have h2 : 0 < r * p * (1 - p) ^ r := by positivity
    linarith
  refine identity_iff_of_forms (ψ := fun u => (1 - p) ^ r * (1 - p * u) ^ (-r))
    (f := fun u => (1 - p) ^ r * (-p * -r * (1 - p * u) ^ (-r - 1)))
    (g := fun u => (1 - p) ^ r * (-p * -r * (-p * (-r - 1) * (1 - p * u) ^ (-r - 1 - 1))))
    (fun u hu => pgf_negBinomial hr hp hp1 hu)
    (fun u hu => ((hlin u).rpow_const (Or.inl (hpos u hu).ne')).const_mul _)
    (fun u hu => (((hlin u).rpow_const (Or.inl (hpos u hu).ne')).const_mul _).const_mul _)
    (fun u hu => ?_) ?_
  · have hL := (hpos u hu).ne'
    have e1 : (1 - p * u) ^ (-r) = (1 - p * u) ^ (-r - 1) * (1 - p * u) := by
      rw [Real.rpow_sub_one hL, div_mul_cancel₀ _ hL]
    rw [Real.rpow_sub_one hL (-r - 1), e1]
    field_simp
    ring
  · have h1 := Real.rpow_pos_of_pos hq r
    have h2 := Real.rpow_pos_of_pos (hpos 1 ⟨zero_le_one, le_rfl⟩) (-r - 1)
    have h3 : 0 < -p * -r := by nlinarith
    positivity

/-- A law whose generating function is `u ^ n` on `[0, 1]` is the point mass at `n`. -/
private lemma eq_dirac_of_pgf_eq_pow {ν : Measure ℕ} [IsProbabilityMeasure ν] {n : ℕ}
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, pgf id ν u = u ^ n) : ν = Measure.dirac n := by
  have hs (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : HasSum (fun k => ν.real {k} * u ^ k) (u ^ n) := by
    have hsum : Summable fun k => ν.real {k} * u ^ k := by
      refine Summable.of_nonneg_of_le
        (fun k => mul_nonneg (real_singleton_nonneg ν k) (pow_nonneg hu.1 k)) (fun k => ?_)
        (hasSum_real_singleton ν).summable
      exact mul_le_of_le_one_right (real_singleton_nonneg ν k) (pow_le_one₀ hu.1 hu.2)
    rw [← h u hu, pgf_eq ν hu]
    exact hsum.hasSum
  have hlow (k : ℕ) (hk : k < n) : ν.real {k} = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (real_singleton_nonneg ν k)
    let u := min ε 1
    have hu0 : 0 < u := lt_min hε one_pos
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0.le, min_le_right _ _⟩
    have h1 : ν.real {k} * u ^ k ≤ u ^ n := le_hasSum (hs u hu) k fun j _ =>
      mul_nonneg (real_singleton_nonneg ν j) (pow_nonneg hu.1 j)
    have h2 : u ^ n ≤ u * u ^ k := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hu.1 hu.2 hk
    have h3 := le_of_mul_le_mul_right (h1.trans h2) (pow_pos hu0 k)
    rw [zero_add]
    exact h3.trans (min_le_left _ _)
  have hn : ν.real {n} = 1 := by
    refine le_antisymm measureReal_le_one (le_of_forall_pos_le_add fun ε hε => ?_)
    let u := min ε 1
    have hu0 : 0 < u := lt_min hε one_pos
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0.le, min_le_right _ _⟩
    have h1 : HasSum (fun k => ν.real {k} * u ^ n * u + if k = n then ν.real {n} * u ^ n else 0)
        (1 * u ^ n * u + ν.real {n} * u ^ n) :=
      (((hasSum_real_singleton ν).mul_right _).mul_right _).add (hasSum_ite_eq n _)
    have h2 := hasSum_le (fun k => ?_) (hs u hu) h1
    · have h3 : u ^ n * 1 ≤ u ^ n * (u + ν.real {n}) := by linarith
      have h4 := le_of_mul_le_mul_left h3 (pow_pos hu0 n)
      linarith [min_le_left ε 1]
    · have hp := real_singleton_nonneg ν k
      have hun := pow_nonneg hu.1 n
      rcases lt_trichotomy k n with hk | rfl | hk
      · simp [hlow k hk, hk.ne]
      · have : 0 ≤ ν.real {k} * u ^ k * u := by positivity
        simp only [ite_true]
        linarith
      · rw [ite_eq_right hk.ne', add_zero, mul_assoc, ← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1 hu.2 hk) hp
  have hae : ∀ᵐ k ∂ν, k = n := by
    have h1 : ν {n}ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (measurableSet_singleton n)]
      exact (ENNReal.toReal_eq_one_iff _).1 hn
    exact h1
  have h2 : ν.map id = ν.map (fun _ => n) := Measure.map_congr hae
  rwa [Measure.map_id, Measure.map_const, measure_univ, one_smul] at h2

private lemma identity_dirac_iff {n : ℕ} (hn : 0 < n) {κ : ℝ} :
    DegreeIdentity (Measure.dirac n) κ ↔ κ = ((n : ℝ) - 1) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine identity_iff_of_forms (ψ := fun u => u ^ n) (f := fun u => n * u ^ (n - 1))
    (g := fun u => n * (((n - 1 : ℕ) : ℝ) * u ^ (n - 1 - 1))) (fun u _ => by simp [pgf])
    (fun u _ => hasDerivAt_pow n u) (fun u _ => (hasDerivAt_pow (n - 1) u).const_mul (n : ℝ))
    (fun u _ => ?_) (by simpa using hn')
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast at hn' ⊢
    field_simp
    ring

private lemma poissonType_dirac {n : ℕ} (hn : 0 < n) :
    PoissonType (Measure.dirac n) n (((n : ℝ) - 1) / n) := by
  intro u hu
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have e (y : ℝ) : pgf id (Measure.dirac n) y = y ^ n := by simp [pgf]
  have h1 : (u ^ n) ^ (((n : ℝ) - 1) / n) = u ^ (n - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1, mul_div_cancel₀ _ hn', ← Real.rpow_natCast,
      Nat.cast_sub hn, Nat.cast_one]
  rw [e, h1]
  exact ((hasDerivAt_pow n u).hasDerivWithinAt).congr (fun y _ => e y) (e u)

/-! ### Equivalence of the deterministic systems -/

section Systems

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private lemma eq_const_of_deriv_zero {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f 0 (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 :=
  constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun x hx => (hf x hx.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun x hx => (hf x hx.1).mono (Set.Ici_subset_Ici.2 hx.1)) t ⟨ht, le_rfl⟩

private lemma hasDerivWithinAt_pgf_comp (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    {θ : ℝ → ℝ} (hθ : ∀ t, 0 ≤ t → 0 < θ t ∧ θ t ≤ 1) {t θ' : ℝ} (ht : 0 ≤ t)
    (hd : HasDerivWithinAt θ θ' (Set.Ici 0) t) :
    HasDerivWithinAt (fun t => pgf id ν (θ t)) (ψ₁ ν (θ t) * θ') (Set.Ici 0) t ∧
      HasDerivWithinAt (fun t => ψ₁ ν (θ t)) (ψ₂ ν (θ t) * θ') (Set.Ici 0) t := by
  have hmaps : Set.MapsTo θ (Set.Ici 0) (Set.Icc 0 1) := fun s hs => ⟨(hθ s hs).1.le, (hθ s hs).2⟩
  exact ⟨(hasDerivWithinAt_pgf h (hmaps ht)).1.comp t hd hmaps,
    (hasDerivWithinAt_psi_one h (hmaps ht)).1.comp t hd hmaps⟩

private lemma closedPairwise_edgePairs (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hm : 0 < ψ₁ ν 1) {κ β γ s₀ : ℝ} (hid : DegreeIdentity ν κ) (hs : 0 < s₀)
    {e : EdgeCurve} (he : EdgeBased ν β γ s₀ e) :
    ClosedPairwise κ β γ s₀ (ψ₁ ν 1) (edgePairs ν s₀ e) := by
  obtain ⟨h1, h2, h3, h4⟩ := he
  have hθ (t : ℝ) (ht : 0 ≤ t) : 0 < e.θ t ∧ e.θ t ≤ 1 := ⟨(h4 t ht).1, (h4 t ht).2.1⟩
  refine ⟨⟨?_, ?_, ?_, h3, fun t ht => ?_⟩, fun t ht => ?_⟩
  · simp [edgePairs, h1]
  · simp only [edgePairs, h1]
    field_simp
  · simp only [edgePairs, h1, h2]
    ring
  · obtain ⟨a1, a2, a3, a4, -⟩ := h4 t ht
    have b1 := pgf_pos h hm a1 a2
    have b2 := psi_one_pos h hm a1 a2
    exact ⟨mul_pos hs b1, by simp only [edgePairs]; positivity,
      by simp only [edgePairs]; positivity, a4⟩
  · obtain ⟨a1, a2, a3, a4, d1, d2, d3⟩ := h4 t ht
    have b1 := pgf_pos h hm a1 a2
    have b2 := psi_one_pos h hm a1 a2
    obtain ⟨c1, c2⟩ := hasDerivWithinAt_pgf_comp h hθ ht d1
    have hid' := hid (e.θ t) ⟨a1.le, a2⟩
    have hne : s₀ * pgf id ν (e.θ t) ≠ 0 := (mul_pos hs b1).ne'
    have hψ : κ * ψ₁ ν (e.θ t) ^ 2 / pgf id ν (e.θ t) = ψ₂ ν (e.θ t) := by
      rw [← hid', mul_div_cancel_right₀ _ b1.ne']
    have k1 : κ * (s₀ ^ 2 * ψ₁ ν (e.θ t) ^ 2 / ψ₁ ν 1) * (s₀ * ψ₁ ν (e.θ t) * e.φI t) /
        (s₀ * pgf id ν (e.θ t)) = s₀ ^ 2 * ψ₁ ν (e.θ t) * e.φI t * ψ₂ ν (e.θ t) / ψ₁ ν 1 := by
      rw [← hψ]; field_simp
    have k2 : κ * (s₀ * ψ₁ ν (e.θ t) * e.φI t) * (s₀ * ψ₁ ν (e.θ t) * e.φI t) /
        (s₀ * pgf id ν (e.θ t)) = s₀ * e.φI t ^ 2 * ψ₂ ν (e.θ t) := by
      rw [← hψ]; field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (c1.const_mul s₀).congr_deriv (by simp only [edgePairs]; ring)
    · refine ((c2.const_mul s₀).mul d2).congr_deriv ?_
      simp only [edgePairs, closureTerm, ite_eq_right hne, k1, k2]
      field_simp
      ring
    · refine (((c2.fun_pow 2).const_mul (s₀ ^ 2)).div_const (ψ₁ ν 1)).congr_deriv ?_
      simp only [edgePairs, closureTerm, ite_eq_right hne, k1]
      field_simp
      norm_num
      ring
    · exact d3.congr_deriv (by simp only [edgePairs]; ring)

/-- The conserved form of the infectious edge density of the edge-based system. -/
private noncomputable def edgeRoot (ν : Measure ℕ) (β γ s₀ θ : ℝ) : ℝ :=
  θ - s₀ * ψ₁ ν θ / ψ₁ ν 1 - γ / β * (1 - θ)

private lemma exists_edgeBased (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hm : 0 < ψ₁ ν 1) {β γ s₀ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s₀ ∧ s₀ < 1) :
    ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e := by
  let F := edgeRoot ν β γ s₀
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hFd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt F (1 - s₀ * ψ₂ ν u / ψ₁ ν 1 + γ / β) (Set.Icc 0 1) u := by
    have := (((hasDerivWithinAt_id u (Set.Icc (0 : ℝ) 1)).sub
      (((hasDerivWithinAt_psi_one h hu).1.const_mul s₀).div_const (ψ₁ ν 1))).sub
      (((hasDerivWithinAt_id u (Set.Icc (0 : ℝ) 1)).const_sub 1).const_mul (γ / β)))
    exact this.congr_deriv (by ring)
  have hFc : ContinuousOn F (Set.Icc 0 1) := fun u hu => (hFd u hu).continuousWithinAt
  have hF1 : F 1 = 1 - s₀ := by simp [F, edgeRoot, hm.ne']
  have hF0 : F 0 < 0 := by
    have h1 : 0 ≤ ψ₁ ν 0 := by
      rw [(hasDerivWithinAt_pgf h h0I).2]
      exact tsum_nonneg fun k => mul_nonneg (real_singleton_nonneg ν k)
        (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg le_rfl _))
    have h2 : 0 ≤ s₀ * ψ₁ ν 0 / ψ₁ ν 1 := div_nonneg (mul_nonneg hs.1.le h1) hm.le
    have h3 : 0 < γ / β := div_pos hγ hβ
    simp only [F, edgeRoot]
    linarith
  -- the largest root of `F`
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ∩ F ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hFc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hne : (Set.Icc (0 : ℝ) 1 ∩ F ⁻¹' {0}).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc zero_le_one hFc
      (⟨hF0.le, by rw [hF1]; linarith [hs.2]⟩ : (0 : ℝ) ∈ Set.Icc (F 0) (F 1))
    exact ⟨z, hz, hz'⟩
  obtain ⟨z, ⟨hz, hz0⟩, hzmax⟩ := hcomp.exists_isGreatest hne
  have hz0' : F z = 0 := hz0
  have hzpos : 0 < z := hz.1.lt_of_ne fun h' => by rw [← h'] at hz0'; exact hF0.ne hz0'
  have hsub : Set.Icc z 1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_left hz.1
  have hFnn (u : ℝ) (hu : u ∈ Set.Icc z 1) : 0 ≤ F u := by
    by_contra! hlt
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hu.2 (hFc.mono (Set.Icc_subset_Icc_left
      (hz.1.trans hu.1))) (⟨hlt.le, by rw [hF1]; linarith [hs.2]⟩ :
        (0 : ℝ) ∈ Set.Icc (F u) (F 1))
    have h1 := hzmax ⟨⟨(hz.1.trans hu.1).trans hw.1, hw.2⟩, hw0⟩
    have h2 : u = z := le_antisymm (hw.1.trans h1) hu.1
    rw [h2, hz0'] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (f := fun u => 1 - s₀ * ψ₂ ν u / ψ₁ ν 1 + γ / β)
    (((continuousOn_const.sub ((continuousOn_const.mul (continuousOn_psi_two h)).div_const _)).add
      continuousOn_const))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0I)
  have hlip : LipschitzOnWith ⟨β * C, by positivity⟩ (fun u => -β * F u) (Set.Icc z 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hFd hC
      (hsub hy) (hsub hx)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_neg, abs_of_pos hβ]
    simp only [Real.norm_eq_abs] at h1
    calc β * |F x - F y| ≤ β * (C * |x - y|) := mul_le_mul_of_nonneg_left h1 hβ.le
      _ = β * C * |x - y| := by ring
  obtain ⟨θ, hθ0, hθI, hθd⟩ := MathlibExt.Analysis.ODE.exists_forall_hasDerivAt_mem_Icc hz.2 hlip
    (by simp [hz0']) (by rw [hF1]; nlinarith [hs.2]) 0 (⟨hz.2, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc z 1)
  have hθ (t : ℝ) (ht : 0 ≤ t) : 0 < θ t ∧ θ t ≤ 1 :=
    ⟨hzpos.trans_le (hθI t ht).1, (hθI t ht).2⟩
  have hmaps : Set.MapsTo θ (Set.Ici 0) (Set.Icc 0 1) := fun t ht => hsub (hθI t ht)
  have hθc : ContinuousOn θ (Set.Ici 0) := fun t ht => (hθd t ht).continuousAt.continuousWithinAt
  -- the infectious density by variation of constants
  let g : ℝ → ℝ := fun t => β * s₀ * ψ₁ ν (θ (max t 0)) * F (θ (max t 0))
  have hmax : Continuous fun t : ℝ => θ (max t 0) :=
    hθc.comp_continuous (by fun_prop) fun t => le_max_right t 0
  have hg : Continuous g :=
    (continuous_const.mul ((continuousOn_psi_one h).comp_continuous hmax
      fun t => hmaps (le_max_right t 0))).mul
      (hFc.comp_continuous hmax fun t => hmaps (le_max_right t 0))
  have hg0 (t : ℝ) : 0 ≤ g t := by
    have h1 := hθI (max t 0) (le_max_right t 0)
    have h2 := psi_one_pos h hm (hzpos.trans_le h1.1) h1.2
    have h3 := hFnn _ h1
    have := hs.1
    positivity
  let G : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, Real.exp (γ * r) * g r
  have hint : Continuous fun r => Real.exp (γ * r) * g r := by fun_prop
  have hG (t : ℝ) : HasDerivAt G (Real.exp (γ * t) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable 0 t)
      (hint.stronglyMeasurableAtFilter _ _) hint.continuousAt
  let i : ℝ → ℝ := fun t => Real.exp (-γ * t) * (1 - s₀ + G t)
  have hi (t : ℝ) : HasDerivAt i (g t - γ * i t) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-γ * t)) (Real.exp (-γ * t) * (-γ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-γ)).exp
    refine (h1.mul ((hG t).const_add (1 - s₀))).congr_deriv ?_
    have h2 : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [i]
    linear_combination g t * h2
  refine ⟨⟨θ, fun t => F (θ t), i⟩, hθ0, ?_, ?_, fun t ht => ?_⟩
  · simp only [hθ0, hF1]
  · simp [i, G]
  · have hφ : HasDerivWithinAt θ (-β * F (θ t)) (Set.Ici 0) t := (hθd t ht).hasDerivWithinAt
    refine ⟨(hθ t ht).1, (hθ t ht).2, hFnn _ (hθI t ht), ?_, hφ, ?_, ?_⟩
    · refine mul_nonneg (Real.exp_pos _).le (add_nonneg (by linarith [hs.2]) ?_)
      exact intervalIntegral.integral_nonneg ht fun r _ => mul_nonneg (Real.exp_pos _).le (hg0 r)
    · refine ((hFd _ (hmaps ht)).comp t hφ hmaps).congr_deriv ?_
      field_simp
      ring
    · refine (hi t).hasDerivWithinAt.congr_deriv ?_
      simp only [g, max_eq_left ht]

private lemma closedPairwise_unique {κ β γ s₀ μ : ℝ} {x y : PairCurve}
    (hx : ClosedPairwise κ β γ s₀ μ x) (hy : ClosedPairwise κ β γ s₀ μ y) : SamePairs x y := by
  let v : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun q =>
    (-β * q.2.2.1, -2 * β * (κ * q.2.1 * q.2.2.1 / q.1),
      β * (κ * q.2.1 * q.2.2.1 / q.1 - κ * q.2.2.1 * q.2.2.1 / q.1) - (β + γ) * q.2.2.1,
      β * q.2.2.1 - γ * q.2.2.2)
  let c : PairCurve → ℝ → ℝ × ℝ × ℝ × ℝ := fun x t => (x.s t, x.ss t, x.si t, x.i t)
  have hd (x : PairCurve) (hx : ClosedPairwise κ β γ s₀ μ x) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (c x) (v (c x t)) (Set.Ici 0) t := by
    obtain ⟨h1, h2, h3, h4⟩ := hx.2 t ht
    have hs := (hx.1.2.2.2.2 t ht).1.ne'
    simp only [closureTerm, ite_eq_right hs] at h2 h3
    exact h1.prodMk (h3.prodMk (h2.prodMk h4))
  intro t ht
  have hcc (x : PairCurve) (hx : ClosedPairwise κ β γ s₀ μ x) : ContinuousOn (c x) (Set.Icc 0 t) :=
    fun r hr => (hd x hx r hr.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  let S := c x '' Set.Icc 0 t ∪ c y '' Set.Icc 0 t
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn (hcc x hx)).union
      (isCompact_Icc.image_of_continuousOn (hcc y hy))
  have hSpos : ∀ q ∈ S, q.1 ≠ 0 := by
    rintro q (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact (hx.1.2.2.2.2 r hr.1).1.ne'
    · exact (hy.1.2.2.2.2 r hr.1).1.ne'
  have hloc : LocallyLipschitzOn S v := by
    intro q hq
    have h1 := hSpos q hq
    have h2 : ContDiffAt ℝ 1 v q := by
      have a1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => κ * q.2.1 * q.2.2.1 / q.1) q :=
        ContDiffAt.div (by fun_prop) (by fun_prop) h1
      have a2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => κ * q.2.2.1 * q.2.2.1 / q.1) q :=
        ContDiffAt.div (by fun_prop) (by fun_prop) h1
      fun_prop
    obtain ⟨K, U, hU, hK⟩ := h2.exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS hloc
  have key := ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => S)
    (a := 0) (b := t) (fun _ _ => hK) (hcc x hx)
    (fun r hr => (hd x hx r hr.1).mono (Set.Ici_subset_Ici.2 hr.1))
    (fun r hr => Or.inl ⟨r, Set.Ico_subset_Icc_self hr, rfl⟩) (hcc y hy)
    (fun r hr => (hd y hy r hr.1).mono (Set.Ici_subset_Ici.2 hr.1))
    (fun r hr => Or.inr ⟨r, Set.Ico_subset_Icc_self hr, rfl⟩) (by
      obtain ⟨a1, a2, a3, a4, -⟩ := hx.1
      obtain ⟨b1, b2, b3, b4, -⟩ := hy.1
      simp only [c, a1, a2, a3, a4, b1, b2, b3, b4]) ⟨ht, le_rfl⟩
  simp only [c, Prod.mk.injEq] at key
  exact key

private lemma closedPairwise_congr {κ β γ s₀ μ : ℝ} {x y : PairCurve} (hxy : SamePairs x y)
    (hy : ClosedPairwise κ β γ s₀ μ y) : ClosedPairwise κ β γ s₀ μ x := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, b⟩ := hy
  obtain ⟨c1, c2, c3, c4⟩ := hxy 0 le_rfl
  refine ⟨⟨c1.trans a1, c2.trans a2, c3.trans a3, c4.trans a4, fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨e1, e2, e3, e4⟩ := hxy t ht
    rw [e1, e2, e3, e4]
    exact a5 t ht
  · obtain ⟨e1, e2, e3, e4⟩ := hxy t ht
    obtain ⟨d1, d2, d3, d4⟩ := b t ht
    simp only [e1, e2, e3, e4]
    exact ⟨d1.congr (fun r hr => (hxy r hr).1) e1, d2.congr (fun r hr => (hxy r hr).2.2.1) e3,
      d3.congr (fun r hr => (hxy r hr).2.1) e2, d4.congr (fun r hr => (hxy r hr).2.2.2) e4⟩

private lemma closedPairwise_iff_edgeBased (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hm : 0 < ψ₁ ν 1) {κ β γ s₀ : ℝ} (hid : DegreeIdentity ν κ) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : 0 < s₀ ∧ s₀ < 1) (x : PairCurve) : ClosedPairwise κ β γ s₀ (ψ₁ ν 1) x ↔
      ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e ∧ SamePairs x (edgePairs ν s₀ e) := by
  constructor
  · intro hx
    obtain ⟨e, he⟩ := exists_edgeBased h hm hβ hγ hs
    exact ⟨e, he, closedPairwise_unique hx (closedPairwise_edgePairs h hm hid hs.1 he)⟩
  · rintro ⟨e, he, hxe⟩
    exact closedPairwise_congr hxe (closedPairwise_edgePairs h hm hid hs.1 he)

private lemma volz_edgeVolz (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) (hm : 0 < ψ₁ ν 1)
    {β γ s₀ : ℝ} (hs : 0 < s₀) {e : EdgeCurve} (he : EdgeBased ν β γ s₀ e) :
    Volz ν β γ s₀ (edgeVolz ν s₀ e) := by
  obtain ⟨h1, h2, h3, h4⟩ := he
  have hθ (t : ℝ) (ht : 0 ≤ t) : 0 < e.θ t ∧ e.θ t ≤ 1 := ⟨(h4 t ht).1, (h4 t ht).2.1⟩
  refine ⟨h1, ?_, ?_, h3, fun t ht => ?_⟩
  · simp only [edgeVolz, h1]
    field_simp
  · simp [edgeVolz, h1, h2]
  · obtain ⟨a1, a2, a3, a4, d1, d2, d3⟩ := h4 t ht
    have b2 := psi_one_pos h hm a1 a2
    obtain ⟨-, c2⟩ := hasDerivWithinAt_pgf_comp h hθ ht d1
    refine ⟨a1, a2, by simp only [edgeVolz]; positivity, by simp only [edgeVolz]; positivity, a4,
      ?_, ?_, ?_, ?_⟩
    · exact d1.congr_deriv (by simp only [edgeVolz]; field_simp)
    · refine ((c2.const_mul s₀).fun_div (d1.const_mul (ψ₁ ν 1)) (by positivity)).congr_deriv ?_
      simp only [edgeVolz]
      field_simp
      ring
    · refine (d2.fun_div d1 a1.ne').congr_deriv ?_
      simp only [edgeVolz]
      field_simp
      ring
    · refine d3.congr_deriv ?_
      simp only [edgeVolz]
      field_simp

private lemma edgeBased_of_volz (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) (hm : 0 < ψ₁ ν 1)
    {β γ s₀ : ℝ} {v : VolzCurve} (hv : Volz ν β γ s₀ v) :
    ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e ∧ SameVolz v (edgeVolz ν s₀ e) := by
  obtain ⟨h1, h2, h3, h3', h4⟩ := hv
  have hθ (t : ℝ) (ht : 0 ≤ t) : 0 < v.θ t ∧ v.θ t ≤ 1 := ⟨(h4 t ht).1, (h4 t ht).2.1⟩
  -- the susceptible neighbour probability is a function of `θ`
  have hpS (t : ℝ) (ht : 0 ≤ t) : v.pS t = s₀ * ψ₁ ν (v.θ t) / (ψ₁ ν 1 * v.θ t) := by
    have hd (r : ℝ) (hr : 0 ≤ r) :
        HasDerivWithinAt (fun t => v.pS t * v.θ t / ψ₁ ν (v.θ t)) 0 (Set.Ici 0) r := by
      obtain ⟨a1, a2, a3, a4, a5, d1, d2, d3, d4⟩ := h4 r hr
      have b2 := psi_one_pos h hm a1 a2
      obtain ⟨-, c2⟩ := hasDerivWithinAt_pgf_comp h hθ hr d1
      refine ((d2.fun_mul d1).fun_div c2 b2.ne').congr_deriv ?_
      field_simp
      ring
    have h5 := eq_const_of_deriv_zero hd ht
    simp only [h1, h2, mul_one] at h5
    have b1 := (hθ t ht).1
    have b2 := psi_one_pos h hm b1 (hθ t ht).2
    rw [div_eq_div_iff b2.ne' hm.ne'] at h5
    rw [eq_div_iff (mul_pos hm b1).ne']
    linarith
  refine ⟨⟨v.θ, fun t => v.θ t * v.pI t, v.i⟩, ⟨h1, by simp [h1, h3], h3', fun t ht => ?_⟩,
    fun t ht => ⟨rfl, hpS t ht, ?_, rfl⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, d1, d2, d3, d4⟩ := h4 t ht
    have b2 := psi_one_pos h hm a1 a2
    refine ⟨a1, a2, mul_nonneg a1.le a4, a5, d1.congr_deriv (by ring), ?_, ?_⟩
    · refine (d1.fun_mul d3).congr_deriv ?_
      rw [hpS t ht]
      field_simp
      ring
    · exact d4.congr_deriv (by ring)
  · simp only [edgeVolz]
    rw [mul_div_cancel_left₀ _ (hθ t ht).1.ne']

omit [IsProbabilityMeasure ν] in
private lemma volz_congr {β γ s₀ : ℝ} {v w : VolzCurve} (hvw : SameVolz v w)
    (hw : Volz ν β γ s₀ w) : Volz ν β γ s₀ v := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hw
  obtain ⟨b1, b2, b3, b4⟩ := hvw 0 le_rfl
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun t ht => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := hvw t ht
  obtain ⟨e1, e2, e3, e4, e5, d1, d2, d3, d4⟩ := a5 t ht
  rw [c1, c2, c3, c4]
  exact ⟨e1, e2, e3, e4, e5, d1.congr (fun r hr => (hvw r hr).1) c1,
    d2.congr (fun r hr => (hvw r hr).2.1) c2, d3.congr (fun r hr => (hvw r hr).2.2.1) c3,
    d4.congr (fun r hr => (hvw r hr).2.2.2) c4⟩

private lemma dsa_edgeDSA (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) (hm : 0 < ψ₁ ν 1)
    {β γ s₀ : ℝ} (hs : 0 < s₀) {e : EdgeCurve} (he : EdgeBased ν β γ s₀ e) :
    DSA ν β γ s₀ (edgeDSA ν s₀ e) := by
  obtain ⟨h1, h2, h3, h4⟩ := he
  have hθ (t : ℝ) (ht : 0 ≤ t) : 0 < e.θ t ∧ e.θ t ≤ 1 := ⟨(h4 t ht).1, (h4 t ht).2.1⟩
  refine ⟨h1, ?_, ?_, ?_, h3, fun t ht => ?_⟩
  · simp only [edgeDSA, h1]
    field_simp
  · simp only [edgeDSA, h1, h2]
    ring
  · simp [edgeDSA, h1]
  · obtain ⟨a1, a2, a3, a4, d1, d2, d3⟩ := h4 t ht
    have b1 := pgf_pos h hm a1 a2
    have b2 := psi_one_pos h hm a1 a2
    obtain ⟨c1, c2⟩ := hasDerivWithinAt_pgf_comp h hθ ht d1
    refine ⟨a1, a2, mul_pos hs b1, by simp only [edgeDSA]; positivity,
      by simp only [edgeDSA]; positivity, a4, ?_, ?_, ?_, ?_, ?_⟩
    · exact d1.congr_deriv (by simp only [edgeDSA]; field_simp)
    · refine (((c2.fun_pow 2).const_mul (s₀ ^ 2)).div_const (ψ₁ ν 1)).congr_deriv ?_
      simp only [edgeDSA]
      field_simp
      norm_num
      ring
    · refine ((c2.const_mul s₀).fun_mul d2).congr_deriv ?_
      simp only [edgeDSA]
      field_simp
      ring
    · exact (c1.const_mul s₀).congr_deriv (by simp only [edgeDSA]; ring)
    · exact d3.congr_deriv (by simp only [edgeDSA]; ring)

private lemma edgeBased_of_dsa (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) (hm : 0 < ψ₁ ν 1)
    {β γ s₀ : ℝ} (hs : 0 < s₀) {z : DSACurve} (hz : DSA ν β γ s₀ z) :
    ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e ∧ SameDSA z (edgeDSA ν s₀ e) := by
  obtain ⟨h1, h2, h3, h3', h3'', h4⟩ := hz
  have hθ (t : ℝ) (ht : 0 ≤ t) : 0 < z.xθ t ∧ z.xθ t ≤ 1 := ⟨(h4 t ht).1, (h4 t ht).2.1⟩
  have hSS (t : ℝ) (ht : 0 ≤ t) : z.xSS t = s₀ ^ 2 * ψ₁ ν (z.xθ t) ^ 2 / ψ₁ ν 1 := by
    have hd (r : ℝ) (hr : 0 ≤ r) :
        HasDerivWithinAt (fun t => z.xSS t / ψ₁ ν (z.xθ t) ^ 2) 0 (Set.Ici 0) r := by
      obtain ⟨a1, a2, a3, a4, a5, a6, d1, d2, d3, d4, d5⟩ := h4 r hr
      have b2 := psi_one_pos h hm a1 a2
      obtain ⟨-, c2⟩ := hasDerivWithinAt_pgf_comp h hθ hr d1
      refine (d2.fun_div (c2.fun_pow 2) (by positivity)).congr_deriv ?_
      field_simp
      norm_num
    have h5 := eq_const_of_deriv_zero hd ht
    simp only [h1, h2] at h5
    have b2 := psi_one_pos h hm (hθ t ht).1 (hθ t ht).2
    rw [div_eq_iff (by positivity)] at h5
    rw [h5]
    field_simp
  have hS (t : ℝ) (ht : 0 ≤ t) : z.xS t = s₀ * pgf id ν (z.xθ t) := by
    have hd (r : ℝ) (hr : 0 ≤ r) :
        HasDerivWithinAt (fun t => z.xS t - s₀ * pgf id ν (z.xθ t)) 0 (Set.Ici 0) r := by
      obtain ⟨a1, a2, a3, a4, a5, a6, d1, d2, d3, d4, d5⟩ := h4 r hr
      have b2 := psi_one_pos h hm a1 a2
      obtain ⟨c1, -⟩ := hasDerivWithinAt_pgf_comp h hθ hr d1
      refine (d4.fun_sub (c1.const_mul s₀)).congr_deriv ?_
      field_simp
      ring
    have h5 := eq_const_of_deriv_zero hd ht
    simp only [h1, h3', pgf_one, mul_one, sub_self] at h5
    linarith
  refine ⟨⟨z.xθ, fun t => z.xSI t / (s₀ * ψ₁ ν (z.xθ t)), z.xI⟩, ⟨h1, ?_, h3'', fun t ht => ?_⟩,
    fun t ht => ⟨rfl, hSS t ht, ?_, hS t ht, rfl⟩⟩
  · simp only [h1, h3]
    field_simp
  · obtain ⟨a1, a2, a3, a4, a5, a6, d1, d2, d3, d4, d5⟩ := h4 t ht
    have b2 := psi_one_pos h hm a1 a2
    obtain ⟨-, c2⟩ := hasDerivWithinAt_pgf_comp h hθ ht d1
    refine ⟨a1, a2, by positivity, a6, d1.congr_deriv (by ring), ?_, ?_⟩
    · refine (d3.fun_div (c2.const_mul s₀) (by positivity)).congr_deriv ?_
      rw [hSS t ht]
      field_simp
      ring
    · exact d5.congr_deriv (by field_simp)
  · have b2 := psi_one_pos h hm (hθ t ht).1 (hθ t ht).2
    simp only [edgeDSA]
    field_simp

omit [IsProbabilityMeasure ν] in
private lemma dsa_congr {β γ s₀ : ℝ} {v w : DSACurve} (hvw : SameDSA v w)
    (hw : DSA ν β γ s₀ w) : DSA ν β γ s₀ v := by
  obtain ⟨a1, a2, a3, a4, a4', a5⟩ := hw
  obtain ⟨b1, b2, b3, b4, b5⟩ := hvw 0 le_rfl
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a4', fun t ht => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := hvw t ht
  obtain ⟨e1, e2, e3, e4, e5, e6, d1, d2, d3, d4, d5⟩ := a5 t ht
  rw [c1, c2, c3, c4, c5]
  exact ⟨e1, e2, e3, e4, e5, e6, d1.congr (fun r hr => (hvw r hr).1) c1,
    d2.congr (fun r hr => (hvw r hr).2.1) c2, d3.congr (fun r hr => (hvw r hr).2.2.1) c3,
    d4.congr (fun r hr => (hvw r hr).2.2.2.1) c4, d5.congr (fun r hr => (hvw r hr).2.2.2.2) c5⟩

private lemma equivalentSystems_of_identity (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hm : 0 < ψ₁ ν 1) {κ β γ s₀ : ℝ} (hid : DegreeIdentity ν κ) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : 0 < s₀ ∧ s₀ < 1) : EquivalentSystems ν κ β γ s₀ := by
  have key := closedPairwise_iff_edgeBased h hm hid hβ hγ hs
  refine ⟨key, fun v => ⟨edgeBased_of_volz h hm, ?_⟩, fun x => ?_,
    fun z => ⟨edgeBased_of_dsa h hm hs.1, ?_⟩⟩
  · rintro ⟨e, he, hve⟩
    exact volz_congr hve (volz_edgeVolz h hm hs.1 he)
  · rw [key x]
    constructor
    · rintro ⟨e, he, hxe⟩
      exact ⟨edgeDSA ν s₀ e, dsa_edgeDSA h hm hs.1 he, hxe⟩
    · rintro ⟨z, hz, hxz⟩
      obtain ⟨e, he, hze⟩ := edgeBased_of_dsa h hm hs.1 hz
      refine ⟨e, he, fun t ht => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := hxz t ht
      obtain ⟨-, b2, b3, b4, b5⟩ := hze t ht
      exact ⟨a1.trans b4, a2.trans b2, a3.trans b3, a4.trans b5⟩
  · rintro ⟨e, he, hze⟩
    exact dsa_congr hze (dsa_edgeDSA h hm hs.1 he)

end Systems

/-! ### The generator of the epidemic -/

section Generator

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row vector `μ exp (t Q)`. -/
private noncomputable def evolve (Q : Matrix ι ι ℝ) (μ : ι → ℝ) (t : ℝ) (y : ι) : ℝ :=
  ∑ x, μ x * ctmcTransition Q t x y

private lemma evolve_zero (Q : Matrix ι ι ℝ) (μ : ι → ℝ) (y : ι) : evolve Q μ 0 y = μ y := by
  simp [evolve, Matrix.one_apply]

private lemma evolve_nonneg {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {μ : ι → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) {t : ℝ} (ht : 0 ≤ t) (y : ι) : 0 ≤ evolve Q μ t y :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (hQ.ctmcTransition_nonneg ht x y)

private lemma hasDerivAt_evolve (Q : Matrix ι ι ℝ) (μ g : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ∑ y, evolve Q μ t y * g y)
      (∑ y, evolve Q μ t y * ∑ z, Q y z * g z) t := by
  have h1 (x y : ι) : HasDerivAt (fun t => ctmcTransition Q t x y)
      ((ctmcTransition Q t * Q) x y) t :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_ctmcTransition_forward Q t) x) y
  have h2 : HasDerivAt (fun t => ∑ y, evolve Q μ t y * g y)
      (∑ y, (∑ x, μ x * (ctmcTransition Q t * Q) x y) * g y) t :=
    HasDerivAt.fun_sum fun y _ =>
      (HasDerivAt.fun_sum fun x _ => (h1 x y).const_mul (μ x)).mul_const (g y)
  refine h2.congr_deriv ?_
  simp only [evolve, Matrix.mul_apply, sum_mul, mul_sum]
  calc ∑ y, ∑ x, ∑ z, μ x * (ctmcTransition Q t x z * Q z y) * g y
      = ∑ x, ∑ z, ∑ y, μ x * (ctmcTransition Q t x z * Q z y) * g y := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ z, ∑ x, ∑ y, μ x * (ctmcTransition Q t x z * Q z y) * g y := sum_comm
    _ = ∑ z, ∑ y, ∑ x, μ x * ctmcTransition Q t x z * (Q z y * g y) := by
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

private lemma sum_evolve {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (μ : ι → ℝ) (t : ℝ) :
    ∑ y, evolve Q μ t y = ∑ x, μ x := by
  simp only [evolve]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← mul_sum, hQ.sum_ctmcTransition, mul_one]

/-- If the generator satisfies `Q g ≤ R g`, then `exp (t Q) g ≤ exp (R t) g`. -/
private lemma sum_transition_le {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {g : ι → ℝ} {R : ℝ}
    (hg : ∀ y, ∑ z, Q y z * g z ≤ R * g y) (x : ι) {t : ℝ} (ht : 0 ≤ t) :
    ∑ y, ctmcTransition Q t x y * g y ≤ Real.exp (R * t) * g x := by
  let μ : ι → ℝ := fun z => if z = x then 1 else 0
  have hμ (z : ι) : 0 ≤ μ z := by simp only [μ]; split <;> norm_num
  have he (s : ℝ) (y : ι) : evolve Q μ s y = ctmcTransition Q s x y := by simp [evolve, μ]
  let u : ℝ → ℝ := fun s => Real.exp (-R * s) * ∑ y, evolve Q μ s y * g y
  have hu (s : ℝ) : HasDerivAt u (Real.exp (-R * s) *
      (∑ y, evolve Q μ s y * (∑ z, Q y z * g z - R * g y))) s := by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-R * s)) (Real.exp (-R * s) * (-R)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-R)).exp
    refine (h1.mul (hasDerivAt_evolve Q μ g s)).congr_deriv ?_
    simp only [mul_sub, sum_sub_distrib, mul_left_comm _ R, ← mul_sum]
    ring
  have hanti : AntitoneOn u (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hu s).continuousAt.continuousWithinAt)
      (fun s _ => (hu s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hu s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sum_nonpos fun y _ => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (evolve_nonneg hQ hμ (Set.mem_Ioi.1 hs).le y)
      (sub_nonpos.2 (hg y))
  have h1 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [u, he, mul_zero, Real.exp_zero, one_mul, ctmcTransition_zero, Matrix.one_apply] at h1
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (R * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show R * t + -R * t = 0 by ring, Real.exp_zero, one_mul] at h2

end Generator

section Rates

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

/-- The state of the partner of the half-edge `h`. -/
private def partner (p : Matching d) (x : Fin N → Fin 3) (h : HalfEdge d) : Fin 3 := x (p.1 h).1

/-- The number of half-edges at `v` matched to an infectious vertex. -/
private def infNbr (p : Matching d) (x : Fin N → Fin 3) (v : Fin N) : ℝ :=
  ∑ h : HalfEdge d, if h.1 = v ∧ partner p x h = 1 then 1 else 0

private lemma infNbr_eq (p : Matching d) (x : Fin N → Fin 3) (v : Fin N) :
    (∑ j, if x j = 1 then (mult p v j : ℝ) else 0) = infNbr p x v := by
  have h1 (j : Fin N) : (if x j = 1 then (mult p v j : ℝ) else 0) =
      ∑ h : HalfEdge d,
        if (p.1 h).1 = j then (if h.1 = v ∧ x j = 1 then (1 : ℝ) else 0) else 0 := by
    rw [mult, card_filter]
    push_cast
    split_ifs with hj
    · refine sum_congr rfl fun h _ => ?_
      by_cases h1 : h.1 = v <;> by_cases h2 : (p.1 h).1 = j <;> simp [h1, h2, hj]
    · symm
      refine sum_eq_zero fun h _ => ?_
      simp [hj]
  rw [sum_congr rfl fun j _ => h1 j, sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  by_cases h' : h.1 = v ∧ x (p.1 h).1 = 1 <;> simp [partner, h']

private lemma infNbr_nonneg (p : Matching d) (x : Fin N → Fin 3) (v : Fin N) : 0 ≤ infNbr p x v :=
  sum_nonneg fun h _ => by split <;> norm_num

private lemma sum_halfEdge_eq (v : Fin N) :
    (∑ h : HalfEdge d, if h.1 = v then (1 : ℝ) else 0) = d v := by
  rw [Fintype.sum_sigma, sum_eq_single v (fun w _ hw => by simp [hw]) (by simp)]
  simp

private lemma infNbr_le (p : Matching d) (x : Fin N → Fin 3) (v : Fin N) : infNbr p x v ≤ d v := by
  rw [← sum_halfEdge_eq v]
  refine sum_le_sum fun h _ => ?_
  by_cases h1 : h.1 = v <;> by_cases h2 : partner p x h = 1 <;> simp [h1, h2]

/-- The action of the epidemic generator on a function. -/
private lemma sum_rate_mul (p : Matching d) (β γ : ℝ) (x : Fin N → Fin 3)
    (g : (Fin N → Fin 3) → ℝ) :
    ∑ y, sirRateMatrix (mult p) β γ x y * g y =
      ∑ i, ((if x i = 0 then β * infNbr p x i * (g (Function.update x i 1) - g x) else 0) +
        (if x i = 1 then γ * (g (Function.update x i 2) - g x) else 0)) := by
  have h1 : ∑ y, sirRateMatrix (mult p) β γ x y * g y =
      ∑ y, jumpRate (mult p) β γ x y * (g y - g x) := by
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase univ
      (fun y => jumpRate (mult p) β γ x y * (g y - g x)) (mem_univ x)]
    simp only [sirRateMatrix, ite_true, sub_self, mul_zero, zero_add, neg_mul, sum_mul]
    rw [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [ite_eq_right (ne_of_mem_erase hy)]
    ring
  rw [h1]
  simp only [jumpRate, infNbr_eq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [add_mul, sum_add_distrib]
  congr 1
  · split_ifs with hi
    · simp [hi, ite_mul]
    · simp [hi]
  · split_ifs with hi
    · simp [hi, ite_mul]
    · simp [hi]

private lemma isRateMatrix_sir (p : Matching d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    IsRateMatrix (sirRateMatrix (mult p) β γ) := by
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · simp only [sirRateMatrix, ite_eq_right hxy.symm, jumpRate, infNbr_eq]
    refine sum_nonneg fun i _ => add_nonneg ?_ ?_
    · split
      · exact mul_nonneg hβ (infNbr_nonneg p x i)
      · exact le_rfl
    · split
      · exact hγ
      · exact le_rfl
  · have := sum_rate_mul p β γ x fun _ => 1
    simpa using this

end Rates

/-! ### Exchangeability of the susceptible half-edges -/

section Exchange

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

/-- Relabelling the half-edges of a matching by a permutation. -/
private def conj (σ : Equiv.Perm (HalfEdge d)) (p : Matching d) : Matching d :=
  ⟨σ * p.1 * σ⁻¹, fun h => ⟨fun h' => (p.2 (σ⁻¹ h)).1 (by
    simpa [Equiv.Perm.mul_apply] using congrArg (fun e => σ⁻¹ e) h'), by
    simp [Equiv.Perm.mul_apply, (p.2 _).2]⟩⟩

private lemma conj_apply (σ : Equiv.Perm (HalfEdge d)) (p : Matching d) (h : HalfEdge d) :
    (conj σ p).1 (σ h) = σ (p.1 h) := by
  simp [conj, Equiv.Perm.mul_apply]

private lemma conj_bijective (σ : Equiv.Perm (HalfEdge d)) :
    Function.Bijective (conj σ : Matching d → Matching d) := by
  refine Function.bijective_iff_has_inverse.2 ⟨conj σ⁻¹, fun p => ?_, fun p => ?_⟩ <;>
  · apply Subtype.ext
    simp [conj, mul_assoc]

/-- The permutation moves only half-edges of susceptible vertices. -/
private def Fixes (x : Fin N → Fin 3) (σ : Equiv.Perm (HalfEdge d)) : Prop :=
  ∀ h : HalfEdge d, x h.1 ≠ 0 → σ h = h

private lemma Fixes.state {x : Fin N → Fin 3} {σ : Equiv.Perm (HalfEdge d)} (hσ : Fixes x σ)
    (h : HalfEdge d) : x (σ h).1 = x h.1 := by
  by_cases h0 : x h.1 = 0
  · by_contra hne
    have h1 : x (σ h).1 ≠ 0 := by rwa [h0] at hne
    have h2 : σ h = h := σ.injective (hσ _ h1)
    exact hne (by rw [h2])
  · rw [hσ h h0]

private lemma partner_conj {x : Fin N → Fin 3} {σ : Equiv.Perm (HalfEdge d)} (hσ : Fixes x σ)
    (p : Matching d) (h : HalfEdge d) : partner (conj σ p) x (σ h) = partner p x h := by
  rw [partner, partner, conj_apply, hσ.state]

private lemma exists_perm_map {P : HalfEdge d → Prop} {r : ℕ} {a b : Fin r → HalfEdge d}
    (ha : Function.Injective a) (hb : Function.Injective b) (hPa : ∀ i, P (a i))
    (hPb : ∀ i, P (b i)) :
    ∃ σ : Equiv.Perm (HalfEdge d), (∀ h, ¬ P h → σ h = h) ∧ ∀ i, σ (a i) = b i := by
  classical
  let a' : Fin r ↪ {h // P h} := ⟨fun i => ⟨a i, hPa i⟩, fun i j h => ha (congrArg Subtype.val h)⟩
  let b' : Fin r ↪ {h // P h} := ⟨fun i => ⟨b i, hPb i⟩, fun i j h => hb (congrArg Subtype.val h)⟩
  have htr := Equiv.Perm.isMultiplyPretransitive {h // P h} r
  obtain ⟨g, hg⟩ := htr.exists_smul_eq a' b'
  refine ⟨Equiv.Perm.ofSubtype g, fun h hh => Equiv.Perm.ofSubtype_apply_of_not_mem g hh,
    fun i => ?_⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem g (hPa i)]
  exact congrArg Subtype.val (DFunLike.congr_fun hg i)

/-- Weights on matchings that do not change when susceptible half-edges are permuted. -/
private def Invar (m : Matching d → (Fin N → Fin 3) → ℝ) : Prop :=
  ∀ σ p x, Fixes x σ → m (conj σ p) x = m p x

/-- Joint colours of the partners of susceptible half-edges are exchangeable. -/
private lemma exchange {m : Matching d → (Fin N → Fin 3) → ℝ} (hm : Invar m) (x : Fin N → Fin 3)
    {r : ℕ} {a b : Fin r → HalfEdge d} (ha : Function.Injective a) (hb : Function.Injective b)
    (hPa : ∀ i, x (a i).1 = 0) (hPb : ∀ i, x (b i).1 = 0) (f : (Fin r → Fin 3) → ℝ) :
    ∑ p, m p x * f (fun i => partner p x (a i)) = ∑ p, m p x * f (fun i => partner p x (b i)) := by
  obtain ⟨σ, hσ, hab⟩ := exists_perm_map (P := fun h => x h.1 = 0) ha hb hPa hPb
  have hσ' : Fixes x σ := hσ
  refine Fintype.sum_bijective (conj σ) (conj_bijective σ) _ _ fun p => ?_
  rw [hm σ p x hσ']
  simp only [← hab, partner_conj hσ']

private lemma infNbr_conj {x : Fin N → Fin 3} {σ : Equiv.Perm (HalfEdge d)} (hσ : Fixes x σ)
    (p : Matching d) {i : Fin N} (hi : ∀ h : HalfEdge d, h.1 = i → σ h = h) :
    infNbr (conj σ p) x i = infNbr p x i := by
  refine sum_congr rfl fun h _ => ?_
  by_cases h1 : h.1 = i
  · have h2 := partner_conj hσ p h
    rw [hi h h1] at h2
    rw [h2]
  · simp [h1]

private lemma fixes_of_jumpRate {p : Matching d} {β γ : ℝ} {x y : Fin N → Fin 3}
    {σ : Equiv.Perm (HalfEdge d)} (hσ : Fixes y σ)
    (h : sirRateMatrix (mult p) β γ x y ≠ 0) : Fixes x σ := by
  by_cases hxy : y = x
  · rwa [← hxy]
  rw [sirRateMatrix, ite_eq_right hxy, jumpRate] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  intro e he
  refine hσ e ?_
  by_cases h1 : x i = 0 ∧ y = Function.update x i 1
  · rw [h1.2]
    by_cases h2 : e.1 = i
    · rw [h2, Function.update_self]; decide
    · rwa [Function.update_of_ne h2]
  · by_cases h3 : x i = 1 ∧ y = Function.update x i 2
    · rw [h3.2]
      by_cases h2 : e.1 = i
      · rw [h2, Function.update_self]; decide
      · rwa [Function.update_of_ne h2]
    · exact absurd (by rw [ite_eq_right h1, ite_eq_right h3, add_zero]) hi

private lemma sum_susceptible_infNbr (p : Matching d) (x : Fin N → Fin 3) :
    (∑ i, if x i = 0 then infNbr p x i else 0) =
      ∑ h : HalfEdge d, if x h.1 = 0 ∧ partner p x h = 1 then (1 : ℝ) else 0 := by
  have h1 (i : Fin N) : (if x i = 0 then infNbr p x i else 0) =
      ∑ h : HalfEdge d, if h.1 = i then (if x h.1 = 0 ∧ partner p x h = 1 then (1 : ℝ) else 0)
        else 0 := by
    split_ifs with hi
    · refine sum_congr rfl fun h _ => ?_
      by_cases h1 : h.1 = i
      · subst h1; simp [hi]
      · simp [h1]
    · symm
      refine sum_eq_zero fun h _ => ?_
      by_cases h1 : h.1 = i
      · subst h1; simp [hi]
      · simp [h1]
  rw [sum_congr rfl fun i _ => h1 i, sum_comm]
  exact sum_congr rfl fun h _ => by simp

private lemma rate_diag (p : Matching d) (β γ : ℝ) (x : Fin N → Fin 3) :
    sirRateMatrix (mult p) β γ x x =
      -(β * (∑ h : HalfEdge d, if x h.1 = 0 ∧ partner p x h = 1 then (1 : ℝ) else 0) +
        ∑ i, if x i = 1 then γ else 0) := by
  have h1 := sum_rate_mul p β γ x fun y => if y = x then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h1
  rw [h1, ← sum_susceptible_infNbr, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hne (a : Fin 3) (ha : x i ≠ a) : Function.update x i a ≠ x := fun h =>
    ha (by rw [← congrFun h i, Function.update_self])
  by_cases h0 : x i = 0
  · have := hne 1 (by rw [h0]; decide)
    simp [h0, this]
  · by_cases h2 : x i = 1
    · have := hne 2 (by rw [h2]; decide)
      simp [h2, this]
    · simp [h0, h2]

private lemma rate_conj {y : Fin N → Fin 3} {σ : Equiv.Perm (HalfEdge d)} (hσ : Fixes y σ)
    (p : Matching d) (β γ : ℝ) (x : Fin N → Fin 3) :
    sirRateMatrix (mult (conj σ p)) β γ x y = sirRateMatrix (mult p) β γ x y := by
  by_cases hxy : y = x
  · subst hxy
    rw [rate_diag, rate_diag]
    congr 3
    symm
    refine Fintype.sum_bijective σ σ.bijective _ _ fun h => ?_
    rw [hσ.state, partner_conj hσ]
  · rw [sirRateMatrix, sirRateMatrix, ite_eq_right hxy, ite_eq_right hxy, jumpRate, jumpRate]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    split_ifs with h1
    · have hfix : ∀ h : HalfEdge d, h.1 = i → σ h = h := fun h hh => hσ h (by
        rw [h1.2, hh, Function.update_self]; decide)
      have hx : Fixes x σ := fun h hh => by
        by_cases h2 : h.1 = i
        · exact hfix h h2
        · exact hσ h (by rwa [h1.2, Function.update_of_ne h2])
      rw [infNbr_eq, infNbr_eq, infNbr_conj hx p hfix]
    · rfl

private lemma hasSum_evolve {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (μ : ι → ℝ)
    (t : ℝ) (y : ι) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * t ^ n * ∑ x, μ x * (Q ^ n) x y)
      (evolve Q μ t y) := by
  let instLocalAuto3 := Matrix.linftyOpNormedRing (n := ι) (α := ℝ)
  let instLocalAuto4 := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := ι) (α := ℝ)
  have h1 (x : ι) := (Pi.hasSum.mp (Pi.hasSum.mp
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)) x) y).mul_left (μ x)
  have h2 := hasSum_sum (s := univ) fun x (_ : x ∈ univ) => h1 x
  refine h2.congr_fun fun n => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_pow]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- The epidemic preserves the exchangeability of the susceptible half-edges. -/
private lemma invar_evolve {m : Matching d → (Fin N → Fin 3) → ℝ} (hm : Invar m) (β γ t : ℝ) :
    Invar fun p => evolve (sirRateMatrix (mult p) β γ) (m p) t := by
  have key (σ : Equiv.Perm (HalfEdge d)) (p : Matching d) (n : ℕ) : ∀ y, Fixes y σ →
      ∑ x, m (conj σ p) x * (sirRateMatrix (mult (conj σ p)) β γ ^ n) x y =
        ∑ x, m p x * (sirRateMatrix (mult p) β γ ^ n) x y := by
    induction n with
    | zero =>
      intro y hy
      simp [Matrix.one_apply, hm σ p y hy]
    | succ n ih =>
      intro y hy
      have h1 (q : Matching d) : ∑ x, m q x * (sirRateMatrix (mult q) β γ ^ (n + 1)) x y =
          ∑ z, (∑ x, m q x * (sirRateMatrix (mult q) β γ ^ n) x z) *
            sirRateMatrix (mult q) β γ z y := by
        simp only [pow_succ, Matrix.mul_apply, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
      rw [h1, h1]
      refine sum_congr rfl fun z _ => ?_
      rw [rate_conj hy]
      by_cases hz : sirRateMatrix (mult p) β γ z y = 0
      · rw [hz, mul_zero, mul_zero]
      · rw [ih z (fixes_of_jumpRate hy hz)]
  intro σ p y hy
  refine (hasSum_evolve _ _ _ _).unique ?_
  refine (hasSum_evolve _ _ _ _).congr_fun fun n => ?_
  rw [key σ p n y hy]

end Exchange

/-! ### Concentration of the number of coloured pairs -/

section Concentration

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

/-- The indicator of the equality of two half-edges. -/
private def same (a b : HalfEdge d) : ℝ := if a = b then 1 else 0

private lemma same_nonneg (a b : HalfEdge d) : 0 ≤ same a b := by
  unfold same; split <;> norm_num

private lemma same_self (a : HalfEdge d) : same a a = 1 := by simp [same]

private lemma sum_same_left {U : Finset (HalfEdge d)} {a : HalfEdge d} (ha : a ∈ U) :
    ∑ h ∈ U, same a h = 1 := by simp [same, ha]

private lemma sum_same_right {U : Finset (HalfEdge d)} {a : HalfEdge d} (ha : a ∈ U) :
    ∑ h ∈ U, same h a = 1 := by simp [same, ha]

/-- The number of coincidences among the entries of two pairs. -/
private def meet (q r : HalfEdge d × HalfEdge d) : ℝ :=
  same q.1 r.1 + same q.1 r.2 + same q.2 r.1 + same q.2 r.2

private lemma meet_nonneg (q r : HalfEdge d × HalfEdge d) : 0 ≤ meet q r := by
  have := same_nonneg q.1 r.1; have := same_nonneg q.1 r.2
  have := same_nonneg q.2 r.1; have := same_nonneg q.2 r.2
  unfold meet; linarith

private lemma one_le_meet {q r : HalfEdge d × HalfEdge d}
    (h : q.1 = r.1 ∨ q.1 = r.2 ∨ q.2 = r.1 ∨ q.2 = r.2) : 1 ≤ meet q r := by
  have h1 := same_nonneg q.1 r.1; have h2 := same_nonneg q.1 r.2
  have h3 := same_nonneg q.2 r.1; have h4 := same_nonneg q.2 r.2
  unfold meet
  rcases h with h | h | h | h
  · rw [h, same_self]; rw [h] at h2; linarith
  · rw [h, same_self]; rw [h] at h1; linarith
  · rw [h, same_self]; rw [h] at h4; linarith
  · rw [h, same_self]; rw [h] at h3; linarith

private lemma injective_quad {a b c e : HalfEdge d} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ e)
    (h4 : b ≠ c) (h5 : b ≠ e) (h6 : c ≠ e) : Function.Injective ![a, b, c, e] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The weight of the colours of the partners of a pair of half-edges. -/
private def pairWeight (fA fB : Fin 3 → ℝ) (p : Matching d) (x : Fin N → Fin 3)
    (q : HalfEdge d × HalfEdge d) : ℝ := fA (partner p x q.1) * fB (partner p x q.2)

private lemma pair_covariance {m : Matching d → (Fin N → Fin 3) → ℝ} (hm : Invar m)
    (hm0 : ∀ p x, 0 ≤ m p x) (x : Fin N → Fin 3) {fA fB : Fin 3 → ℝ}
    (hA : ∀ c, 0 ≤ fA c ∧ fA c ≤ 1) (hB : ∀ c, 0 ≤ fB c ∧ fB c ≤ 1)
    {q q' r r' : HalfEdge d × HalfEdge d} (hq : q.1 ≠ q.2) (hq' : q'.1 ≠ q'.2)
    (hqx : x q.1.1 = 0 ∧ x q.2.1 = 0) (hqx' : x q'.1.1 = 0 ∧ x q'.2.1 = 0)
    (hrx : x r.1.1 = 0 ∧ x r.2.1 = 0) (hrx' : x r'.1.1 = 0 ∧ x r'.2.1 = 0) :
    ∑ p, m p x * ((pairWeight fA fB p x q - pairWeight fA fB p x r) *
        (pairWeight fA fB p x q' - pairWeight fA fB p x r')) ≤
      (∑ p, m p x) * (meet q q' + meet q r' + meet q' r + meet r r' + same r.1 r.2 +
        same r'.1 r'.2) := by
  have n1 := meet_nonneg q q'; have n2 := meet_nonneg q r'; have n3 := meet_nonneg q' r
  have n4 := meet_nonneg r r'; have n5 := same_nonneg r.1 r.2; have n6 := same_nonneg r'.1 r'.2
  have hS : 0 ≤ ∑ p, m p x := sum_nonneg fun p _ => hm0 p x
  have hY (p : Matching d) (s : HalfEdge d × HalfEdge d) :
      0 ≤ pairWeight fA fB p x s ∧ pairWeight fA fB p x s ≤ 1 :=
    ⟨mul_nonneg (hA _).1 (hB _).1, by
      have := mul_le_mul (hA (partner p x s.1)).2 (hB (partner p x s.2)).2 (hB _).1 zero_le_one
      rwa [one_mul] at this⟩
  by_cases hbad : 1 ≤ meet q q' + meet q r' + meet q' r + meet r r' + same r.1 r.2 + same r'.1 r'.2
  · rw [sum_mul]
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (le_trans ?_ hbad) (hm0 p x)
    have h1 := hY p q; have h2 := hY p q'; have h3 := hY p r; have h4 := hY p r'
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h5 : |pairWeight fA fB p x q - pairWeight fA fB p x r| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h6 : |pairWeight fA fB p x q' - pairWeight fA fB p x r'| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    simpa using mul_le_mul h5 h6 (abs_nonneg _) zero_le_one
  · have hm1 {s s' : HalfEdge d × HalfEdge d} (hs : ¬ 1 ≤ meet s s') :
        s.1 ≠ s'.1 ∧ s.1 ≠ s'.2 ∧ s.2 ≠ s'.1 ∧ s.2 ≠ s'.2 := by
      refine ⟨fun h => hs (one_le_meet ?_), fun h => hs (one_le_meet ?_),
        fun h => hs (one_le_meet ?_), fun h => hs (one_le_meet ?_)⟩ <;> tauto
    have hr : r.1 ≠ r.2 := fun h => hbad (by rw [h, same_self]; linarith)
    have hr' : r'.1 ≠ r'.2 := fun h => hbad (by rw [h, same_self]; linarith)
    obtain ⟨a1, a2, a3, a4⟩ := hm1 (s := q) (s' := q') fun h => hbad (by linarith)
    obtain ⟨b1, b2, b3, b4⟩ := hm1 (s := q) (s' := r') fun h => hbad (by linarith)
    obtain ⟨c1, c2, c3, c4⟩ := hm1 (s := q') (s' := r) fun h => hbad (by linarith)
    obtain ⟨e1, e2, e3, e4⟩ := hm1 (s := r) (s' := r') fun h => hbad (by linarith)
    let f : (Fin 4 → Fin 3) → ℝ := fun c => fA (c 0) * fB (c 1) * (fA (c 2) * fB (c 3))
    have key {s s' t t' : HalfEdge d × HalfEdge d} (hs : Function.Injective ![s.1, s.2, s'.1, s'.2])
        (ht : Function.Injective ![t.1, t.2, t'.1, t'.2]) (hs1 : x s.1.1 = 0 ∧ x s.2.1 = 0)
        (hs2 : x s'.1.1 = 0 ∧ x s'.2.1 = 0) (ht1 : x t.1.1 = 0 ∧ x t.2.1 = 0)
        (ht2 : x t'.1.1 = 0 ∧ x t'.2.1 = 0) :
        ∑ p, m p x * (pairWeight fA fB p x s * pairWeight fA fB p x s') =
          ∑ p, m p x * (pairWeight fA fB p x t * pairWeight fA fB p x t') := by
      have h4 {a b c e : HalfEdge d} (h1 : x a.1 = 0) (h2 : x b.1 = 0) (h3 : x c.1 = 0)
          (h4 : x e.1 = 0) (i : Fin 4) : x (![a, b, c, e] i).1 = 0 := by
        fin_cases i <;> assumption
      exact exchange hm x hs ht (h4 hs1.1 hs1.2 hs2.1 hs2.2) (h4 ht1.1 ht1.2 ht2.1 ht2.2) f
    have k1 := key (injective_quad hq a1 a2 a3 a4 hq') (injective_quad hq b1 b2 b3 b4 hr')
      hqx hqx' hqx hrx'
    have k2 := key (injective_quad hr c1.symm c3.symm c2.symm c4.symm hq')
      (injective_quad hq b1 b2 b3 b4 hr') hrx hqx' hqx hrx'
    have k3 := key (injective_quad hr e1 e2 e3 e4 hr') (injective_quad hq b1 b2 b3 b4 hr')
      hrx hrx' hqx hrx'
    have h0 : ∑ p, m p x * ((pairWeight fA fB p x q - pairWeight fA fB p x r) *
        (pairWeight fA fB p x q' - pairWeight fA fB p x r')) = 0 := by
      have (p : Matching d) : m p x * ((pairWeight fA fB p x q - pairWeight fA fB p x r) *
          (pairWeight fA fB p x q' - pairWeight fA fB p x r')) =
          m p x * (pairWeight fA fB p x q * pairWeight fA fB p x q') -
            m p x * (pairWeight fA fB p x q * pairWeight fA fB p x r') -
            m p x * (pairWeight fA fB p x r * pairWeight fA fB p x q') +
            m p x * (pairWeight fA fB p x r * pairWeight fA fB p x r') := by ring
      rw [sum_congr rfl fun p _ => this p]
      simp only [sum_add_distrib, sum_sub_distrib]
      rw [k1, k2, k3]
      ring
    rw [h0]
    positivity

/-- **Second-moment bound.** The number of pairs from `Pr` whose partners carry prescribed colours
is close to the value for independent colours. -/
private lemma pair_variance {m : Matching d → (Fin N → Fin 3) → ℝ} (hm : Invar m)
    (hm0 : ∀ p x, 0 ≤ m p x) (x : Fin N → Fin 3) {fA fB : Fin 3 → ℝ}
    (hA : ∀ c, 0 ≤ fA c ∧ fA c ≤ 1) (hB : ∀ c, 0 ≤ fB c ∧ fB c ≤ 1)
    {U : Finset (HalfEdge d)} (hU : ∀ h, h ∈ U ↔ x h.1 = 0)
    {Pr : Finset (HalfEdge d × HalfEdge d)} (hPr : ∀ q ∈ Pr, q.1 ∈ U ∧ q.2 ∈ U ∧ q.1 ≠ q.2)
    {K : ℝ} (hK : 0 ≤ K) (hK1 : ∀ h ∈ U, ∑ q ∈ Pr, same h q.1 ≤ K)
    (hK2 : ∀ h ∈ U, ∑ q ∈ Pr, same h q.2 ≤ K) :
    ∑ p, m p x * ((#U : ℝ) ^ 2 * (∑ q ∈ Pr, pairWeight fA fB p x q) -
        #Pr * ((∑ h ∈ U, fA (partner p x h)) * ∑ h ∈ U, fB (partner p x h))) ^ 2 ≤
      (∑ p, m p x) * (18 * K ^ 2 * (#U : ℝ) ^ 5) := by
  set M : ℝ := (#U : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hS : 0 ≤ ∑ p, m p x := sum_nonneg fun p _ => hm0 p x
  have hcard : (#(U ×ˢ U) : ℝ) = M ^ 2 := by rw [card_product]; push_cast; ring
  -- rewrite the deviation as a double sum of differences
  have h1 (p : Matching d) : M ^ 2 * (∑ q ∈ Pr, pairWeight fA fB p x q) -
      #Pr * ((∑ h ∈ U, fA (partner p x h)) * ∑ h ∈ U, fB (partner p x h)) =
      ∑ q ∈ Pr, ∑ r ∈ U ×ˢ U, (pairWeight fA fB p x q - pairWeight fA fB p x r) := by
    have h2 : ∑ r ∈ U ×ˢ U, pairWeight fA fB p x r =
        (∑ h ∈ U, fA (partner p x h)) * ∑ h ∈ U, fB (partner p x h) := by
      rw [sum_product, sum_mul_sum]; rfl
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, h2]
    rw [← mul_sum]
  have h2 (p : Matching d) : (∑ q ∈ Pr, ∑ r ∈ U ×ˢ U,
      (pairWeight fA fB p x q - pairWeight fA fB p x r)) ^ 2 =
      ∑ q ∈ Pr, ∑ q' ∈ Pr, ∑ r ∈ U ×ˢ U, ∑ r' ∈ U ×ˢ U,
        (pairWeight fA fB p x q - pairWeight fA fB p x r) *
          (pairWeight fA fB p x q' - pairWeight fA fB p x r') := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
    rw [sum_mul_sum]
  have h3 : ∑ p, m p x * (M ^ 2 * (∑ q ∈ Pr, pairWeight fA fB p x q) -
        #Pr * ((∑ h ∈ U, fA (partner p x h)) * ∑ h ∈ U, fB (partner p x h))) ^ 2 =
      ∑ q ∈ Pr, ∑ q' ∈ Pr, ∑ r ∈ U ×ˢ U, ∑ r' ∈ U ×ˢ U, ∑ p, m p x *
        ((pairWeight fA fB p x q - pairWeight fA fB p x r) *
          (pairWeight fA fB p x q' - pairWeight fA fB p x r')) := by
    rw [sum_congr rfl fun p _ => by rw [h1 p, h2 p]]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
  rw [h3]
  -- sums of coincidences over free half-edges
  have s1 {a : HalfEdge d} (ha : a ∈ U) : ∑ r ∈ U ×ˢ U, same a r.1 = M := by
    rw [sum_product]
    simp only [sum_const, nsmul_eq_mul, ← mul_sum, sum_same_left ha, mul_one, hM]
  have s2 {a : HalfEdge d} (ha : a ∈ U) : ∑ r ∈ U ×ˢ U, same a r.2 = M := by
    rw [sum_product]
    simp only [sum_same_left ha, sum_const, nsmul_eq_mul, mul_one, hM]
  have s3 : ∑ r ∈ U ×ˢ U, same r.1 r.2 = M := by
    rw [sum_product, sum_congr rfl fun a ha => sum_same_left ha]
    simp [hM]
  have s4 {q : HalfEdge d × HalfEdge d} (h1 : q.1 ∈ U) (h2 : q.2 ∈ U) :
      ∑ r ∈ U ×ˢ U, meet q r = 4 * M := by
    simp only [meet, sum_add_distrib, s1 h1, s1 h2, s2 h1, s2 h2]; ring
  have s5 {q q' : HalfEdge d × HalfEdge d} (hq : q ∈ Pr) (hq' : q' ∈ Pr) :
      ∑ r ∈ U ×ˢ U, ∑ r' ∈ U ×ˢ U, (meet q q' + meet q r' + meet q' r + meet r r' +
        same r.1 r.2 + same r'.1 r'.2) = M ^ 4 * meet q q' + 14 * M ^ 3 := by
    obtain ⟨a1, a2, -⟩ := hPr q hq
    obtain ⟨b1, b2, -⟩ := hPr q' hq'
    have e1 : ∑ r ∈ U ×ˢ U, ∑ r' ∈ U ×ˢ U, meet r r' = M ^ 2 * (4 * M) := by
      rw [sum_congr rfl fun r hr => s4 (mem_product.1 hr).1 (mem_product.1 hr).2, sum_const,
        nsmul_eq_mul, hcard]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, e1, s4 a1 a2, s3, ← mul_sum,
      s4 b1 b2]
    ring
  have hcardPr : (#Pr : ℝ) ≤ K * M := by
    have e1 : ∑ q ∈ Pr, ∑ h ∈ U, same h q.1 = #Pr := by
      rw [sum_congr rfl fun q hq => sum_same_right (hPr q hq).1]; simp
    rw [← e1, sum_comm]
    calc ∑ h ∈ U, ∑ q ∈ Pr, same h q.1 ≤ ∑ h ∈ U, K := sum_le_sum hK1
      _ = K * M := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hmeet {q : HalfEdge d × HalfEdge d} (hq : q ∈ Pr) : ∑ q' ∈ Pr, meet q q' ≤ 4 * K := by
    obtain ⟨a1, a2, -⟩ := hPr q hq
    simp only [meet, sum_add_distrib]
    linarith [hK1 _ a1, hK1 _ a2, hK2 _ a1, hK2 _ a2]
  calc ∑ q ∈ Pr, ∑ q' ∈ Pr, ∑ r ∈ U ×ˢ U, ∑ r' ∈ U ×ˢ U, ∑ p, m p x *
        ((pairWeight fA fB p x q - pairWeight fA fB p x r) *
          (pairWeight fA fB p x q' - pairWeight fA fB p x r'))
      ≤ ∑ q ∈ Pr, ∑ q' ∈ Pr, ∑ r ∈ U ×ˢ U, ∑ r' ∈ U ×ˢ U, (∑ p, m p x) *
          (meet q q' + meet q r' + meet q' r + meet r r' + same r.1 r.2 + same r'.1 r'.2) := by
        refine sum_le_sum fun q hq => sum_le_sum fun q' hq' => sum_le_sum fun r hr =>
          sum_le_sum fun r' hr' => ?_
        obtain ⟨a1, a2, a3⟩ := hPr q hq
        obtain ⟨b1, b2, b3⟩ := hPr q' hq'
        have c := mem_product.1 hr
        have c' := mem_product.1 hr'
        exact pair_covariance hm hm0 x hA hB a3 b3 ⟨(hU _).1 a1, (hU _).1 a2⟩
          ⟨(hU _).1 b1, (hU _).1 b2⟩ ⟨(hU _).1 c.1, (hU _).1 c.2⟩ ⟨(hU _).1 c'.1, (hU _).1 c'.2⟩
    _ = (∑ p, m p x) * ∑ q ∈ Pr, ∑ q' ∈ Pr, (M ^ 4 * meet q q' + 14 * M ^ 3) := by
        simp only [← mul_sum]
        congr 1
        exact sum_congr rfl fun q hq => sum_congr rfl fun q' hq' => s5 hq hq'
    _ ≤ (∑ p, m p x) * (18 * K ^ 2 * M ^ 5) := by
        refine mul_le_mul_of_nonneg_left ?_ hS
        have e1 : ∑ q ∈ Pr, ∑ q' ∈ Pr, (M ^ 4 * meet q q' + 14 * M ^ 3) ≤
            ∑ q ∈ Pr, (M ^ 4 * (4 * K) + #Pr * (14 * M ^ 3)) := by
          refine sum_le_sum fun q hq => ?_
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
          have := mul_le_mul_of_nonneg_left (hmeet hq) (pow_nonneg hM0 4)
          linarith
        rw [sum_const, nsmul_eq_mul] at e1
        have hP0 : (0 : ℝ) ≤ #Pr := Nat.cast_nonneg _
        have e2 : (#Pr : ℝ) * (M ^ 4 * (4 * K)) ≤ K * M * (M ^ 4 * (4 * K)) :=
          mul_le_mul_of_nonneg_right hcardPr (by positivity)
        have e3 : (#Pr : ℝ) * #Pr ≤ K * M * (K * M) :=
          mul_le_mul hcardPr hcardPr hP0 (by positivity)
        have e4 := mul_le_mul_of_nonneg_right e3 (by positivity : 0 ≤ 14 * M ^ 3)
        nlinarith
end Concentration

/-! ### The initial law -/

section Initial

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

/-- The initial law of the state of one vertex. -/
private def initWeight (s₀ : ℝ) (c : Fin 3) : ℝ := if c = 0 then s₀ else if c = 1 then 1 - s₀ else 0

/-- The joint initial law of the pairing and the states. -/
private noncomputable def initLaw (d : Fin N → ℕ) (s₀ : ℝ) (_ : Matching d)
    (x : Fin N → Fin 3) : ℝ :=
  1 / (Nat.card (Matching d) : ℝ) * ∏ v, initWeight s₀ (x v)

/-- The expectation of a function of the initial states. -/
private def stateMean (s₀ : ℝ) (f : (Fin N → Fin 3) → ℝ) : ℝ :=
  ∑ x, (∏ v, initWeight s₀ (x v)) * f x

/-- The expectation of a function of one initial state. -/
private def siteMean (s₀ : ℝ) (f : Fin 3 → ℝ) : ℝ := ∑ c, initWeight s₀ c * f c

private lemma initWeight_nonneg {s₀ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1) (c : Fin 3) :
    0 ≤ initWeight s₀ c := by
  unfold initWeight
  split_ifs
  · exact hs.1.le
  · linarith [hs.2]
  · exact le_rfl

private lemma siteMean_eq (s₀ : ℝ) (f : Fin 3 → ℝ) :
    siteMean s₀ f = s₀ * f 0 + (1 - s₀) * f 1 := by
  simp [siteMean, initWeight, Fin.sum_univ_three]

private lemma stateMean_prod (s₀ : ℝ) (f : Fin N → Fin 3 → ℝ) :
    stateMean s₀ (fun x => ∏ v, f v (x v)) = ∏ v, siteMean s₀ (f v) := by
  simp only [stateMean, siteMean, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]

private lemma stateMean_one (s₀ : ℝ) : stateMean (N := N) s₀ (fun _ => 1) = 1 := by
  have h := stateMean_prod (N := N) s₀ fun _ _ => 1
  simpa [siteMean_eq] using h

private lemma stateMean_site (s₀ : ℝ) (f : Fin 3 → ℝ) (a : Fin N) :
    stateMean s₀ (fun x => f (x a)) = siteMean s₀ f := by
  have h := stateMean_prod s₀ fun (v : Fin N) c => if v = a then f c else 1
  have h1 (v : Fin N) : siteMean s₀ (fun c => if v = a then f c else 1) =
      if v = a then siteMean s₀ f else 1 := by
    split_ifs
    · rfl
    · simp [siteMean_eq]
  simpa [h1] using h

private lemma stateMean_pair (s₀ : ℝ) (f g : Fin 3 → ℝ) {a b : Fin N} (hab : a ≠ b) :
    stateMean s₀ (fun x => f (x a) * g (x b)) = siteMean s₀ f * siteMean s₀ g := by
  have h := stateMean_prod s₀ fun (v : Fin N) c =>
    (if v = a then f c else 1) * (if v = b then g c else 1)
  have h1 (v : Fin N) :
      siteMean s₀ (fun c => (if v = a then f c else 1) * (if v = b then g c else 1)) =
      (if v = a then siteMean s₀ f else 1) * (if v = b then siteMean s₀ g else 1) := by
    by_cases h2 : v = a
    · have h3 : v ≠ b := fun h4 => hab (h2.symm.trans h4)
      simp [h2, hab]
    · by_cases h3 : v = b
      · simp [h3, hab.symm]
      · simp [h2, h3, siteMean_eq]
  simpa only [h1, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] using h

private lemma stateMean_sum {ι : Type*} (s₀ : ℝ) (S : Finset ι) (f : ι → (Fin N → Fin 3) → ℝ) :
    stateMean s₀ (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, stateMean s₀ (f i) := by
  simp only [stateMean, mul_sum]
  exact sum_comm

private lemma stateMean_nonneg {s₀ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1) {f : (Fin N → Fin 3) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ stateMean s₀ f :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => initWeight_nonneg hs _) (hf x)

private lemma stateMean_mono {s₀ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1) {f g : (Fin N → Fin 3) → ℝ}
    (hf : ∀ x, f x ≤ g x) : stateMean s₀ f ≤ stateMean s₀ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x)
    (prod_nonneg fun _ _ => initWeight_nonneg hs _)

/-- The number of initially susceptible vertices in a set has variance at most its size. -/
private lemma stateMean_count_sq {s₀ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1) (V : Finset (Fin N)) :
    stateMean s₀ (fun x => (∑ v ∈ V, ((if x v = 0 then 1 else 0) - s₀)) ^ 2) ≤ #V := by
  let f : Fin 3 → ℝ := fun c => (if c = 0 then 1 else 0) - s₀
  have h0 : siteMean s₀ f = 0 := by simp [siteMean_eq, f]; ring
  have h1 (a b : Fin N) : stateMean s₀ (fun x => f (x a) * f (x b)) ≤ if a = b then 1 else 0 := by
    split_ifs with hab
    · subst hab
      rw [stateMean_site s₀ (fun c => f c * f c), siteMean_eq]
      simp only [f, ite_true, one_ne_zero, ite_false]
      nlinarith [hs.1, hs.2, mul_pos hs.1 (sub_pos.2 hs.2)]
    · rw [stateMean_pair s₀ f f hab, h0, zero_mul]
  have h2 (x : Fin N → Fin 3) : (∑ v ∈ V, ((if x v = 0 then 1 else 0) - s₀)) ^ 2 =
      ∑ a ∈ V, ∑ b ∈ V, f (x a) * f (x b) := by
    rw [sq, sum_mul_sum]
  simp only [h2]
  rw [stateMean_sum]
  calc ∑ a ∈ V, stateMean s₀ (fun x => ∑ b ∈ V, f (x a) * f (x b))
      ≤ ∑ a ∈ V, 1 := by
        refine sum_le_sum fun a ha => ?_
        rw [stateMean_sum]
        refine (sum_le_sum fun b _ => h1 a b).trans ?_
        simp [ha]
    _ = #V := by simp

private lemma sum_initLaw [Nonempty (Matching d)] (s₀ : ℝ) (f : (Fin N → Fin 3) → ℝ) :
    ∑ p : Matching d, ∑ x, initLaw d s₀ p x * f x = stateMean s₀ f := by
  have hc : (Nat.card (Matching d) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 (p : Matching d) : ∑ x, initLaw d s₀ p x * f x =
      1 / (Nat.card (Matching d) : ℝ) * stateMean s₀ f := by
    simp only [initLaw, stateMean, mul_sum, mul_assoc]
  simp only [h1, sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card]
  field_simp

private lemma initLaw_nonneg {s₀ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1) (p : Matching d)
    (x : Fin N → Fin 3) : 0 ≤ initLaw d s₀ p x :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ => initWeight_nonneg hs _)

end Initial

/-! ### The degree profile of the susceptible vertices -/

section Profile

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

/-- The number of susceptible vertices of degree `k`. -/
private def susCount (d : Fin N → ℕ) (x : Fin N → Fin 3) (k : ℕ) : ℝ :=
  ∑ v, if x v = 0 ∧ d v = k then 1 else 0

/-- The number of vertices of degree `k`. -/
private def degCount (d : Fin N → ℕ) (k : ℕ) : ℝ := ∑ v, if d v = k then 1 else 0

/-- The number of susceptible vertices. -/
private def susTotal (x : Fin N → Fin 3) : ℝ := ∑ v, if x v = 0 then 1 else 0

/-- The number of half-edges at susceptible vertices. -/
private def susDegree (d : Fin N → ℕ) (x : Fin N → Fin 3) : ℝ :=
  ∑ v, if x v = 0 then (d v : ℝ) else 0

/-- The squared distance between the susceptible degree counts below `K` and `s₀ n_k θ ^ k`. -/
private def profileGap (d : Fin N → ℕ) (s₀ : ℝ) (K : ℕ) (θ : ℝ) (x : Fin N → Fin 3) : ℝ :=
  ∑ k ∈ range K, (susCount d x k - s₀ * degCount d k * θ ^ k) ^ 2

/-- The squared distance to the curve `θ ↦ (s₀ n_k θ ^ k)_k`. -/
private noncomputable def profileDist (d : Fin N → ℕ) (s₀ : ℝ) (K : ℕ) (x : Fin N → Fin 3) : ℝ :=
  ⨅ θ : Set.Icc (0 : ℝ) 1, profileGap d s₀ K θ x

/-- Lyapunov functional; for `a > 0`, `profileLyap d s₀ K (a * N) (driftConst K a)` has
nonincreasing expectation along the epidemic (see `profile_bound`). -/
private noncomputable def profileLyap (d : Fin N → ℕ) (s₀ : ℝ) (K : ℕ) (a C : ℝ)
    (x : Fin N → Fin 3) : ℝ :=
  if susDegree d x < a then 0 else C * susTotal x + profileDist d s₀ K x

private lemma profileGap_nonneg (s₀ : ℝ) (K : ℕ) (θ : ℝ) (x : Fin N → Fin 3) :
    0 ≤ profileGap d s₀ K θ x := sum_nonneg fun _ _ => sq_nonneg _

private lemma profileDist_nonneg (s₀ : ℝ) (K : ℕ) (x : Fin N → Fin 3) :
    0 ≤ profileDist d s₀ K x := Real.iInf_nonneg fun θ => profileGap_nonneg s₀ K θ x

private lemma profileDist_le (s₀ : ℝ) (K : ℕ) (x : Fin N → Fin 3) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : profileDist d s₀ K x ≤ profileGap d s₀ K θ x :=
  ciInf_le (f := fun θ : Set.Icc (0 : ℝ) 1 => profileGap d s₀ K θ x)
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact profileGap_nonneg s₀ K θ x⟩ ⟨θ, hθ⟩

private lemma exists_profileGap_lt (s₀ : ℝ) (K : ℕ) (x : Fin N → Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, profileGap d s₀ K θ x < profileDist d s₀ K x + ε := by
  obtain ⟨θ, hθ⟩ := exists_lt_of_ciInf_lt (f := fun θ : Set.Icc (0 : ℝ) 1 => profileGap d s₀ K θ x)
    (lt_add_of_pos_right (profileDist d s₀ K x) hε)
  exact ⟨θ, θ.2, hθ⟩

private lemma susTotal_nonneg (x : Fin N → Fin 3) : 0 ≤ susTotal x :=
  sum_nonneg fun _ _ => by split <;> norm_num

private lemma susCount_nonneg (x : Fin N → Fin 3) (k : ℕ) : 0 ≤ susCount d x k :=
  sum_nonneg fun _ _ => by split <;> norm_num

private lemma degCount_nonneg (k : ℕ) : 0 ≤ degCount d k :=
  sum_nonneg fun _ _ => by split <;> norm_num

private lemma susCount_le (x : Fin N → Fin 3) (k : ℕ) : susCount d x k ≤ degCount d k := by
  refine sum_le_sum fun v _ => ?_
  by_cases h1 : x v = 0 <;> by_cases h2 : d v = k <;> simp [h1, h2]

private lemma degCount_le (k : ℕ) : degCount d k ≤ N := by
  calc degCount d k ≤ ∑ _v : Fin N, 1 := sum_le_sum fun v _ => by split <;> norm_num
    _ = N := by simp

private lemma profileLyap_nonneg (s₀ : ℝ) (K : ℕ) (a : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (x : Fin N → Fin 3) : 0 ≤ profileLyap d s₀ K a C x := by
  unfold profileLyap
  split
  · exact le_rfl
  · exact add_nonneg (mul_nonneg hC (susTotal_nonneg x)) (profileDist_nonneg s₀ K x)

private lemma sum_update_state {x : Fin N → Fin 3} {i : Fin N} (hi : x i = 0) (f : Fin N → ℝ) :
    (∑ v, if Function.update x i 1 v = 0 then f v else 0) =
      (∑ v, if x v = 0 then f v else 0) - f i := by
  have h1 (v : Fin N) : (if Function.update x i 1 v = 0 then f v else 0) =
      (if x v = 0 then f v else 0) - if v = i then f v else 0 := by
    by_cases h : v = i
    · subst h; simp [hi]
    · simp [h]
  simp [h1, sum_sub_distrib]

private lemma susTotal_update {x : Fin N → Fin 3} {i : Fin N} (hi : x i = 0) :
    susTotal (Function.update x i 1) = susTotal x - 1 := sum_update_state hi fun _ => 1

private lemma susDegree_update {x : Fin N → Fin 3} {i : Fin N} (hi : x i = 0) :
    susDegree d (Function.update x i 1) = susDegree d x - d i :=
  sum_update_state hi fun v => (d v : ℝ)

private lemma susCount_eq (x : Fin N → Fin 3) (k : ℕ) :
    susCount d x k = ∑ v, if x v = 0 then (if d v = k then 1 else 0) else 0 :=
  sum_congr rfl fun v _ => by by_cases h : x v = 0 <;> simp [h]

private lemma susCount_update {x : Fin N → Fin 3} {i : Fin N} (hi : x i = 0) (k : ℕ) :
    susCount d (Function.update x i 1) k = susCount d x k - if d i = k then 1 else 0 := by
  rw [susCount_eq, susCount_eq]
  exact sum_update_state hi fun v => if d v = k then 1 else 0

/-- One degree class of the drift estimate. -/
private lemma profile_term {S c r e k M n a : ℝ} (hS : 0 ≤ S) (hc0 : 0 ≤ c) (hcn : c ≤ n)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hk : 0 ≤ k) (hM : 0 < M) (ha : 0 < a) (haM : a * n ≤ M)
    (hn : 0 ≤ n) (he : M * (1 - r) = k - e) (he0 : 0 ≤ e) (he1 : M * e ≤ k ^ 2) :
    M * ((S - c * r) ^ 2 - (S - c) ^ 2) - 2 * (k * S * (S - c * r)) ≤ M * (2 * k ^ 2 / a ^ 2) := by
  have h1 : M * ((S - c * r) ^ 2 - (S - c) ^ 2) - 2 * (k * S * (S - c * r)) =
      -k * (2 * S ^ 2 - 2 * S * c * (1 + r) + c ^ 2 * (1 + r)) - e * c * (2 * S - c * (1 + r)) := by
    have : M * ((S - c * r) ^ 2 - (S - c) ^ 2) = (M * (1 - r)) * (c * (2 * S - c * (1 + r))) := by
      ring
    rw [this, he]
    ring
  have h2 : 0 ≤ 2 * S ^ 2 - 2 * S * c * (1 + r) + c ^ 2 * (1 + r) := by
    have h3 : 2 * S ^ 2 - 2 * S * c * (1 + r) + c ^ 2 * (1 + r) =
        2 * (S - c * (1 + r) / 2) ^ 2 + c ^ 2 * (1 + r) * (1 - r) / 2 := by ring
    rw [h3]
    have : 0 ≤ 1 - r := by linarith
    positivity
  have h4 : -(e * c * (2 * S - c * (1 + r))) ≤ 2 * (e * n ^ 2) := by
    have h5 : e * c * (c * (1 + r)) ≤ e * n * (n * 2) := by gcongr; linarith
    have h6 : 0 ≤ e * c * (2 * S) := by positivity
    nlinarith
  have h7 : e * n ^ 2 ≤ M * (k ^ 2 / a ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h8 : (a * n) ^ 2 ≤ M ^ 2 := by gcongr
    calc e * n ^ 2 * a ^ 2 = e * (a * n) ^ 2 := by ring
      _ ≤ e * M ^ 2 := by gcongr
      _ = M * (M * e) := by ring
      _ ≤ M * k ^ 2 := by gcongr
  have h9 : M * (2 * k ^ 2 / a ^ 2) = 2 * (M * (k ^ 2 / a ^ 2)) := by ring
  rw [h1, h9]
  nlinarith [mul_nonneg hk h2]

/-- The remainder of the first-order expansion of `(1 - δ) ^ k`. -/
private lemma one_sub_pow_bounds {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (k : ℕ) :
    1 - k * δ ≤ (1 - δ) ^ k ∧ (1 - δ) ^ k ≤ 1 - k * δ + k ^ 2 * δ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 0 ≤ 1 - δ := sub_nonneg.2 h1
    have h3 := mul_le_mul_of_nonneg_right ih.1 h2
    have h4 := mul_le_mul_of_nonneg_right ih.2 h2
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [pow_succ]
    push_cast
    constructor
    · nlinarith [mul_nonneg hk (mul_nonneg h0 h0)]
    · refine h4.trans ?_
      have h5 : 0 ≤ (k : ℝ) ^ 2 * δ ^ 2 * δ := by positivity
      have h6 : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
      nlinarith [sq_nonneg δ]

end Profile

/-! ### Growth and monotonicity of the epidemic -/

section Growth

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

/-- If the drift of `g` is at most `B` along the chain, its mean grows at rate at most `B`. -/
private lemma transition_mean_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (g : ι → ℝ) (x : ι) {B t : ℝ} (ht : 0 ≤ t)
    (hB : ∀ s ∈ Set.Icc 0 t, ∑ y, ctmcTransition Q s x y * ∑ z, Q y z * g z ≤ B) :
    ∑ y, ctmcTransition Q t x y * g y ≤ g x + B * t := by
  let μ : ι → ℝ := fun z => if z = x then 1 else 0
  have he (s : ℝ) (y : ι) : evolve Q μ s y = ctmcTransition Q s x y := by simp [evolve, μ]
  have hd (s : ℝ) : HasDerivAt (fun s => ∑ y, ctmcTransition Q s x y * g y)
      (∑ y, ctmcTransition Q s x y * ∑ z, Q y z * g z) s := by
    simpa only [he] using hasDerivAt_evolve Q μ g s
  have h1 := (convex_Icc (0 : ℝ) t).image_sub_le_mul_sub_of_deriv_le
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (C := B)
    (fun s hs => by rw [(hd s).deriv]; exact hB s (interior_subset hs))
    0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
  have h2 : ∑ y, ctmcTransition Q 0 x y * g y = g x := by
    simp [ctmcTransition_zero, Matrix.one_apply]
  simp only [h2, sub_zero] at h1
  linarith

private lemma transition_mean_const {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {g : ι → ℝ} {B : ℝ} (hB : ∀ y, g y ≤ B) (x : ι) {t : ℝ} (ht : 0 ≤ t) :
    ∑ y, ctmcTransition Q t x y * g y ≤ B := by
  calc ∑ y, ctmcTransition Q t x y * g y ≤ ∑ y, ctmcTransition Q t x y * B :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hB y) (hQ.ctmcTransition_nonneg ht x y)
    _ = B := by rw [← sum_mul, hQ.sum_ctmcTransition, one_mul]

private lemma le_update_state {x : Fin N → Fin 3} {i : Fin N} {a : Fin 3} (h : x i ≤ a) :
    x ≤ Function.update x i a := by
  intro v
  by_cases hv : v = i
  · subst hv; simpa using h
  · simp [hv]

/-- Vertices never move back: the state at a later time is larger in the order `S < I < R`. -/
private lemma transition_eq_zero (p : Matching d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {x y : Fin N → Fin 3} (hxy : ¬ x ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    ctmcTransition (sirRateMatrix (mult p) β γ) t x y = 0 := by
  classical
  have hQ := isRateMatrix_sir p hβ hγ
  let g : (Fin N → Fin 3) → ℝ := fun z => if x ≤ z then 0 else 1
  have hg (z z' : Fin N → Fin 3) (h : z ≤ z') : g z' - g z ≤ 0 := by
    simp only [g]
    by_cases h1 : x ≤ z
    · simp [h1, h1.trans h]
    · by_cases h2 : x ≤ z' <;> simp [h1, h2]
  have h1 := sum_transition_le hQ (g := g) (R := 0) (fun z => ?_) x ht
  · have h2 : g x = 0 := by simp [g]
    rw [h2, mul_zero] at h1
    have h3 : ∀ z ∈ univ, 0 ≤ ctmcTransition (sirRateMatrix (mult p) β γ) t x z * g z := fun z _ =>
      mul_nonneg (hQ.ctmcTransition_nonneg ht x z) (by simp only [g]; split <;> norm_num)
    have h4 := (sum_eq_zero_iff_of_nonneg h3).1 (le_antisymm h1 (sum_nonneg h3)) y (mem_univ y)
    simpa [g, hxy] using h4
  · rw [sum_rate_mul, zero_mul]
    refine sum_nonpos fun i _ => add_nonpos ?_ ?_
    · split_ifs with h
      · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ (infNbr_nonneg p z i))
          (hg _ _ (le_update_state (by rw [h]; decide)))
      · exact le_rfl
    · split_ifs with h
      · exact mul_nonpos_of_nonneg_of_nonpos hγ (hg _ _ (le_update_state (by rw [h]; decide)))
      · exact le_rfl

/-- Sum of the state codes `∑ v, (x v : ℕ)`; its increment between states counts transitions. -/
private def rank (x : Fin N → Fin 3) : ℕ := ∑ v, (x v : ℕ)

private lemma rank_update {x : Fin N → Fin 3} {i : Fin N} {a : Fin 3}
    (h : (a : ℕ) = (x i : ℕ) + 1) : rank (Function.update x i a) = rank x + 1 := by
  have h1 (v : Fin N) : ((Function.update x i a v : Fin 3) : ℕ) =
      (x v : ℕ) + if v = i then 1 else 0 := by
    by_cases hv : v = i
    · subst hv; simp [h]
    · simp [hv]
  simp [rank, h1, sum_add_distrib]

/-- Exponential moment of the number of transitions. -/
private lemma transition_two_pow_rank (p : Matching d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (x : Fin N → Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    ∑ y, ctmcTransition (sirRateMatrix (mult p) β γ) t x y * (2 : ℝ) ^ rank y ≤
      Real.exp ((β * ∑ v, (d v : ℝ) + γ * N) * t) * (2 : ℝ) ^ rank x := by
  refine sum_transition_le (isRateMatrix_sir p hβ hγ) (fun y => ?_) x ht
  rw [sum_rate_mul]
  have h1 : (β * ∑ v, (d v : ℝ) + γ * N) * (2 : ℝ) ^ rank y =
      ∑ i, (β * d i * (2 : ℝ) ^ rank y + γ * (2 : ℝ) ^ rank y) := by
    rw [sum_add_distrib, ← sum_mul, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1]
  have h0 : (0 : ℝ) ≤ 2 ^ rank y := by positivity
  refine sum_le_sum fun i _ => add_le_add ?_ ?_
  · split_ifs with h
    · rw [rank_update (by rw [h]; rfl), pow_succ]
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (infNbr_le p y i) hβ) h0
      linarith
    · positivity
  · split_ifs with h
    · rw [rank_update (by rw [h]; rfl), pow_succ]
      linarith
    · positivity

/-- The total degree of the vertices at which two states differ. -/
private def changeDegree (d : Fin N → ℕ) (x y : Fin N → Fin 3) : ℝ :=
  ∑ v, if x v ≠ y v then (d v : ℝ) else 0

private lemma changeDegree_nonneg (x y : Fin N → Fin 3) : 0 ≤ changeDegree d x y :=
  sum_nonneg fun v _ => by split <;> positivity

private lemma changeDegree_update (x y : Fin N → Fin 3) (i : Fin N) (a : Fin 3) :
    changeDegree d x (Function.update y i a) ≤ changeDegree d x y + d i := by
  have h1 (v : Fin N) : (if x v ≠ Function.update y i a v then (d v : ℝ) else 0) ≤
      (if x v ≠ y v then (d v : ℝ) else 0) + if v = i then (d v : ℝ) else 0 := by
    by_cases hv : v = i
    · subst hv
      have h2 : (0 : ℝ) ≤ if x v ≠ y v then (d v : ℝ) else 0 := by split <;> positivity
      have h3 : (if x v ≠ Function.update y v a v then (d v : ℝ) else 0) ≤ d v := by
        split
        · exact le_rfl
        · positivity
      simpa using h3.trans (le_add_of_nonneg_left h2)
    · simp [hv]
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_add_distrib]
  simp [changeDegree]

private lemma transition_changeDegree (p : Matching d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (x : Fin N → Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    ∑ y, ctmcTransition (sirRateMatrix (mult p) β γ) t x y * changeDegree d x y ≤
      (β + γ) * (∑ v, (d v : ℝ) ^ 2) * t := by
  have hQ := isRateMatrix_sir p hβ hγ
  have h0 : changeDegree d x x = 0 := by simp [changeDegree]
  have h1 := transition_mean_le (Q := sirRateMatrix (mult p) β γ) (changeDegree d x) x
    (B := (β + γ) * ∑ v, (d v : ℝ) ^ 2) ht fun s hs => ?_
  · rwa [h0, zero_add] at h1
  · refine transition_mean_const hQ (fun y => ?_) x hs.1
    rw [sum_rate_mul, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hd : (d i : ℝ) ≤ (d i : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
    have hu (a : Fin 3) := changeDegree_update (d := d) x y i a
    rw [add_mul]
    refine add_le_add ?_ ?_
    · split_ifs
      · have h2 := infNbr_le p y i
        have h3 := infNbr_nonneg p y i
        have h4 : infNbr p y i * (changeDegree d x (Function.update y i 1) - changeDegree d x y) ≤
            infNbr p y i * d i := mul_le_mul_of_nonneg_left (by linarith [hu 1]) h3
        have h5 : infNbr p y i * d i ≤ (d i : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h4.trans h5) hβ
      · positivity
    · split_ifs
      · exact mul_le_mul_of_nonneg_left (by linarith [hu 2]) hγ
      · positivity

end Growth

section ProfileDrift

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

private lemma sum_susceptible_degree_class (x : Fin N → Fin 3) (k : ℕ) :
    (∑ i, if x i = 0 then (d i : ℝ) * (if d i = k then 1 else 0) else 0) = k * susCount d x k := by
  rw [susCount, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : x i = 0 <;> by_cases h2 : d i = k <;> simp [h1, h2]

private lemma one_le_susDegree {x : Fin N → Fin 3} (h : 0 < susDegree d x) : 1 ≤ susDegree d x := by
  have h1 : susDegree d x = ((∑ v, if x v = 0 then d v else 0 : ℕ) : ℝ) := by
    simp [susDegree]
  rw [h1] at h ⊢
  exact_mod_cast Nat.cast_pos.1 h

private lemma profileGap_update {x : Fin N → Fin 3} {i : Fin N} (hi : x i = 0) (s₀ : ℝ) (K : ℕ)
    (θ : ℝ) : profileGap d s₀ K θ (Function.update x i 1) ≤ profileGap d s₀ K θ x + 1 -
      2 * ∑ k ∈ range K,
        (if d i = k then 1 else 0) * (susCount d x k - s₀ * degCount d k * θ ^ k) := by
  have h1 (k : ℕ) : (susCount d (Function.update x i 1) k - s₀ * degCount d k * θ ^ k) ^ 2 =
      (susCount d x k - s₀ * degCount d k * θ ^ k) ^ 2 + (if d i = k then 1 else 0) -
        2 * ((if d i = k then 1 else 0) * (susCount d x k - s₀ * degCount d k * θ ^ k)) := by
    rw [susCount_update hi]
    split_ifs <;> ring
  have h2 : (∑ k ∈ range K, if d i = k then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq]
    split_ifs <;> norm_num
  simp only [profileGap, h1]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith

/-- The constant of the drift estimate. -/
private noncomputable def driftConst (K : ℕ) (a : ℝ) : ℝ :=
  2 + ∑ k ∈ range K, 2 * (k : ℝ) ^ 2 / a ^ 2

private lemma driftConst_nonneg (K : ℕ) (a : ℝ) : 0 ≤ driftConst K a :=
  add_nonneg zero_le_two (sum_nonneg fun _ _ => by positivity)

/-- Infecting a susceptible vertex chosen with probability proportional to its degree does not
increase `profileLyap` on average. -/
private lemma profile_drift {s₀ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1) (K : ℕ) {a : ℝ} (ha : 0 < a)
    (hN : 0 < N)
    (x : Fin N → Fin 3) :
    ∑ i, (if x i = 0 then (d i : ℝ) *
      (profileLyap d s₀ K (a * N) (driftConst K a) (Function.update x i 1) -
        profileLyap d s₀ K (a * N) (driftConst K a) x) else 0) ≤ 0 := by
  set C := driftConst K a with hC
  have hC0 : 0 ≤ C := driftConst_nonneg K a
  by_cases hlt : susDegree d x < a * N
  · refine sum_nonpos fun i _ => ?_
    split_ifs with hi
    · have h1 : susDegree d (Function.update x i 1) < a * N := by
        rw [susDegree_update hi]
        linarith [Nat.cast_nonneg (α := ℝ) (d i)]
      simp [profileLyap, hlt, h1]
    · exact le_rfl
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set M := susDegree d x with hM
  have hMa : a * N ≤ M := not_lt.1 hlt
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hMa
  have hM1 : 1 ≤ M := one_le_susDegree hM0
  obtain ⟨θ, hθ, hgap⟩ := exists_profileGap_lt (d := d) s₀ K x zero_lt_one
  have hδ0 : 0 ≤ 1 / M := by positivity
  have hδ1 : 1 / M ≤ 1 := by rwa [div_le_one hM0]
  have hθ' : θ * (1 - 1 / M) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hθ.1 (by linarith), by nlinarith [hθ.1, hθ.2]⟩
  set θ' := θ * (1 - 1 / M) with hθ'def
  let D : ℕ → ℝ := fun k => susCount d x k - s₀ * degCount d k * θ' ^ k
  have hstep (i : Fin N) (hi : x i = 0) :
      profileLyap d s₀ K (a * N) C (Function.update x i 1) - profileLyap d s₀ K (a * N) C x ≤
        (-C + 1 + profileGap d s₀ K θ' x - profileDist d s₀ K x) -
          2 * ∑ k ∈ range K, (if d i = k then 1 else 0) * D k := by
    have h1 : profileLyap d s₀ K (a * N) C (Function.update x i 1) ≤
        C * (susTotal x - 1) + profileGap d s₀ K θ' (Function.update x i 1) := by
      rw [← susTotal_update hi]
      unfold profileLyap
      split_ifs
      · exact add_nonneg (mul_nonneg hC0 (susTotal_nonneg _)) (profileGap_nonneg _ _ _ _)
      · exact add_le_add le_rfl (profileDist_le s₀ K _ hθ')
    have h2 := profileGap_update (d := d) hi s₀ K θ'
    have h3 : profileLyap d s₀ K (a * N) C x = C * susTotal x + profileDist d s₀ K x := by
      rw [profileLyap, ite_eq_right hlt]
    rw [h3]
    simp only [D]
    linarith
  have hsum : ∑ i, (if x i = 0 then (d i : ℝ) *
      (profileLyap d s₀ K (a * N) C (Function.update x i 1) - profileLyap d s₀ K (a * N) C x)
        else 0) ≤
      M * (-C + 1 + profileGap d s₀ K θ' x - profileDist d s₀ K x) -
        2 * ∑ k ∈ range K, k * susCount d x k * D k := by
    have h1 (i : Fin N) : (if x i = 0 then (d i : ℝ) *
        (profileLyap d s₀ K (a * N) C (Function.update x i 1) - profileLyap d s₀ K (a * N) C x)
          else 0) ≤
        (if x i = 0 then (d i : ℝ) else 0) *
          (-C + 1 + profileGap d s₀ K θ' x - profileDist d s₀ K x) -
        2 * ∑ k ∈ range K,
          (if x i = 0 then (d i : ℝ) * (if d i = k then 1 else 0) else 0) * D k := by
      split_ifs with hi
      · refine (mul_le_mul_of_nonneg_left (hstep i hi) (Nat.cast_nonneg (d i))).trans (le_of_eq ?_)
        rw [mul_sub, mul_left_comm, mul_sum]
        simp only [mul_assoc]
      · simp
    refine (sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_comm]
    simp only [← sum_mul, sum_susceptible_degree_class]
    rfl
  refine hsum.trans ?_
  have hterm (k : ℕ) : M * (D k ^ 2 - (susCount d x k - s₀ * degCount d k * θ ^ k) ^ 2) -
      2 * (k * susCount d x k * D k) ≤ M * (2 * (k : ℝ) ^ 2 / a ^ 2) := by
    obtain ⟨b1, b2⟩ := one_sub_pow_bounds hδ0 hδ1 k
    have hD : D k = susCount d x k - s₀ * degCount d k * θ ^ k * (1 - 1 / M) ^ k := by
      simp only [D, hθ'def, mul_pow]; ring
    have hMδ : M * (1 / M) = 1 := mul_one_div_cancel hM0.ne'
    have c1 := mul_le_mul_of_nonneg_left b1 hM0.le
    have c2 := mul_le_mul_of_nonneg_left b2 hM0.le
    have e1 : M * (1 - k * (1 / M)) = M - k := by linear_combination (-(k : ℝ)) * hMδ
    have e2 : M * (1 - k * (1 / M) + k ^ 2 * (1 / M) ^ 2) = M - k + k ^ 2 * (1 / M) := by
      linear_combination (-(k : ℝ) + k ^ 2 * (1 / M)) * hMδ
    rw [e1] at c1
    rw [e2] at c2
    have hpow1 : (1 - 1 / M) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hdeg := degCount_nonneg (d := d) k
    have hθk : θ ^ k ≤ 1 := pow_le_one₀ hθ.1 hθ.2
    have hθk0 : 0 ≤ θ ^ k := pow_nonneg hθ.1 k
    have hcn : s₀ * degCount d k * θ ^ k ≤ N := by
      have h1 : s₀ * degCount d k ≤ 1 * N :=
        mul_le_mul hs.2.le (degCount_le k) hdeg zero_le_one
      have h2 : s₀ * degCount d k * θ ^ k ≤ 1 * N * 1 :=
        mul_le_mul h1 hθk hθk0 (by positivity)
      linarith
    rw [hD]
    refine profile_term (e := k - M * (1 - (1 - 1 / M) ^ k)) (susCount_nonneg x k)
      (mul_nonneg (mul_nonneg hs.1.le hdeg) hθk0) hcn (pow_nonneg (by linarith) k) hpow1
      (Nat.cast_nonneg k) hM0 ha hMa hN'.le (by ring) (by linarith) ?_
    have h3 : k - M * (1 - (1 - 1 / M) ^ k) ≤ (k : ℝ) ^ 2 * (1 / M) := by linarith
    calc M * (k - M * (1 - (1 - 1 / M) ^ k)) ≤ M * ((k : ℝ) ^ 2 * (1 / M)) :=
          mul_le_mul_of_nonneg_left h3 hM0.le
      _ = k ^ 2 := by linear_combination ((k : ℝ) ^ 2) * hMδ
  have h1 := sum_le_sum fun k (_ : k ∈ range K) => hterm k
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib] at h1
  have h2 : ∑ k ∈ range K, D k ^ 2 = profileGap d s₀ K θ' x := rfl
  have h3 : ∑ k ∈ range K, (susCount d x k - s₀ * degCount d k * θ ^ k) ^ 2 =
      profileGap d s₀ K θ x := rfl
  rw [h2, h3] at h1
  have h4 : C = 2 + ∑ k ∈ range K, 2 * (k : ℝ) ^ 2 / a ^ 2 := rfl
  have h5 : M * (C - 2) = M * ∑ k ∈ range K, 2 * (k : ℝ) ^ 2 / a ^ 2 := by rw [h4]; ring
  have h6 := mul_le_mul_of_nonneg_left hgap.le hM0.le
  linarith

private lemma sum_update_recover {x : Fin N → Fin 3} {i : Fin N} (hi : x i = 1) (f : Fin N → ℝ) :
    (∑ v, if Function.update x i 2 v = 0 then f v else 0) = ∑ v, if x v = 0 then f v else 0 := by
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v = i
  · subst h; simp [hi]
  · simp [h]

private lemma profileLyap_recover {x : Fin N → Fin 3} {i : Fin N} (hi : x i = 1) (s₀ : ℝ) (K : ℕ)
    (a C : ℝ) : profileLyap d s₀ K a C (Function.update x i 2) = profileLyap d s₀ K a C x := by
  have h1 : susDegree d (Function.update x i 2) = susDegree d x :=
    sum_update_recover hi fun v => (d v : ℝ)
  have h2 : susTotal (Function.update x i 2) = susTotal x := sum_update_recover hi fun _ => 1
  have h3 (k : ℕ) : susCount d (Function.update x i 2) k = susCount d x k := by
    rw [susCount_eq, susCount_eq]
    exact sum_update_recover hi fun v => if d v = k then 1 else 0
  simp only [profileLyap, h1, h2, profileDist, profileGap, h3]

/-- By exchangeability, susceptible vertices are infected at rates proportional to their degrees. -/
private lemma exists_infection_rate {m : Matching d → (Fin N → Fin 3) → ℝ} (hm : Invar m)
    (hm0 : ∀ p x, 0 ≤ m p x) (x : Fin N → Fin 3) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ i, x i = 0 → ∑ p, m p x * infNbr p x i = d i * q := by
  by_cases h0 : ∃ h : HalfEdge d, x h.1 = 0
  · obtain ⟨h₀, hh₀⟩ := h0
    refine ⟨∑ p, m p x * (if partner p x h₀ = 1 then 1 else 0), sum_nonneg fun p _ =>
      mul_nonneg (hm0 p x) (by split <;> norm_num), fun i hi => ?_⟩
    have h1 (h : HalfEdge d) (hh : h.1 = i) :
        ∑ p, m p x * (if partner p x h = 1 then 1 else 0) =
          ∑ p, m p x * (if partner p x h₀ = 1 then 1 else 0) :=
      exchange hm x (r := 1) (a := fun _ => h) (b := fun _ => h₀)
        (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
        (fun _ => by rw [hh, hi]) (fun _ => hh₀) fun c => if c 0 = 1 then 1 else 0
    rw [← sum_halfEdge_eq (d := d) i, sum_mul]
    simp only [infNbr, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    split_ifs with hh
    · simpa [hh] using h1 h hh
    · simp [hh]
  · refine ⟨0, le_rfl, fun i hi => ?_⟩
    have hd : d i = 0 := by
      by_contra hne
      exact h0 ⟨⟨i, ⟨0, Nat.pos_of_ne_zero hne⟩⟩, hi⟩
    rw [mul_zero]
    refine sum_eq_zero fun p _ => ?_
    have h1 := infNbr_le p x i
    rw [hd, Nat.cast_zero] at h1
    rw [le_antisymm h1 (infNbr_nonneg p x i), mul_zero]

private lemma lyap_drift {m : Matching d → (Fin N → Fin 3) → ℝ} (hm : Invar m)
    (hm0 : ∀ p x, 0 ≤ m p x) {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) {s₀ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1) (K : ℕ)
    {a : ℝ} (ha : 0 < a) (hN : 0 < N) (x : Fin N → Fin 3) :
    ∑ p, m p x * ∑ z, sirRateMatrix (mult p) β γ x z *
      profileLyap d s₀ K (a * N) (driftConst K a) z ≤ 0 := by
  obtain ⟨q, hq0, hq⟩ := exists_infection_rate hm hm0 x
  set h := profileLyap d s₀ K (a * N) (driftConst K a) with hh
  have h1 (p : Matching d) : m p x * ∑ z, sirRateMatrix (mult p) β γ x z * h z =
      ∑ i, if x i = 0 then
        β * (h (Function.update x i 1) - h x) * (m p x * infNbr p x i) else 0 := by
    rw [sum_rate_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h0 : x i = 0
    · simp only [h0, ite_true]
      rw [ite_eq_right (by decide)]
      ring
    · by_cases h2 : x i = 1
      · rw [hh, profileLyap_recover h2]
        simp [h2]
      · simp [h0, h2]
  rw [sum_congr rfl fun p _ => h1 p, sum_comm]
  have h2 (i : Fin N) : (∑ p, if x i = 0 then
      β * (h (Function.update x i 1) - h x) * (m p x * infNbr p x i) else 0) =
      β * q * (if x i = 0 then (d i : ℝ) * (h (Function.update x i 1) - h x) else 0) := by
    split_ifs with h0
    · rw [← mul_sum, hq i h0]; ring
    · simp
  rw [sum_congr rfl fun i _ => h2 i, ← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ hq0) (profile_drift hs K ha hN x)

/-- The joint law of the pairing and the states at time `t`. -/
private noncomputable def epiLaw (d : Fin N → ℕ) (β γ s₀ t : ℝ) (p : Matching d)
    (x : Fin N → Fin 3) : ℝ := evolve (sirRateMatrix (mult p) β γ) (initLaw d s₀ p) t x

private lemma epiLaw_nonneg {β γ s₀ t : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 < s₀ ∧ s₀ < 1)
    (ht : 0 ≤ t) (p : Matching d) (x : Fin N → Fin 3) : 0 ≤ epiLaw d β γ s₀ t p x :=
  evolve_nonneg (isRateMatrix_sir p hβ hγ) (initLaw_nonneg hs p) ht x

private lemma invar_epiLaw (β γ s₀ t : ℝ) : Invar (epiLaw d β γ s₀ t) :=
  invar_evolve (m := initLaw d s₀) (fun _ _ _ _ => rfl) β γ t

private lemma sum_epiLaw [Nonempty (Matching d)] {β γ s₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (t : ℝ) :
    ∑ x, ∑ p, epiLaw d β γ s₀ t p x = 1 := by
  rw [sum_comm]
  simp only [epiLaw, sum_evolve (isRateMatrix_sir _ hβ hγ)]
  have h := sum_initLaw (d := d) s₀ fun _ => 1
  simpa [stateMean_one] using h

private lemma stateMean_susTotal_le {s₀ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1) {C : ℝ} (hC : 0 ≤ C) :
    stateMean (N := N) s₀ (fun x => C * susTotal x) ≤ C * N := by
  have h1 : stateMean (N := N) s₀ (fun _ => C * N) = C * N := by
    have := stateMean_one (N := N) s₀
    simp only [stateMean, mul_one] at this ⊢
    rw [← sum_mul, this, one_mul]
  rw [← h1]
  refine stateMean_mono hs fun x => mul_le_mul_of_nonneg_left ?_ hC
  calc susTotal x ≤ ∑ _v : Fin N, 1 := sum_le_sum fun v _ => by split <;> norm_num
    _ = N := by simp

private lemma stateMean_add (s₀ : ℝ) (f g : (Fin N → Fin 3) → ℝ) :
    stateMean s₀ (fun x => f x + g x) = stateMean s₀ f + stateMean s₀ g := by
  simp only [stateMean, mul_add, sum_add_distrib]

/-- **The profile estimate.** At each fixed time `t ≥ 0`, the expected squared profile distance
(zeroed out when `susDegree d x < a * N`) is bounded by `(driftConst K a + 1) * N`. -/
private lemma profile_bound [Nonempty (Matching d)] {β γ s₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : 0 < s₀ ∧ s₀ < 1) (K : ℕ) {a : ℝ} (ha : 0 < a) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, ∑ p, epiLaw d β γ s₀ t p x *
      (if susDegree d x < a * N then 0 else profileDist d s₀ K x) ≤ (driftConst K a + 1) * N := by
  set C := driftConst K a with hC
  have hC0 : 0 ≤ C := driftConst_nonneg K a
  let h := profileLyap d s₀ K (a * N) C
  let E : ℝ → ℝ := fun t => ∑ p, ∑ x, epiLaw d β γ s₀ t p x * h x
  have hd (t : ℝ) : HasDerivAt E
      (∑ p, ∑ x, epiLaw d β γ s₀ t p x * ∑ z, sirRateMatrix (mult p) β γ x z * h z) t :=
    HasDerivAt.fun_sum fun p _ => hasDerivAt_evolve _ _ _ t
  have hanti : AntitoneOn E (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs' => ?_
    rw [interior_Ici] at hs'
    rw [(hd s).deriv, sum_comm]
    exact sum_nonpos fun x _ => lyap_drift (invar_epiLaw β γ s₀ s)
      (epiLaw_nonneg hβ hγ hs (Set.mem_Ioi.1 hs').le) hβ γ hs K ha hN x
  have h1 : E t ≤ E 0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have h2 : ∑ x, ∑ p, epiLaw d β γ s₀ t p x *
      (if susDegree d x < a * N then 0 else profileDist d s₀ K x) ≤ E t := by
    rw [sum_comm]
    refine sum_le_sum fun p _ => sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ?_ (epiLaw_nonneg hβ hγ hs ht p x)
    simp only [h, profileLyap]
    split_ifs
    · exact le_rfl
    · exact le_add_of_nonneg_left (mul_nonneg hC0 (susTotal_nonneg x))
  have h3 : E 0 = stateMean s₀ h := by
    rw [← sum_initLaw (d := d) s₀ h]
    simp only [E, epiLaw, evolve_zero]
  have h4 : stateMean s₀ h ≤ (C + 1) * N := by
    have h5 (x : Fin N → Fin 3) : h x ≤ C * susTotal x + ∑ k ∈ range K,
        (∑ v ∈ univ.filter (fun v => d v = k), ((if x v = 0 then 1 else 0) - s₀)) ^ 2 := by
      have h6 : profileGap d s₀ K 1 x = ∑ k ∈ range K,
          (∑ v ∈ univ.filter (fun v => d v = k), ((if x v = 0 then 1 else 0) - s₀)) ^ 2 := by
        refine sum_congr rfl fun k _ => ?_
        congr 1
        rw [one_pow, mul_one, susCount, degCount, mul_sum, ← sum_sub_distrib, sum_filter]
        refine sum_congr rfl fun v _ => ?_
        by_cases h7 : x v = 0 <;> by_cases h8 : d v = k <;> simp [h7, h8]
      rw [← h6]
      simp only [h, profileLyap]
      split_ifs
      · exact add_nonneg (mul_nonneg hC0 (susTotal_nonneg x)) (profileGap_nonneg _ _ _ _)
      · exact add_le_add le_rfl (profileDist_le s₀ K x ⟨zero_le_one, le_rfl⟩)
    refine (stateMean_mono hs h5).trans ?_
    rw [stateMean_add, stateMean_sum]
    have h6 : ∑ k ∈ range K, stateMean s₀ (fun x : Fin N → Fin 3 =>
        (∑ v ∈ univ.filter (fun v => d v = k), ((if x v = 0 then 1 else 0) - s₀)) ^ 2) ≤ N := by
      refine (sum_le_sum fun k _ => stateMean_count_sq hs _).trans ?_
      have h7 : ∑ k ∈ range K, #(univ.filter fun v => d v = k) ≤ N := by
        rw [← card_biUnion fun k _ l _ hkl =>
          disjoint_filter.2 fun v _ h1 h2 => hkl (h1.symm.trans h2)]
        exact (card_le_univ _).trans (by simp)
      exact_mod_cast h7
    have h7 := stateMean_susTotal_le (N := N) hs hC0
    linarith
  linarith

end ProfileDrift

/-! ### Self-loops and parallel edges of a uniform pairing -/

section Uniform

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

/-- The number of pairings with `p h = k` does not depend on `k ≠ h`. -/
private lemma card_pairing_one {h k : HalfEdge d} (hk : h ≠ k) :
    ((Fintype.card (HalfEdge d) : ℝ) - 1) * (∑ p : Matching d, if p.1 h = k then 1 else 0) ≤
      Fintype.card (Matching d) := by
  have h1 (k' : HalfEdge d) (hk' : h ≠ k') : (∑ p : Matching d, if p.1 h = k' then (1 : ℝ) else 0) =
      ∑ p : Matching d, if p.1 h = k then 1 else 0 := by
    have ha : Function.Injective ![h, k] := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    have hb : Function.Injective ![h, k'] := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    obtain ⟨σ, -, hσ⟩ := exists_perm_map (P := fun _ => True) hb ha (fun _ => trivial)
      fun _ => trivial
    have e1 : σ h = h := hσ 0
    have e2 : σ k' = k := hσ 1
    refine Fintype.sum_bijective (conj σ) (conj_bijective σ) _ _ fun p => ?_
    have e3 := conj_apply σ p h
    rw [e1] at e3
    rw [e3, ← e2]
    simp [σ.injective.eq_iff]
  have h2 : ∑ k' ∈ univ.erase h, (∑ p : Matching d, if p.1 h = k' then (1 : ℝ) else 0) ≤
      Fintype.card (Matching d) := by
    rw [sum_comm]
    calc ∑ p : Matching d, ∑ k' ∈ univ.erase h, (if p.1 h = k' then (1 : ℝ) else 0)
        ≤ ∑ _p : Matching d, 1 := sum_le_sum fun p _ => by
          rw [sum_ite_eq]; split_ifs <;> norm_num
      _ = Fintype.card (Matching d) := by simp
  rw [sum_congr rfl fun k' hk' => h1 k' (ne_of_mem_erase hk').symm, sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ h), card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨h⟩),
    Nat.cast_one] at h2
  exact h2

/-- The number of pairings with `p h₁ = k₁` and `p h₂ = k₂` for four different half-edges. -/
private lemma card_pairing_two {h₁ h₂ k₁ k₂ : HalfEdge d}
    (hinj : Function.Injective ![h₁, h₂, k₁, k₂]) :
    ((Fintype.card (HalfEdge d) : ℝ) - 2) * ((Fintype.card (HalfEdge d) : ℝ) - 3) *
      (∑ p : Matching d, if p.1 h₁ = k₁ ∧ p.1 h₂ = k₂ then 1 else 0) ≤
        Fintype.card (Matching d) := by
  have hne : h₁ ≠ h₂ := fun h => absurd (hinj (a₁ := 0) (a₂ := 1) h) (by decide)
  let W : Finset (HalfEdge d) := (univ.erase h₁).erase h₂
  have hW : (#W : ℝ) = (Fintype.card (HalfEdge d) : ℝ) - 2 := by
    have h4 : 2 ≤ Fintype.card (HalfEdge d) := by
      have := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at this
      omega
    rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ h₁),
      card_univ, Nat.sub_sub, Nat.cast_sub h4]
    norm_num
  have h1 (q : HalfEdge d × HalfEdge d) (hq : q ∈ W.offDiag) :
      (∑ p : Matching d, if p.1 h₁ = q.1 ∧ p.1 h₂ = q.2 then (1 : ℝ) else 0) =
        ∑ p : Matching d, if p.1 h₁ = k₁ ∧ p.1 h₂ = k₂ then 1 else 0 := by
    obtain ⟨m1, m2, m3⟩ := mem_offDiag.1 hq
    simp only [W, mem_erase, mem_univ, and_true] at m1 m2
    have hb : Function.Injective ![h₁, h₂, q.1, q.2] :=
      injective_quad hne m1.2.symm m2.2.symm m1.1.symm m2.1.symm m3
    obtain ⟨σ, -, hσ⟩ := exists_perm_map (P := fun _ => True) hb hinj (fun _ => trivial)
      fun _ => trivial
    have e1 : σ h₁ = h₁ := hσ 0
    have e2 : σ h₂ = h₂ := hσ 1
    have e3 : σ q.1 = k₁ := hσ 2
    have e4 : σ q.2 = k₂ := hσ 3
    refine Fintype.sum_bijective (conj σ) (conj_bijective σ) _ _ fun p => ?_
    have f1 := conj_apply σ p h₁
    have f2 := conj_apply σ p h₂
    rw [e1] at f1
    rw [e2] at f2
    rw [f1, f2, ← e3, ← e4]
    simp [σ.injective.eq_iff]
  have h2 : ∑ q ∈ W.offDiag,
      (∑ p : Matching d, if p.1 h₁ = q.1 ∧ p.1 h₂ = q.2 then (1 : ℝ) else 0) ≤
      Fintype.card (Matching d) := by
    rw [sum_comm]
    calc ∑ p : Matching d, ∑ q ∈ W.offDiag, (if p.1 h₁ = q.1 ∧ p.1 h₂ = q.2 then (1 : ℝ) else 0)
        ≤ ∑ _p : Matching d, 1 := sum_le_sum fun p _ => by
          have h3 (q : HalfEdge d × HalfEdge d) : (p.1 h₁ = q.1 ∧ p.1 h₂ = q.2) ↔
              (p.1 h₁, p.1 h₂) = q :=
            ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
          simp only [h3, sum_ite_eq]
          split_ifs <;> norm_num
      _ = Fintype.card (Matching d) := by simp
  have h3 : (#W.offDiag : ℝ) =
      ((Fintype.card (HalfEdge d) : ℝ) - 2) * ((Fintype.card (HalfEdge d) : ℝ) - 3) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, hW]
    ring
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, h3] at h2
  exact h2

/-- The number of pairs of half-edges at a common vertex of which the first belongs to a self-loop
or both belong to parallel edges. -/
private def defect (p : Matching d) : ℝ :=
  ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d, if h₁ ≠ h₂ ∧ h₁.1 = h₂.1 then
    ((if (p.1 h₁).1 = h₁.1 then 1 else 0) +
      if (p.1 h₁).1 = (p.1 h₂).1 ∧ (p.1 h₁).1 ≠ h₁.1 then 1 else 0) else 0

private lemma defect_nonneg (p : Matching d) : 0 ≤ defect p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma sum_same_vertex (f : Fin N → ℝ) :
    (∑ h : HalfEdge d, ∑ h' : HalfEdge d, if h.1 = h'.1 then f h.1 else 0) =
      ∑ v, (d v : ℝ) ^ 2 * f v := by
  have h1 (h : HalfEdge d) : (∑ h' : HalfEdge d, if h.1 = h'.1 then f h.1 else 0) =
      d h.1 * f h.1 := by
    rw [← sum_halfEdge_eq (d := d) h.1, sum_mul]
    exact sum_congr rfl fun h' _ => by by_cases h2 : h.1 = h'.1 <;> simp [h2, eq_comm]
  simp only [h1]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Degree-moment upper bound on the sum of `defect` over all pairings (normalized to `0` in the
large-graph limit under `DegreeApproximation`). -/
private lemma sum_defect_le (hM : 4 ≤ Fintype.card (HalfEdge d)) :
    ∑ p : Matching d, defect p ≤ Fintype.card (Matching d) *
      ((∑ v, (d v : ℝ) ^ 3) / ((Fintype.card (HalfEdge d) : ℝ) - 1) +
        (∑ v, (d v : ℝ) ^ 2) ^ 2 / (((Fintype.card (HalfEdge d) : ℝ) - 2) *
          ((Fintype.card (HalfEdge d) : ℝ) - 3))) := by
  set M : ℝ := (Fintype.card (HalfEdge d) : ℝ) with hMdef
  set c : ℝ := (Fintype.card (Matching d) : ℝ) with hc
  have hM4 : (4 : ℝ) ≤ M := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).2 hM
  have hM1 : 0 < M - 1 := by linarith
  have hM2 : 0 < (M - 2) * (M - 3) := mul_pos (by linarith) (by linarith)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  -- self-loops
  have hloop (h : HalfEdge d) : (∑ p : Matching d, if (p.1 h).1 = h.1 then (1 : ℝ) else 0) ≤
      d h.1 * (c / (M - 1)) := by
    have e1 (p : Matching d) : (if (p.1 h).1 = h.1 then (1 : ℝ) else 0) ≤
        ∑ k : HalfEdge d, if k.1 = h.1 then (if h ≠ k ∧ p.1 h = k then 1 else 0) else 0 := by
      have e2 : ∀ k ∈ univ, (0 : ℝ) ≤
          if k.1 = h.1 then (if h ≠ k ∧ p.1 h = k then 1 else 0) else 0 :=
        fun k _ => by split_ifs <;> norm_num
      split_ifs with h1
      · refine le_trans ?_ (single_le_sum e2 (mem_univ (p.1 h)))
        simp [h1, (p.2 h).1.symm]
      · exact sum_nonneg e2
    refine (sum_le_sum fun p _ => e1 p).trans ?_
    rw [sum_comm, ← sum_halfEdge_eq (d := d) h.1, sum_mul]
    refine sum_le_sum fun k _ => ?_
    split_ifs with h1
    · rw [one_mul, le_div_iff₀ hM1]
      by_cases h2 : h = k
      · simp [h2, hc0]
      · have h3 := card_pairing_one h2
        simp only [ne_eq, h2, not_false_eq_true, true_and]
        rw [mul_comm]
        exact h3
    · simp
  -- parallel edges
  have hpar (h₁ h₂ : HalfEdge d) (h12 : h₁ ≠ h₂) (hv : h₁.1 = h₂.1) :
      (∑ p : Matching d, if (p.1 h₁).1 = (p.1 h₂).1 ∧ (p.1 h₁).1 ≠ h₁.1 then (1 : ℝ) else 0) ≤
        (∑ v, (d v : ℝ) ^ 2) * (c / ((M - 2) * (M - 3))) := by
    have e1 (p : Matching d) :
        (if (p.1 h₁).1 = (p.1 h₂).1 ∧ (p.1 h₁).1 ≠ h₁.1 then (1 : ℝ) else 0) ≤
        ∑ k₁ : HalfEdge d, ∑ k₂ : HalfEdge d, if k₁.1 = k₂.1 then
          (if (k₁ ≠ k₂ ∧ k₁.1 ≠ h₁.1) ∧ p.1 h₁ = k₁ ∧ p.1 h₂ = k₂ then 1 else 0) else 0 := by
      have e2 (k₁ k₂ : HalfEdge d) : (0 : ℝ) ≤ if k₁.1 = k₂.1 then
          (if (k₁ ≠ k₂ ∧ k₁.1 ≠ h₁.1) ∧ p.1 h₁ = k₁ ∧ p.1 h₂ = k₂ then 1 else 0) else 0 := by
        split_ifs <;> norm_num
      split_ifs with h1
      · refine le_trans ?_ (single_le_sum (fun k _ => sum_nonneg fun k' _ => e2 k k')
          (mem_univ (p.1 h₁)))
        refine le_trans ?_ (single_le_sum (fun k' _ => e2 (p.1 h₁) k') (mem_univ (p.1 h₂)))
        have h3 : p.1 h₁ ≠ p.1 h₂ := fun h => h12 (p.1.injective h)
        rw [ite_eq_left h1.1, ite_eq_left ⟨⟨h3, h1.2⟩, rfl, rfl⟩]
      · exact sum_nonneg fun k _ => sum_nonneg fun k' _ => e2 k k'
    have e3 := sum_same_vertex (d := d) fun _ => c / ((M - 2) * (M - 3))
    rw [← sum_mul] at e3
    refine (sum_le_sum fun p _ => e1 p).trans ?_
    rw [← e3, sum_comm]
    refine sum_le_sum fun k₁ _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun k₂ _ => ?_
    split_ifs with h1
    · rw [le_div_iff₀ hM2]
      by_cases h2 : k₁ ≠ k₂ ∧ k₁.1 ≠ h₁.1
      · have h3 : Function.Injective ![h₁, h₂, k₁, k₂] :=
          injective_quad h12 (fun h => h2.2 (by rw [h])) (fun h => h2.2 (by rw [h1, h]))
            (fun h => h2.2 (by rw [hv, h])) (fun h => h2.2 (by rw [h1, hv, h])) h2.1
        have h4 := card_pairing_two h3
        simp only [h2, true_and, ne_eq, not_false_eq_true, and_self]
        linarith
      · simp [h2, hc0]
    · simp
  have hsplit : ∑ p : Matching d, defect p = ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d,
      if h₁ ≠ h₂ ∧ h₁.1 = h₂.1 then
        ((∑ p : Matching d, if (p.1 h₁).1 = h₁.1 then (1 : ℝ) else 0) +
          ∑ p : Matching d,
            if (p.1 h₁).1 = (p.1 h₂).1 ∧ (p.1 h₁).1 ≠ h₁.1 then 1 else 0) else 0 := by
    simp only [defect]
    rw [sum_comm]
    refine sum_congr rfl fun h₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h₂ _ => ?_
    split_ifs
    · rw [sum_add_distrib]
    · simp
  rw [hsplit]
  have hbound (h₁ h₂ : HalfEdge d) : (if h₁ ≠ h₂ ∧ h₁.1 = h₂.1 then
        ((∑ p : Matching d, if (p.1 h₁).1 = h₁.1 then (1 : ℝ) else 0) +
          ∑ p : Matching d, if (p.1 h₁).1 = (p.1 h₂).1 ∧ (p.1 h₁).1 ≠ h₁.1 then 1 else 0) else 0) ≤
      if h₁.1 = h₂.1 then (d h₁.1 * (c / (M - 1)) +
        (∑ v, (d v : ℝ) ^ 2) * (c / ((M - 2) * (M - 3)))) else 0 := by
    have hpos : 0 ≤ d h₁.1 * (c / (M - 1)) + (∑ v, (d v : ℝ) ^ 2) * (c / ((M - 2) * (M - 3))) := by
      positivity
    by_cases h1 : h₁.1 = h₂.1
    · by_cases h2 : h₁ = h₂
      · rw [ite_eq_right (fun h => h.1 h2), ite_eq_left h1]; exact hpos
      · rw [ite_eq_left ⟨h2, h1⟩, ite_eq_left h1]
        exact add_le_add (hloop h₁) (hpar h₁ h₂ h2 h1)
    · rw [ite_eq_right (fun h => h1 h.2), ite_eq_right h1]
  refine (sum_le_sum fun h₁ _ => sum_le_sum fun h₂ _ => hbound h₁ h₂).trans (le_of_eq ?_)
  rw [sum_same_vertex fun v => d v * (c / (M - 1)) +
    (∑ v, (d v : ℝ) ^ 2) * (c / ((M - 2) * (M - 3)))]
  simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  have e1 : ∑ v, (d v : ℝ) ^ 2 * d v = ∑ v, (d v : ℝ) ^ 3 := sum_congr rfl fun v _ => by ring
  rw [e1]
  ring

end Uniform

/-! ### Pairs and triples in terms of half-edges -/

section Counts

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

private lemma mult_cast (p : Matching d) (v w : Fin N) :
    (mult p v w : ℝ) = ∑ h : HalfEdge d, if h.1 = v ∧ (p.1 h).1 = w then 1 else 0 := by
  rw [mult, card_filter]
  push_cast
  rfl

private lemma mult_comm_cast (p : Matching d) (v w : Fin N) :
    (mult p v w : ℝ) = ∑ h : HalfEdge d, if h.1 = w ∧ (p.1 h).1 = v then 1 else 0 := by
  rw [mult_cast]
  refine Fintype.sum_bijective p.1 p.1.bijective _ _ fun h => ?_
  rw [(p.2 h).2]
  simp only [and_comm]

/-- The number of susceptible half-edges matched to a half-edge of a vertex in state `A`. -/
private def pairCount (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) : ℝ :=
  ∑ h : HalfEdge d, if x h.1 = 0 ∧ partner p x h = A then 1 else 0

/-- The number of ordered pairs of distinct half-edges at a common susceptible vertex that are
matched to half-edges of vertices in states `A` and `I`. -/
private def tripleCount (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) : ℝ :=
  ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d, if h₁ ≠ h₂ ∧ h₁.1 = h₂.1 then
    (if x h₁.1 = 0 ∧ partner p x h₁ = A ∧ partner p x h₂ = 1 then 1 else 0) else 0

private lemma pairs_right_cast (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) :
    (pairs N d p x A 0 : ℝ) =
      ∑ h : HalfEdge d, if (x h.1 = 0 ∧ partner p x h = A) ∧ (p.1 h).1 ≠ h.1 then 1 else 0 := by
  have h1 (v w : Fin N) : (((if v ≠ w ∧ x v = A ∧ x w = 0 then mult p v w else 0 : ℕ)) : ℝ) =
      ∑ h : HalfEdge d, if v = (p.1 h).1 then (if w = h.1 then
        (if (x h.1 = 0 ∧ partner p x h = A) ∧ (p.1 h).1 ≠ h.1 then 1 else 0) else 0) else 0 := by
    split_ifs with h2
    · rw [mult_comm_cast]
      refine sum_congr rfl fun h _ => ?_
      by_cases h3 : v = (p.1 h).1
      · by_cases h4 : w = h.1
        · subst h3 h4; simp [partner, h2.1, h2.2.1, h2.2.2]
        · simp [h4, Ne.symm h4]
      · simp [h3, Ne.symm h3]
    · rw [Nat.cast_zero]
      symm
      refine sum_eq_zero fun h _ => ?_
      by_cases h3 : v = (p.1 h).1
      · by_cases h4 : w = h.1
        · subst h3 h4
          have : ¬ ((x h.1 = 0 ∧ partner p x h = A) ∧ (p.1 h).1 ≠ h.1) := fun h5 =>
            h2 ⟨h5.2, h5.1.2, h5.1.1⟩
          simp [this]
        · simp [h4]
      · simp [h3]
  simp only [pairs, Nat.cast_sum, h1]
  rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
  exact sum_congr rfl fun h _ => by simp

private lemma pairs_left_cast (p : Matching d) (x : Fin N → Fin 3) :
    (pairs N d p x 0 1 : ℝ) = pairCount p x 1 := by
  have h1 (v w : Fin N) : (((if v ≠ w ∧ x v = 0 ∧ x w = 1 then mult p v w else 0 : ℕ)) : ℝ) =
      ∑ h : HalfEdge d, if v = h.1 then (if w = (p.1 h).1 then
        (if x h.1 = 0 ∧ partner p x h = 1 then 1 else 0) else 0) else 0 := by
    split_ifs with h2
    · rw [mult_cast]
      refine sum_congr rfl fun h _ => ?_
      by_cases h3 : v = h.1
      · by_cases h4 : w = (p.1 h).1
        · subst h3 h4; simp [partner, h2.2.1, h2.2.2]
        · simp [h4, Ne.symm h4]
      · simp [h3, Ne.symm h3]
    · rw [Nat.cast_zero]
      symm
      refine sum_eq_zero fun h _ => ?_
      by_cases h3 : v = h.1
      · by_cases h4 : w = (p.1 h).1
        · subst h3 h4
          have : ¬ (x h.1 = 0 ∧ partner p x h = 1) := fun h5 => h2 ⟨fun h6 => by
            have h7 := h5.2
            rw [partner, ← h6, h5.1] at h7
            exact absurd h7 (by decide), h5⟩
          simp [this]
        · simp [h4]
      · simp [h3]
  simp only [pairs, Nat.cast_sum, h1]
  rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
  exact sum_congr rfl fun h _ => by simp

private lemma triples_cast (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) :
    (triples N d p x A 0 1 : ℝ) = ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d,
      if h₁.1 = h₂.1 ∧ ((p.1 h₁).1 ≠ h₁.1 ∧ (p.1 h₂).1 ≠ h₁.1 ∧ (p.1 h₁).1 ≠ (p.1 h₂).1) ∧
        x h₁.1 = 0 ∧ partner p x h₁ = A ∧ partner p x h₂ = 1 then 1 else 0 := by
  have h1 (v w z : Fin N) : (((if v ≠ w ∧ w ≠ z ∧ v ≠ z ∧ x v = A ∧ x w = 0 ∧ x z = 1
      then mult p v w * mult p w z else 0 : ℕ)) : ℝ) =
      ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d, if v = (p.1 h₁).1 then (if w = h₁.1 then
        (if z = (p.1 h₂).1 then (if h₁.1 = h₂.1 ∧ ((p.1 h₁).1 ≠ h₁.1 ∧ (p.1 h₂).1 ≠ h₁.1 ∧
          (p.1 h₁).1 ≠ (p.1 h₂).1) ∧ x h₁.1 = 0 ∧ partner p x h₁ = A ∧ partner p x h₂ = 1
            then 1 else 0) else 0) else 0) else 0 := by
    split_ifs with h2
    · rw [Nat.cast_mul, mult_comm_cast, mult_cast, sum_mul_sum]
      refine sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => ?_
      by_cases h3 : v = (p.1 h₁).1
      · by_cases h4 : w = h₁.1
        · by_cases h5 : z = (p.1 h₂).1
          · subst h3 h4 h5
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2
            by_cases h6 : h₁.1 = h₂.1
            · have h7 : h₂.1 = h₁.1 := h6.symm
              simp [partner, a1, a2.symm, a3, a4, a5, a6, h7]
            · simp [h6, Ne.symm h6]
          · simp [h5, Ne.symm h5]
        · simp [h4, Ne.symm h4]
      · simp [h3, Ne.symm h3]
    · rw [Nat.cast_zero]
      symm
      refine sum_eq_zero fun h₁ _ => sum_eq_zero fun h₂ _ => ?_
      by_cases h3 : v = (p.1 h₁).1
      · by_cases h4 : w = h₁.1
        · by_cases h5 : z = (p.1 h₂).1
          · rw [ite_eq_left h3, ite_eq_left h4, ite_eq_left h5]
            refine ite_eq_right fun h6 => h2 ?_
            obtain ⟨b1, ⟨b2, b3, b4⟩, b5, b6, b7⟩ := h6
            rw [h3, h4, h5]
            exact ⟨b2, b3.symm, b4, b6, b5, b7⟩
          · simp [h5]
        · simp [h4]
      · simp [h3]
  simp only [triples, Nat.cast_sum, h1]
  have h2 (F : Fin N → Fin N → Fin N → HalfEdge d → HalfEdge d → ℝ) :
      ∑ v, ∑ w, ∑ z, ∑ h₁, ∑ h₂, F v w z h₁ h₂ = ∑ h₁, ∑ h₂, ∑ v, ∑ w, ∑ z, F v w z h₁ h₂ := by
    calc ∑ v, ∑ w, ∑ z, ∑ h₁, ∑ h₂, F v w z h₁ h₂
        = ∑ v, ∑ w, ∑ h₁, ∑ h₂, ∑ z, F v w z h₁ h₂ :=
          sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
            rw [sum_comm]; exact sum_congr rfl fun h₁ _ => sum_comm
      _ = ∑ v, ∑ h₁, ∑ h₂, ∑ w, ∑ z, F v w z h₁ h₂ := sum_congr rfl fun v _ => by
            rw [sum_comm]; exact sum_congr rfl fun h₁ _ => sum_comm
      _ = ∑ h₁, ∑ h₂, ∑ v, ∑ w, ∑ z, F v w z h₁ h₂ := by
            rw [sum_comm]; exact sum_congr rfl fun h₁ _ => sum_comm
  rw [h2]
  exact sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => by simp

end Counts

section Truncation

open Finset

variable {N : ℕ} {d : Fin N → ℕ}

/-- Ordered pairs of different half-edges at a common susceptible vertex of degree at most `K`. -/
private def pairSet (d : Fin N → ℕ) (K : ℕ) (x : Fin N → Fin 3) :
    Finset (HalfEdge d × HalfEdge d) :=
  univ.filter fun q => q.1 ≠ q.2 ∧ q.1.1 = q.2.1 ∧ x q.1.1 = 0 ∧ d q.1.1 ≤ K

/-- The indicator of the state `A`. -/
private def stateInd (A c : Fin 3) : ℝ := if c = A then 1 else 0

/-- The part of `tripleCount` at vertices of degree at most `K`. -/
private def tripleTrunc (K : ℕ) (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) : ℝ :=
  ∑ q ∈ pairSet d K x, pairWeight (stateInd A) (stateInd 1) p x q

/-- The number of ordered pairs of different half-edges at a common susceptible vertex. -/
private def pairTotal (d : Fin N → ℕ) (x : Fin N → Fin 3) : ℝ :=
  ∑ v, if x v = 0 then (d v : ℝ) * ((d v : ℝ) - 1) else 0

/-- The sum of the squared degrees larger than `K`. -/
private def degreeTail (d : Fin N → ℕ) (K : ℕ) : ℝ := ∑ v, if K < d v then (d v : ℝ) ^ 2 else 0

private lemma stateInd_bounds (A c : Fin 3) : 0 ≤ stateInd A c ∧ stateInd A c ≤ 1 := by
  unfold stateInd; split <;> norm_num

private lemma tripleCount_sub_trunc (K : ℕ) (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) :
    0 ≤ tripleCount p x A - tripleTrunc K p x A ∧
      tripleCount p x A - tripleTrunc K p x A ≤ degreeTail d K := by
  have h1 : tripleTrunc K p x A = ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d,
      if h₁ ≠ h₂ ∧ h₁.1 = h₂.1 then (if (x h₁.1 = 0 ∧ d h₁.1 ≤ K) ∧ partner p x h₁ = A ∧
        partner p x h₂ = 1 then 1 else 0) else 0 := by
    rw [tripleTrunc, pairSet, sum_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => ?_
    simp only [pairWeight, stateInd]
    by_cases a1 : h₁ = h₂ <;> by_cases a2 : h₁.1 = h₂.1 <;> by_cases a3 : x h₁.1 = 0 <;>
      by_cases a4 : d h₁.1 ≤ K <;> by_cases a5 : partner p x h₁ = A <;>
      by_cases a6 : partner p x h₂ = 1 <;> simp [a1, a2, a3, a4, a5, a6]
  have h2 : degreeTail d K = ∑ h : HalfEdge d, ∑ h' : HalfEdge d,
      if h.1 = h'.1 then (if K < d h.1 then 1 else 0) else 0 := by
    rw [sum_same_vertex fun v => if K < d v then 1 else 0, degreeTail]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  rw [h1, h2, tripleCount]
  simp only [← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun h₁ _ => sum_nonneg fun h₂ _ => ?_
    by_cases a1 : h₁ ≠ h₂ ∧ h₁.1 = h₂.1
    · rw [ite_eq_left a1, ite_eq_left a1]
      by_cases a3 : x h₁.1 = 0 <;> by_cases a4 : d h₁.1 ≤ K <;>
        by_cases a5 : partner p x h₁ = A <;>
        by_cases a6 : partner p x h₂ = 1 <;> simp [a3, a4, a5, a6]
    · simp [a1]
  · refine sum_le_sum fun h₁ _ => sum_le_sum fun h₂ _ => ?_
    by_cases a1 : h₁ ≠ h₂ ∧ h₁.1 = h₂.1
    · rw [ite_eq_left a1, ite_eq_left a1, ite_eq_left a1.2]
      by_cases a3 : x h₁.1 = 0 <;> by_cases a4 : d h₁.1 ≤ K <;>
        by_cases a5 : partner p x h₁ = A <;>
        by_cases a6 : partner p x h₂ = 1 <;>
        simp [a3, a4, a5, a6, not_lt.2, lt_of_not_ge]
    · rw [ite_eq_right a1, ite_eq_right a1, sub_zero]
      split_ifs <;> norm_num

private lemma card_pairSet (K : ℕ) (x : Fin N → Fin 3) :
    (#(pairSet d K x) : ℝ) =
      ∑ v, if x v = 0 ∧ d v ≤ K then (d v : ℝ) * ((d v : ℝ) - 1) else 0 := by
  have h1 : (#(pairSet d K x) : ℝ) = ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d,
      if h₁ ≠ h₂ ∧ h₁.1 = h₂.1 ∧ x h₁.1 = 0 ∧ d h₁.1 ≤ K then 1 else 0 := by
    rw [pairSet, card_filter, Nat.cast_sum, ← univ_product_univ, sum_product]
    push_cast
    rfl
  have h2 (h₁ : HalfEdge d) : (∑ h₂ : HalfEdge d,
      if h₁ ≠ h₂ ∧ h₁.1 = h₂.1 ∧ x h₁.1 = 0 ∧ d h₁.1 ≤ K then (1 : ℝ) else 0) =
      if x h₁.1 = 0 ∧ d h₁.1 ≤ K then (d h₁.1 : ℝ) - 1 else 0 := by
    split_ifs with h3
    · have h4 (h₂ : HalfEdge d) :
          (if h₁ ≠ h₂ ∧ h₁.1 = h₂.1 ∧ x h₁.1 = 0 ∧ d h₁.1 ≤ K then (1 : ℝ) else 0) =
          (if h₂.1 = h₁.1 then 1 else 0) - if h₂ = h₁ then 1 else 0 := by
        by_cases h5 : h₂ = h₁
        · subst h5; simp
        · by_cases h6 : h₂.1 = h₁.1
          · have h7 : ¬ h₁ = h₂ := fun h => h5 h.symm
            simp [h5, h6, h7, h3]
          · have h7 : ¬ h₁.1 = h₂.1 := fun h => h6 h.symm
            simp [h5, h6, h7]
      simp only [h4, sum_sub_distrib, sum_halfEdge_eq]
      simp
    · exact sum_eq_zero fun h₂ _ => ite_eq_right fun h => h3 h.2.2
  rw [h1, sum_congr rfl fun h₁ _ => h2 h₁, Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> simp

private lemma pairTotal_sub_card (K : ℕ) (x : Fin N → Fin 3) :
    0 ≤ pairTotal d x - #(pairSet d K x) ∧ pairTotal d x - #(pairSet d K x) ≤ degreeTail d K := by
  rw [card_pairSet, pairTotal, degreeTail, ← sum_sub_distrib]
  have h0 (v : Fin N) := mul_pred_nonneg (d v)
  constructor
  · refine sum_nonneg fun v _ => ?_
    by_cases a3 : x v = 0 <;> by_cases a4 : d v ≤ K <;> simp [a3, a4, h0 v]
  · refine sum_le_sum fun v _ => ?_
    have h1 : (d v : ℝ) * ((d v : ℝ) - 1) ≤ (d v : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (d v)]
    by_cases a4 : d v ≤ K
    · by_cases a3 : x v = 0 <;> simp [a3, a4, not_lt.2 a4]
    · by_cases a3 : x v = 0
      · simpa [a3, a4, not_le.1 a4] using h1
      · simp [a3, a4, not_le.1 a4]

private lemma pairs_le_pairCount (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) :
    0 ≤ pairCount p x A - pairs N d p x A 0 ∧
      pairCount p x A - pairs N d p x A 0 ≤ defect p := by
  rw [pairs_right_cast, pairCount, defect, ← sum_sub_distrib]
  have h0 (h₁ h₂ : HalfEdge d) : (0 : ℝ) ≤ if h₁ ≠ h₂ ∧ h₁.1 = h₂.1 then
      ((if (p.1 h₁).1 = h₁.1 then 1 else 0) +
        if (p.1 h₁).1 = (p.1 h₂).1 ∧ (p.1 h₁).1 ≠ h₁.1 then 1 else 0) else 0 := by
    split_ifs <;> norm_num
  constructor
  · refine sum_nonneg fun h _ => ?_
    by_cases a1 : x h.1 = 0 ∧ partner p x h = A <;> by_cases a2 : (p.1 h).1 = h.1 <;> simp [a1, a2]
  · refine sum_le_sum fun h _ => ?_
    by_cases a2 : (p.1 h).1 = h.1
    · refine le_trans ?_ (single_le_sum (fun h' _ => h0 h h') (mem_univ (p.1 h)))
      have b1 : h ≠ p.1 h ∧ h.1 = (p.1 h).1 := ⟨(p.2 h).1.symm, a2.symm⟩
      rw [ite_eq_left b1]
      by_cases a1 : x h.1 = 0 ∧ partner p x h = A <;> simp [a1, a2]
    · refine le_trans ?_ (sum_nonneg fun h' _ => h0 h h')
      by_cases a1 : x h.1 = 0 ∧ partner p x h = A <;> simp [a1, a2]

private lemma triples_le_tripleCount (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) :
    0 ≤ tripleCount p x A - triples N d p x A 0 1 ∧
      tripleCount p x A - triples N d p x A 0 1 ≤ defect p := by
  rw [triples_cast, tripleCount, defect]
  simp only [← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun h₁ _ => sum_nonneg fun h₂ _ => ?_
    by_cases a1 : h₁.1 = h₂.1 ∧ ((p.1 h₁).1 ≠ h₁.1 ∧ (p.1 h₂).1 ≠ h₁.1 ∧
        (p.1 h₁).1 ≠ (p.1 h₂).1) ∧ x h₁.1 = 0 ∧ partner p x h₁ = A ∧ partner p x h₂ = 1
    · have b1 : h₁ ≠ h₂ ∧ h₁.1 = h₂.1 := ⟨fun h => a1.2.1.2.2 (by rw [h]), a1.1⟩
      rw [ite_eq_left a1, ite_eq_left b1, ite_eq_left a1.2.2, sub_self]
    · rw [ite_eq_right a1, sub_zero]
      split_ifs <;> norm_num
  · refine sum_le_sum fun h₁ _ => sum_le_sum fun h₂ _ => ?_
    by_cases a1 : h₁ ≠ h₂ ∧ h₁.1 = h₂.1
    · rw [ite_eq_left a1, ite_eq_left a1]
      by_cases a2 : x h₁.1 = 0 ∧ partner p x h₁ = A ∧ partner p x h₂ = 1
      · rw [ite_eq_left a2]
        by_cases a3 : (p.1 h₁).1 = h₁.1
        · simp only [a3]
          split_ifs <;> norm_num
        · by_cases a4 : (p.1 h₁).1 = (p.1 h₂).1
          · have b1 : (p.1 h₁).1 = (p.1 h₂).1 ∧ (p.1 h₁).1 ≠ h₁.1 := ⟨a4, a3⟩
            rw [ite_eq_right a3, ite_eq_left b1]
            split_ifs <;> norm_num
          · have a5 : (p.1 h₂).1 ≠ h₁.1 := fun h => by
              have h7 := a2.2.2
              rw [partner, h, a2.1] at h7
              exact absurd h7 (by decide)
            have b1 : h₁.1 = h₂.1 ∧ ((p.1 h₁).1 ≠ h₁.1 ∧ (p.1 h₂).1 ≠ h₁.1 ∧
              (p.1 h₁).1 ≠ (p.1 h₂).1) ∧ x h₁.1 = 0 ∧ partner p x h₁ = A ∧ partner p x h₂ = 1 :=
              ⟨a1.2, ⟨a3, a5, a4⟩, a2⟩
            rw [ite_eq_left b1]
            split_ifs <;> norm_num
      · rw [ite_eq_right a2]
        split_ifs <;> norm_num
    · rw [ite_eq_right a1, ite_eq_right a1, zero_sub]
      split_ifs <;> norm_num

private lemma card_susceptible_halfEdges (x : Fin N → Fin 3) :
    (#(univ.filter fun h : HalfEdge d => x h.1 = 0) : ℝ) = susDegree d x := by
  rw [card_filter]
  push_cast
  rw [Fintype.sum_sigma, susDegree]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

private lemma pairCount_eq_filter (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) :
    pairCount p x A =
      ∑ h ∈ univ.filter (fun h : HalfEdge d => x h.1 = 0), stateInd A (partner p x h) := by
  rw [pairCount, sum_filter]
  refine sum_congr rfl fun h _ => ?_
  by_cases a1 : x h.1 = 0 <;> by_cases a2 : partner p x h = A <;> simp [stateInd, a1, a2]

private lemma pairCount_nonneg (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) :
    0 ≤ pairCount p x A := sum_nonneg fun _ _ => by split <;> norm_num

private lemma pairCount_le (p : Matching d) (x : Fin N → Fin 3) (A : Fin 3) :
    pairCount p x A ≤ susDegree d x := by
  rw [pairCount_eq_filter, ← card_susceptible_halfEdges]
  calc ∑ h ∈ univ.filter (fun h : HalfEdge d => x h.1 = 0), stateInd A (partner p x h)
      ≤ ∑ _h ∈ univ.filter (fun h : HalfEdge d => x h.1 = 0), 1 :=
        sum_le_sum fun h _ => (stateInd_bounds A _).2
    _ = _ := by simp

private lemma vertex_sum_le (K : ℕ) (h : HalfEdge d) :
    (∑ h' : HalfEdge d, if d h.1 ≤ K then (if h'.1 = h.1 then (1 : ℝ) else 0) else 0) ≤ K := by
  split_ifs with h1
  · rw [sum_halfEdge_eq]; exact_mod_cast h1
  · simp

private lemma sum_pairSet_left (K : ℕ) (x : Fin N → Fin 3) (h : HalfEdge d) :
    ∑ q ∈ pairSet d K x, same h q.1 ≤ K := by
  refine le_trans ?_ (vertex_sum_le K h)
  rw [pairSet, sum_filter, ← univ_product_univ, sum_product,
    Fintype.sum_eq_single h fun h₁ h1 => sum_eq_zero fun h₂ _ => by simp [same, Ne.symm h1]]
  refine sum_le_sum fun h₂ _ => ?_
  by_cases a1 : h ≠ h₂ ∧ h.1 = h₂.1 ∧ x h.1 = 0 ∧ d h.1 ≤ K
  · rw [ite_eq_left a1, ite_eq_left a1.2.2.2, ite_eq_left a1.2.1.symm, same_self]
  · rw [ite_eq_right a1]
    split_ifs <;> norm_num

private lemma sum_pairSet_right (K : ℕ) (x : Fin N → Fin 3) (h : HalfEdge d) :
    ∑ q ∈ pairSet d K x, same h q.2 ≤ K := by
  refine le_trans ?_ (vertex_sum_le K h)
  rw [pairSet, sum_filter, ← univ_product_univ, sum_product_right,
    Fintype.sum_eq_single h fun h₁ h1 => sum_eq_zero fun h₂ _ => by simp [same, Ne.symm h1]]
  refine sum_le_sum fun h₁ _ => ?_
  by_cases a1 : h₁ ≠ h ∧ h₁.1 = h.1 ∧ x h₁.1 = 0 ∧ d h₁.1 ≤ K
  · have a2 : d h.1 ≤ K := by rw [← a1.2.1]; exact a1.2.2.2
    rw [ite_eq_left a1, ite_eq_left a2, ite_eq_left a1.2.1, same_self]
  · rw [ite_eq_right a1]
    split_ifs <;> norm_num

/-- Concentration of the truncated triple count under an exchangeable weight. -/
private lemma tripleTrunc_variance {m : Matching d → (Fin N → Fin 3) → ℝ} (hm : Invar m)
    (hm0 : ∀ p x, 0 ≤ m p x) (x : Fin N → Fin 3) (K : ℕ) (A : Fin 3) :
    ∑ p, m p x * (susDegree d x ^ 2 * tripleTrunc K p x A -
        #(pairSet d K x) * (pairCount p x A * pairCount p x 1)) ^ 2 ≤
      (∑ p, m p x) * (18 * (K : ℝ) ^ 2 * susDegree d x ^ 5) := by
  have h1 := pair_variance hm hm0 x (stateInd_bounds A) (stateInd_bounds 1)
    (U := univ.filter fun h : HalfEdge d => x h.1 = 0) (fun h => by simp) (Pr := pairSet d K x)
    (fun q hq => by
      obtain ⟨-, a1, a2, a3, a4⟩ := mem_filter.1 hq
      exact ⟨by simp [a3], by simp [← a2, a3], a1⟩)
    (Nat.cast_nonneg K) (fun h _ => sum_pairSet_left K x h) fun h _ => sum_pairSet_right K x h
  simpa only [card_susceptible_halfEdges, ← pairCount_eq_filter, tripleTrunc] using h1

/-- The number of half-edges at `v` matched to a half-edge of a vertex at which two states
differ. -/
private def changedNbr (p : Matching d) (x y : Fin N → Fin 3) (v : Fin N) : ℝ :=
  ∑ h : HalfEdge d, if h.1 = v ∧ x (p.1 h).1 ≠ y (p.1 h).1 then 1 else 0

private lemma changedNbr_le (p : Matching d) (x y : Fin N → Fin 3) (v : Fin N) :
    0 ≤ changedNbr p x y v ∧ changedNbr p x y v ≤ d v := by
  constructor
  · exact sum_nonneg fun h _ => by split <;> norm_num
  · rw [← sum_halfEdge_eq v]
    refine sum_le_sum fun h _ => ?_
    by_cases h1 : h.1 = v
    · simp only [h1, true_and, ite_true]; split <;> norm_num
    · simp [h1]

private lemma sum_changed_halfEdge (x y : Fin N → Fin 3) :
    (∑ h : HalfEdge d, if x h.1 ≠ y h.1 then (1 : ℝ) else 0) = changeDegree d x y := by
  rw [Fintype.sum_sigma, changeDegree]
  refine sum_congr rfl fun v _ => ?_
  dsimp only
  split_ifs <;> simp

private lemma sum_changed_partner (p : Matching d) (x y : Fin N → Fin 3) :
    (∑ h : HalfEdge d, if x (p.1 h).1 ≠ y (p.1 h).1 then (1 : ℝ) else 0) = changeDegree d x y := by
  rw [← sum_changed_halfEdge]
  exact Fintype.sum_bijective p.1 p.1.bijective _ _ fun h => rfl

private lemma sum_changedNbr (p : Matching d) (x y : Fin N → Fin 3) :
    ∑ v, changedNbr p x y v = changeDegree d x y := by
  rw [← sum_changed_partner p]
  simp only [changedNbr]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  by_cases h1 : x (p.1 h).1 = y (p.1 h).1 <;> simp [h1]

private lemma abs_ind_sub_le {a b : Prop} [Decidable a] [Decidable b] {r : ℝ} (hr : 0 ≤ r)
    (h : (a ↔ b) ∨ 1 ≤ r) : |(if a then (1 : ℝ) else 0) - (if b then 1 else 0)| ≤ r := by
  by_cases ha : a <;> by_cases hb : b <;> simp only [ha, hb, ite_true, ite_false] <;>
    rcases h with h | h <;> first | (exact absurd h (by tauto)) | (norm_num; linarith)

private lemma abs_pairCount_sub_le (p : Matching d) (x y : Fin N → Fin 3) (A : Fin 3) :
    |pairCount p x A - pairCount p y A| ≤ 2 * changeDegree d x y := by
  rw [two_mul]
  nth_rw 1 [← sum_changed_halfEdge]
  rw [← sum_changed_partner p, pairCount, pairCount, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
  refine abs_ind_sub_le (by split_ifs <;> norm_num) ?_
  by_cases h1 : x h.1 = y h.1
  · by_cases h2 : x (p.1 h).1 = y (p.1 h).1
    · left; rw [partner, partner, h1, h2]
    · right; rw [ite_eq_left h2]; split_ifs <;> norm_num
  · right; rw [ite_eq_left h1]; split_ifs <;> norm_num

private lemma abs_tripleCount_sub_le (p : Matching d) (x y : Fin N → Fin 3) (A : Fin 3) :
    |tripleCount p x A - tripleCount p y A| ≤
      ∑ v, ((if x v ≠ y v then (d v : ℝ) ^ 2 else 0) + 2 * (d v * changedNbr p x y v)) := by
  have h1 : ∑ v, ((if x v ≠ y v then (d v : ℝ) ^ 2 else 0) + 2 * (d v * changedNbr p x y v)) =
      ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d, if h₁.1 = h₂.1 then
        ((if x h₁.1 ≠ y h₁.1 then (1 : ℝ) else 0) +
          (if x (p.1 h₁).1 ≠ y (p.1 h₁).1 then 1 else 0) +
          if x (p.1 h₂).1 ≠ y (p.1 h₂).1 then 1 else 0) else 0 := by
    have e1 := sum_same_vertex (d := d) fun v => if x v ≠ y v then 1 else 0
    have e2 : ∑ v, (d v : ℝ) * changedNbr p x y v = ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d,
        if h₁.1 = h₂.1 then (if x (p.1 h₁).1 ≠ y (p.1 h₁).1 then (1 : ℝ) else 0) else 0 := by
      have e3 (h₁ : HalfEdge d) : (∑ h₂ : HalfEdge d,
          if h₁.1 = h₂.1 then (if x (p.1 h₁).1 ≠ y (p.1 h₁).1 then (1 : ℝ) else 0) else 0) =
          ∑ v, d v * if h₁.1 = v ∧ x (p.1 h₁).1 ≠ y (p.1 h₁).1 then (1 : ℝ) else 0 := by
        rw [Fintype.sum_eq_single h₁.1 fun v hv => by simp [Ne.symm hv],
          ← sum_halfEdge_eq (d := d) h₁.1, sum_mul]
        refine sum_congr rfl fun h₂ _ => ?_
        by_cases e4 : h₂.1 = h₁.1
        · simp [e4]
        · simp [e4, Ne.symm e4]
      rw [sum_congr rfl fun h₁ _ => e3 h₁, sum_comm]
      simp only [changedNbr, mul_sum]
    have e5 : ∑ v, (d v : ℝ) * changedNbr p x y v = ∑ h₁ : HalfEdge d, ∑ h₂ : HalfEdge d,
        if h₁.1 = h₂.1 then (if x (p.1 h₂).1 ≠ y (p.1 h₂).1 then (1 : ℝ) else 0) else 0 := by
      rw [e2, sum_comm]
      exact sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => by simp only [eq_comm]
    rw [sum_add_distrib, ← mul_sum, two_mul]
    nth_rw 1 [e2]
    rw [e5]
    have e6 : (∑ v, if x v ≠ y v then (d v : ℝ) ^ 2 else 0) =
        ∑ v, (d v : ℝ) ^ 2 * if x v ≠ y v then 1 else 0 :=
      sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [e6, ← e1, ← add_assoc]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => ?_
    split_ifs <;> simp
  rw [h1, tripleCount, tripleCount, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h₁ _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h₂ _ => ?_)
  by_cases a1 : h₁ ≠ h₂ ∧ h₁.1 = h₂.1
  · rw [ite_eq_left a1, ite_eq_left a1, ite_eq_left a1.2]
    refine abs_ind_sub_le (by split_ifs <;> norm_num) ?_
    by_cases c1 : x h₁.1 = y h₁.1
    · by_cases c2 : x (p.1 h₁).1 = y (p.1 h₁).1
      · by_cases c3 : x (p.1 h₂).1 = y (p.1 h₂).1
        · left; simp only [partner, c1, c2, c3]
        · right; rw [ite_eq_left c3]; split_ifs <;> norm_num
      · right; rw [ite_eq_left c2]; split_ifs <;> norm_num
    · right; rw [ite_eq_left c1]; split_ifs <;> norm_num
  · rw [ite_eq_right a1, ite_eq_right a1, sub_self, abs_zero]
    split_ifs <;> norm_num

/-- The mean number of infections is governed by the number of susceptible–infectious edges. -/
private lemma sum_rate_susTotal (p : Matching d) (β γ : ℝ) (x : Fin N → Fin 3) :
    ∑ y, sirRateMatrix (mult p) β γ x y * susTotal y = -β * pairCount p x 1 := by
  have h2 := sum_susceptible_infNbr p x
  rw [sum_rate_mul, pairCount, ← h2, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h0 : x i = 0
  · simp [h0, susTotal_update h0]
  · by_cases h1 : x i = 1
    · have h3 : susTotal (Function.update x i 2) = susTotal x := sum_update_recover h1 fun _ => 1
      simp [h1, h3]
    · simp [h0, h1]

end Truncation

/-! ### Probabilities of events of the epidemic -/

section Law

open Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {d : Fin N → ℕ} {G : Ω → Matching d} {X : ℝ → Ω → Fin N → Fin 3} {β γ s₀ : ℝ}

/-- The probability of an event determined by a random variable with finitely many values. -/
private lemma real_finite_range {α : Type*} [Fintype α] {f : Ω → α}
    (hf : ∀ a, MeasurableSet {ω | f ω = a}) (Q : α → Prop) [DecidablePred Q] :
    P.real {ω | Q (f ω)} = ∑ a, if Q a then P.real {ω | f ω = a} else 0 := by
  classical
  have h1 : {ω | Q (f ω)} = ⋃ a ∈ univ.filter Q, {ω | f ω = a} := by
    ext ω; simp
  rw [h1, measureReal_biUnion_finset (fun a _ b _ hab => ?_) (fun a _ => hf a), sum_filter]
  exact Set.disjoint_left.2 fun ω (h1 : f ω = a) (h2 : f ω = b) => hab (h1.symm.trans h2)

private lemma nonempty_matching (_ : ConfigurationSIR Ω P N d G X β γ s₀) :
    Nonempty (Matching d) := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
  exact ⟨G ω⟩

private lemma law_pair (h : ConfigurationSIR Ω P N d G X β γ s₀) {t : ℝ} (ht : 0 ≤ t)
    (p : Matching d) (x : Fin N → Fin 3) :
    P.real {ω | G ω = p ∧ X t ω = x} = epiLaw d β γ s₀ t p x := by
  classical
  obtain ⟨-, hG, hX, hinit, htr⟩ := h
  have hY : ∀ a : Matching d × (Fin N → Fin 3) × (Fin N → Fin 3),
      MeasurableSet {ω | (G ω, X 0 ω, X t ω) = a} := fun a => by
    have : {ω | (G ω, X 0 ω, X t ω) = a} =
        {ω | G ω = a.1} ∩ ({ω | X 0 ω = a.2.1} ∩ {ω | X t ω = a.2.2}) := by
      ext ω; simp [Prod.ext_iff]
    rw [this]
    exact (hG _).inter ((hX 0 le_rfl _).inter (hX t ht _))
  have h1 := real_finite_range (P := P) hY fun a => a.1 = p ∧ a.2.2 = x
  rw [show {ω | G ω = p ∧ X t ω = x} = {ω | (G ω, X 0 ω, X t ω).1 = p ∧
    (G ω, X 0 ω, X t ω).2.2 = x} from rfl, h1, Fintype.sum_prod_type, Fintype.sum_eq_single p
    (fun q hq => sum_eq_zero fun a _ => ite_eq_right fun h => hq h.1), Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single x (fun q hq => ite_eq_right fun h => hq h.2), ite_eq_left ⟨rfl, rfl⟩]
  have h2 := htr 0 (fun j => j.elim0) (fun j => j.elim0) 0 t p z x le_rfl ht fun j => j.elim0
  have h3 : P.real {ω | (G ω, X 0 ω, X t ω) = (p, z, x)} =
      P.real {ω | G ω = p ∧ X 0 ω = z ∧ (∀ j : Fin 0, X (j.elim0) ω = j.elim0) ∧
        X (0 + t) ω = x} := by
    congr 1
    ext ω
    simp [zero_add, Prod.ext_iff]
  have h4 : P.real {ω | G ω = p ∧ X 0 ω = z ∧ ∀ j : Fin 0, X (j.elim0) ω = j.elim0} =
      initLaw d s₀ p z := by
    rw [initLaw]
    simp only [initWeight]
    rw [← hinit p z]
    congr 1
    ext ω
    simp
  rw [h3, h2, h4]
  rfl

private lemma law_triple (h : ConfigurationSIR Ω P N d G X β γ s₀) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (p : Matching d) (x y : Fin N → Fin 3) :
    P.real {ω | G ω = p ∧ X s ω = x ∧ X (s + t) ω = y} =
      epiLaw d β γ s₀ s p x * ctmcTransition (sirRateMatrix (mult p) β γ) t x y := by
  have h1 := h.2.2.2.2 0 (fun j => j.elim0) (fun j => j.elim0) s t p x y hs ht fun j => j.elim0
  rw [← law_pair h hs p x]
  have h2 : {ω | G ω = p ∧ X s ω = x ∧ X (s + t) ω = y} =
      {ω | G ω = p ∧ X s ω = x ∧ (∀ j : Fin 0, X (j.elim0) ω = j.elim0) ∧ X (s + t) ω = y} := by
    ext ω; simp
  have h3 : {ω | G ω = p ∧ X s ω = x} =
      {ω | G ω = p ∧ X s ω = x ∧ ∀ j : Fin 0, X (j.elim0) ω = j.elim0} := by
    ext ω; simp
  rw [h2, h3]
  exact h1

private lemma prob_state (h : ConfigurationSIR Ω P N d G X β γ s₀) {t : ℝ} (ht : 0 ≤ t)
    (Q : Matching d → (Fin N → Fin 3) → Prop) [∀ p x, Decidable (Q p x)] :
    P.real {ω | Q (G ω) (X t ω)} = ∑ x, ∑ p, if Q p x then epiLaw d β γ s₀ t p x else 0 := by
  have hY : ∀ a : Matching d × (Fin N → Fin 3), MeasurableSet {ω | (G ω, X t ω) = a} := fun a => by
    have : {ω | (G ω, X t ω) = a} = {ω | G ω = a.1} ∩ {ω | X t ω = a.2} := by
      ext ω; simp [Prod.ext_iff]
    rw [this]
    exact (h.2.1 _).inter (h.2.2.1 t ht _)
  have h1 := real_finite_range (P := P) hY fun a => Q a.1 a.2
  rw [show {ω | Q (G ω) (X t ω)} = {ω | Q (G ω, X t ω).1 (G ω, X t ω).2} from rfl, h1,
    Fintype.sum_prod_type_right]
  refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => ?_
  rw [← law_pair h ht p x]
  simp only [Prod.mk.injEq]

private lemma prob_two (h : ConfigurationSIR Ω P N d G X β γ s₀) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (Q : Matching d → (Fin N → Fin 3) → (Fin N → Fin 3) → Prop)
    [∀ p x y, Decidable (Q p x y)] :
    P.real {ω | Q (G ω) (X s ω) (X (s + t) ω)} = ∑ p, ∑ x, ∑ y, if Q p x y then
      epiLaw d β γ s₀ s p x * ctmcTransition (sirRateMatrix (mult p) β γ) t x y else 0 := by
  have hY : ∀ a : Matching d × (Fin N → Fin 3) × (Fin N → Fin 3),
      MeasurableSet {ω | (G ω, X s ω, X (s + t) ω) = a} := fun a => by
    have : {ω | (G ω, X s ω, X (s + t) ω) = a} =
        {ω | G ω = a.1} ∩ ({ω | X s ω = a.2.1} ∩ {ω | X (s + t) ω = a.2.2}) := by
      ext ω; simp [Prod.ext_iff]
    rw [this]
    exact (h.2.1 _).inter ((h.2.2.1 s hs _).inter (h.2.2.1 _ (add_nonneg hs ht) _))
  have h1 := real_finite_range (P := P) hY fun a => Q a.1 a.2.1 a.2.2
  rw [show {ω | Q (G ω) (X s ω) (X (s + t) ω)} = {ω | Q (G ω, X s ω, X (s + t) ω).1
    (G ω, X s ω, X (s + t) ω).2.1 (G ω, X s ω, X (s + t) ω).2.2} from rfl, h1,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← law_triple h hs ht p x y]
  simp only [Prod.mk.injEq]

/-- Markov's inequality for a function of the pairing and the state. -/
private lemma prob_state_le (h : ConfigurationSIR Ω P N d G X β γ s₀) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs₀ : 0 < s₀ ∧ s₀ < 1) {t : ℝ} (ht : 0 ≤ t) {f : Matching d → (Fin N → Fin 3) → ℝ}
    (hf : ∀ p x, 0 ≤ f p x) {B c : ℝ} (hc : 0 < c)
    (hB : ∑ x, ∑ p, epiLaw d β γ s₀ t p x * f p x ≤ B) :
    P.real {ω | c ≤ f (G ω) (X t ω)} ≤ B / c := by
  classical
  rw [prob_state h ht fun p x => c ≤ f p x, le_div_iff₀ hc]
  refine le_trans ?_ hB
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  have h1 := epiLaw_nonneg (d := d) hβ hγ hs₀ ht p x
  split_ifs with h2
  · exact mul_le_mul_of_nonneg_left h2 h1
  · rw [zero_mul]; exact mul_nonneg h1 (hf p x)

omit [MeasurableSpace Ω] in
private lemma transition_rank_tail (p : Matching d) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin N → Fin 3)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∑ y, (if rank x + n ≤ rank y then ctmcTransition (sirRateMatrix (mult p) β γ) t x y else 0) ≤
      Real.exp ((β * ∑ v, (d v : ℝ) + γ * N) * t) / 2 ^ n := by
  have e1 := transition_two_pow_rank p hβ hγ x ht
  generalize Real.exp ((β * ∑ v, (d v : ℝ) + γ * N) * t) = R at e1 ⊢
  have e2 : (0 : ℝ) < 2 ^ rank x := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right (le_trans ?_ e1) e2
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun y _ => ?_
  have e4 := (isRateMatrix_sir p hβ hγ).ctmcTransition_nonneg ht x y
  split_ifs with h2
  · rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) e4
  · rw [zero_mul, zero_mul]; positivity

/-- Many transitions in a short time are exponentially unlikely. -/
private lemma prob_rank_le (h : ConfigurationSIR Ω P N d G X β γ s₀) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs₀ : 0 < s₀ ∧ s₀ < 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    P.real {ω | rank (X s ω) + n ≤ rank (X (s + t) ω)} ≤
      Real.exp ((β * ∑ v, (d v : ℝ) + γ * N) * t) / 2 ^ n := by
  classical
  have := nonempty_matching h
  have h0 (p : Matching d) (x : Fin N → Fin 3) := transition_rank_tail p hβ hγ x ht n
  generalize Real.exp ((β * ∑ v, (d v : ℝ) + γ * N) * t) / 2 ^ n = R at h0 ⊢
  rw [prob_two h hs ht fun _ x y => rank x + n ≤ rank y]
  have h1 (p : Matching d) (x : Fin N → Fin 3) : (∑ y, if rank x + n ≤ rank y then
      epiLaw d β γ s₀ s p x * ctmcTransition (sirRateMatrix (mult p) β γ) t x y else 0) ≤
      epiLaw d β γ s₀ s p x * R := by
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (h0 p x) (epiLaw_nonneg (d := d) hβ hγ hs₀ hs p x))
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp
  refine (sum_le_sum fun p _ => sum_le_sum fun x _ => h1 p x).trans (le_of_eq ?_)
  simp only [← sum_mul]
  rw [sum_comm, sum_epiLaw hβ hγ, one_mul]

/-- Almost surely no vertex ever moves back. -/
private lemma measure_not_mono (h : ConfigurationSIR Ω P N d G X β γ s₀) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) : P {ω | ∃ s t, 0 ≤ s ∧ s ≤ t ∧ ¬ X s ω ≤ X t ω} = 0 := by
  classical
  have h1 (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : P {ω | ¬ X s ω ≤ X (s + t) ω} = 0 := by
    have h2 := prob_two h hs ht fun _ x y => ¬ x ≤ y
    rw [sum_eq_zero fun p _ => sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_] at h2
    · exact (measureReal_eq_zero_iff).1 h2
    · split_ifs with h3
      · rfl
      · rw [transition_eq_zero p hβ hγ h3 ht, mul_zero]
  have h3 : {ω | ∃ s t, 0 ≤ s ∧ s ≤ t ∧ ¬ X s ω ≤ X t ω} ⊆
      ⋃ q : {q : ℚ × ℚ // 0 ≤ (q.1 : ℝ) ∧ 0 ≤ (q.2 : ℝ)},
        {ω | ¬ X (q.1.1 : ℝ) ω ≤ X ((q.1.1 : ℝ) + (q.1.2 : ℝ)) ω} := by
    rintro ω ⟨s, t, hs, hst, hne⟩
    have hlt : s < t := lt_of_le_of_ne hst fun h => hne (by rw [h])
    obtain ⟨δ₁, hδ₁, h4⟩ := h.1.1 ω s hs
    obtain ⟨δ₂, hδ₂, h5⟩ := h.1.1 ω t (hs.trans hst)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (lt_add_of_pos_right s hδ₁))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ₂)
    have hqt := hq2.trans_le (min_le_left _ _)
    have hqs := hq2.trans_le (min_le_right _ _)
    refine Set.mem_iUnion.2 ⟨⟨(q, r - q), hs.trans hq1.le, ?_⟩, ?_⟩
    · push_cast; linarith
    · simp only [Set.mem_ofPred_eq]
      push_cast
      rw [add_sub_cancel, h4 q ⟨hq1.le, hqs⟩, h5 r ⟨hr1.le, hr2⟩]
      exact hne
  exact measure_mono_null h3 (measure_iUnion_null fun q => h1 _ _ q.2.1 q.2.2)

end Law

/-! ### Limits of vertex averages -/

section Limits

open Finset Filter

variable {ν : Measure ℕ} {size : ℕ → ℕ}
  {d : (j : ℕ) → Fin (size j) → ℕ}

private lemma sum_split_degree {N : ℕ} (d : Fin N → ℕ) (K : ℕ) (f : Fin N → ℝ) :
    ∑ v, f v = (∑ k ∈ range K, ∑ v, if d v = k then f v else 0) +
      ∑ v, if K ≤ d v then f v else 0 := by
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  by_cases h : K ≤ d v
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

private lemma tendsto_degCount (hdeg : DegreeApproximation ν size d) {l : Filter ℕ} {J : ℕ → ℕ}
    (hJ : Tendsto J l atTop) (k : ℕ) :
    Tendsto (fun n => degCount (d (J n)) k / size (J n)) l (𝓝 (ν.real {k})) :=
  (hdeg.2.2.1 k).comp hJ

private lemma size_pos (hdeg : DegreeApproximation ν size d) (j : ℕ) : (0 : ℝ) < size j :=
  Nat.cast_pos.2 (hdeg.1 j).1

/-- Averages over the vertices converge when the averages over each degree class do and the summands
are dominated by the squared degrees. -/
private lemma tendsto_vertex_mean (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hdeg : DegreeApproximation ν size d) {l : Filter ℕ} [l.NeBot] {J : ℕ → ℕ}
    (hJ : Tendsto J l atTop) {f : (n : ℕ) → Fin (size (J n)) → ℝ} {C : ℝ}
    (hf : ∀ n v, 0 < d (J n) v → |f n v| ≤ C * (d (J n) v : ℝ) ^ 2) {φ : ℕ → ℝ}
    (hφ : ∀ k, Tendsto (fun n => (∑ v, if d (J n) v = k then f n v else 0) / size (J n)) l
      (𝓝 (φ k))) :
    Tendsto (fun n => (∑ v, f n v) / size (J n)) l (𝓝 (∑' k, φ k)) := by
  have hsq := hasSum_integral_nat h
  have hdom (k : ℕ) (hk : 0 < k) : |φ k| ≤ C * (ν.real {k} * (k : ℝ) ^ 2) := by
    have h1 := ((tendsto_degCount hdeg hJ k).mul_const ((k : ℝ) ^ 2)).const_mul C
    refine le_of_tendsto_of_tendsto (hφ k).abs h1 (Eventually.of_forall fun n => ?_)
    have hN := size_pos hdeg (J n)
    simp only [abs_div, abs_of_pos hN]
    rw [div_mul_eq_mul_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hN.le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [degCount, sum_mul, mul_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h2
    · rw [one_mul]
      have := hf n v (by omega)
      rwa [h2] at this
    · simp
  have hsum : Summable φ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded (((summable_nat_add_iff 1).2 hsq.summable).mul_left C)
      fun k => ?_
    rw [Real.norm_eq_abs]
    exact hdom (k + 1) k.succ_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  set I : ℝ := ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν with hI
  have t1 : Tendsto (fun K => ∑ k ∈ range K, φ k) atTop (𝓝 (∑' k, φ k)) :=
    hsum.hasSum.tendsto_sum_nat
  have t2 : Tendsto (fun K => C * (I - ∑ k ∈ range K, ν.real {k} * (k : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa using (hsq.tendsto_sum_nat.const_sub I).const_mul C
  obtain ⟨K, hK1, hK2, hK3⟩ := ((Metric.tendsto_nhds.1 t1 (ε / 3) (by positivity)).and
    ((t2.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)).and
      (eventually_ge_atTop 1))).exists
  have t3 : Tendsto (fun n => ∑ k ∈ range K,
      (∑ v, if d (J n) v = k then f n v else 0) / size (J n)) l (𝓝 (∑ k ∈ range K, φ k)) :=
    tendsto_finsetSum _ fun k _ => hφ k
  have t4 : Tendsto (fun n => C * ((∑ v, (d (J n) v : ℝ) ^ 2) / size (J n) -
      ∑ k ∈ range K, degCount (d (J n)) k / size (J n) * (k : ℝ) ^ 2)) l
      (𝓝 (C * (I - ∑ k ∈ range K, ν.real {k} * (k : ℝ) ^ 2))) :=
    (((hdeg.2.2.2.comp hJ).sub (tendsto_finsetSum _ fun k _ =>
      (tendsto_degCount hdeg hJ k).mul_const _))).const_mul C
  filter_upwards [Metric.tendsto_nhds.1 t3 (ε / 3) (by positivity), t4.eventually_lt_const hK2]
    with n h3 h4
  have hN := size_pos hdeg (J n)
  have e1 := sum_split_degree (d (J n)) K (f n)
  have e2 := sum_split_degree (d (J n)) K fun v => (d (J n) v : ℝ) ^ 2
  have e3 (k : ℕ) : (∑ v, if d (J n) v = k then (d (J n) v : ℝ) ^ 2 else 0) =
      degCount (d (J n)) k * (k : ℝ) ^ 2 := by
    rw [degCount, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h2
    · rw [h2, one_mul]
    · simp
  have e4 : |∑ v, if K ≤ d (J n) v then f n v else 0| ≤
      C * ∑ v, if K ≤ d (J n) v then (d (J n) v : ℝ) ^ 2 else 0 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h2
    · exact hf n v (by omega)
    · simp
  have e5 : (∑ v, if K ≤ d (J n) v then (d (J n) v : ℝ) ^ 2 else 0) / size (J n) =
      (∑ v, (d (J n) v : ℝ) ^ 2) / size (J n) -
        ∑ k ∈ range K, degCount (d (J n)) k / size (J n) * (k : ℝ) ^ 2 := by
    rw [e2]
    simp only [e3]
    have e8 : (∑ k ∈ range K, degCount (d (J n)) k * (k : ℝ) ^ 2) / size (J n) =
        ∑ k ∈ range K, degCount (d (J n)) k / size (J n) * (k : ℝ) ^ 2 := by
      rw [sum_div]
      exact sum_congr rfl fun k _ => mul_div_right_comm _ _ _
    rw [add_div, e8]
    ring
  rw [← e5] at h4
  have e6 : |(∑ v, if K ≤ d (J n) v then f n v else 0) / size (J n)| < ε / 3 := by
    rw [abs_div, abs_of_pos hN]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right e4 hN.le) ?_
    rwa [mul_div_assoc]
  rw [Real.dist_eq] at h3 hK1 ⊢
  have e7 : (∑ v, f n v) / size (J n) - ∑' k, φ k =
      (∑ k ∈ range K, (∑ v, if d (J n) v = k then f n v else 0) / size (J n) -
        ∑ k ∈ range K, φ k) + (∑ k ∈ range K, φ k - ∑' k, φ k) +
      (∑ v, if K ≤ d (J n) v then f n v else 0) / size (J n) := by
    rw [e1, add_div, sum_div]
    ring
  rw [e7]
  exact (abs_add_three _ _ _).trans_lt (by linarith)

private lemma tendsto_vertex_mean_zero (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hdeg : DegreeApproximation ν size d) {l : Filter ℕ} [l.NeBot] {J : ℕ → ℕ}
    (hJ : Tendsto J l atTop) {f : (n : ℕ) → Fin (size (J n)) → ℝ} {C : ℝ}
    (hf : ∀ n v, 0 < d (J n) v → |f n v| ≤ C * (d (J n) v : ℝ) ^ 2)
    (hφ : ∀ k, Tendsto (fun n => (∑ v, if d (J n) v = k then f n v else 0) / size (J n)) l
      (𝓝 0)) :
    Tendsto (fun n => (∑ v, f n v) / size (J n)) l (𝓝 0) := by
  simpa using tendsto_vertex_mean h hdeg hJ hf hφ

private lemma tendsto_degreeTail (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hdeg : DegreeApproximation ν size d) {l : Filter ℕ} [l.NeBot] {J K : ℕ → ℕ}
    (hJ : Tendsto J l atTop) (hK : Tendsto K l atTop) :
    Tendsto (fun n => degreeTail (d (J n)) (K n) / size (J n)) l (𝓝 0) := by
  refine tendsto_vertex_mean_zero h hdeg hJ (f := fun n v =>
    if K n < d (J n) v then (d (J n) v : ℝ) ^ 2 else 0) (C := 1) (fun n v _ => ?_) fun k => ?_
  · split_ifs
    · rw [abs_of_nonneg (sq_nonneg _), one_mul]
    · rw [abs_zero]; positivity
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hK.eventually_ge_atTop k] with n hn
    rw [sum_eq_zero fun v _ => ?_, zero_div]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

/-- The number of vertices at which two states differ. -/
private def changeCount {N : ℕ} (x y : Fin N → Fin 3) : ℝ := ∑ v, if x v ≠ y v then 1 else 0

private lemma changeCount_nonneg {N : ℕ} (x y : Fin N → Fin 3) : 0 ≤ changeCount x y :=
  sum_nonneg fun v _ => by split <;> norm_num

private lemma changeCount_le_rank {N : ℕ} {x y : Fin N → Fin 3} (h : y ≤ x) :
    changeCount x y ≤ rank x - rank y := by
  rw [changeCount, rank, rank]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  have h1 := h v
  split_ifs with h2
  · have h3 : (y v : ℕ) + 1 ≤ (x v : ℕ) := Fin.lt_def.1 (lt_of_le_of_ne h1 (Ne.symm h2))
    have h4 : ((y v : ℕ) : ℝ) + 1 ≤ ((x v : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  · have h3 : (y v : ℕ) ≤ (x v : ℕ) := h1
    have h4 : ((y v : ℕ) : ℝ) ≤ ((x v : ℕ) : ℝ) := by exact_mod_cast h3
    linarith

private lemma tendsto_changed (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hdeg : DegreeApproximation ν size d) {l : Filter ℕ} [l.NeBot] {J : ℕ → ℕ}
    (hJ : Tendsto J l atTop) {x y : (n : ℕ) → Fin (size (J n)) → Fin 3}
    (hxy : Tendsto (fun n => changeCount (x n) (y n) / size (J n)) l (𝓝 0)) (w : ℕ → ℝ)
    (hw : ∀ k, 0 < k → |w k| ≤ (k : ℝ) ^ 2) :
    Tendsto (fun n => (∑ v, if x n v ≠ y n v then w (d (J n) v) else 0) / size (J n)) l (𝓝 0) := by
  refine tendsto_vertex_mean_zero h hdeg hJ (C := 1) (fun n v hv => ?_) fun k => ?_
  · split_ifs
    · rw [one_mul]; exact hw _ hv
    · rw [abs_zero]; positivity
  · refine squeeze_zero_norm (a := fun n => |w k| * (changeCount (x n) (y n) / size (J n)))
      (fun n => ?_) (by simpa using hxy.const_mul |w k|)
    have hN := size_pos hdeg (J n)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hN.le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [changeCount, mul_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h1 h2 h2
    · rw [h1, mul_one]
    · simp
    · simp
    · simp

private lemma tendsto_changedNbr (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hdeg : DegreeApproximation ν size d) {l : Filter ℕ} [l.NeBot] {J : ℕ → ℕ}
    (hJ : Tendsto J l atTop) {x y : (n : ℕ) → Fin (size (J n)) → Fin 3}
    (p : (n : ℕ) → Matching (d (J n)))
    (hxy : Tendsto (fun n => changeCount (x n) (y n) / size (J n)) l (𝓝 0)) :
    Tendsto (fun n => (∑ v, (d (J n) v : ℝ) * changedNbr (p n) (x n) (y n) v) / size (J n)) l
      (𝓝 0) := by
  have h1 : Tendsto (fun n => changeDegree (d (J n)) (x n) (y n) / size (J n)) l (𝓝 0) :=
    tendsto_changed h hdeg hJ hxy (fun k => (k : ℝ)) fun k _ => by
      rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact nat_le_sq k
  refine tendsto_vertex_mean_zero h hdeg hJ (C := 1) (fun n v hv => ?_) fun k => ?_
  · obtain ⟨a1, a2⟩ := changedNbr_le (p n) (x n) (y n) v
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) a1), one_mul, sq]
    exact mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)
  · refine squeeze_zero (fun n => ?_) (g := fun n =>
      (k : ℝ) * (changeDegree (d (J n)) (x n) (y n) / size (J n))) (fun n => ?_)
      (by simpa using h1.const_mul (k : ℝ))
    · refine div_nonneg (sum_nonneg fun v _ => ?_) (Nat.cast_nonneg _)
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (changedNbr_le (p n) (x n) (y n) v).1
      · exact le_rfl
    · rw [mul_div_assoc', ← sum_changedNbr (p n), mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
      have := (changedNbr_le (p n) (x n) (y n) v).1
      split_ifs with h2
      · rw [h2]
      · positivity

/-- A bounded sequence converges along an ultrafilter. -/
private lemma exists_ultra_limit (U : Ultrafilter ℕ) {f : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ n in U, f n ∈ Set.Icc a b) : ∃ c ∈ Set.Icc a b, Tendsto f U (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map f) (le_principal_iff.2 hf)
  exact ⟨c, hc, h⟩

private lemma abs_susCount_sub_le {N : ℕ} (d : Fin N → ℕ) (x y : Fin N → Fin 3) (k : ℕ) :
    |susCount d x k - susCount d y k| ≤ changeCount x y := by
  rw [susCount, susCount, changeCount, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ =>
    abs_ind_sub_le (by split_ifs <;> norm_num) ?_)
  by_cases h1 : x v = y v
  · left; rw [h1]
  · right; rw [ite_eq_left h1]

end Limits

/-! ### The limiting state of the epidemic -/

section Structure

open Finset Filter

/-- A pairing with `defect p ≤ δ * N`, and a state where either `susDegree d y < δ * N`, or the
susceptible degree counts for `k < K` stay within `δ * N` of `s₀ n_k θ ^ k` and the truncated
triple counts `tripleTrunc K` satisfy the concentration estimate within `δ * N ^ 3`. -/
private def Typical {N : ℕ} (d : Fin N → ℕ) (s₀ : ℝ) (K : ℕ) (δ : ℝ) (p : Matching d)
    (y : Fin N → Fin 3) : Prop :=
  defect p ≤ δ * N ∧ (susDegree d y < δ * N ∨
    ((∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ k < K, |susCount d y k - s₀ * degCount d k * θ ^ k| ≤ δ * N) ∧
      ∀ A : Fin 3, |susDegree d y ^ 2 * tripleTrunc K p y A -
        #(pairSet d K y) * (pairCount p y A * pairCount p y 1)| ≤ δ * (N : ℝ) ^ 3))

/-- A state `x` with a typical state `y ≤ x` whose rank gap satisfies `rank x ≤ rank y + δ * N`. -/
private def NearTypical {N : ℕ} (d : Fin N → ℕ) (s₀ : ℝ) (K : ℕ) (δ : ℝ) (p : Matching d)
    (x : Fin N → Fin 3) : Prop :=
  ∃ y, Typical d s₀ K δ p y ∧ y ≤ x ∧ (rank x : ℝ) ≤ rank y + δ * N

/-- The closure residual per vertex. -/
private noncomputable def residual {N : ℕ} (d : Fin N → ℕ) (κ : ℝ) (p : Matching d)
    (x : Fin N → Fin 3) (A : Fin 3) : ℝ :=
  ((triples N d p x A 0 1 : ℝ) -
    closureTerm κ (count 0 x) (pairs N d p x A 0) (pairs N d p x 0 1)) / N

private lemma count_cast {N : ℕ} (x : Fin N → Fin 3) : ((count 0 x : ℕ) : ℝ) = susTotal x := by
  rw [count, card_filter, susTotal]
  push_cast
  rfl

private lemma closureTerm_eq (κ S a b : ℝ) : closureTerm κ S a b = κ * a * b / S := by
  unfold closureTerm
  split_ifs with h
  · rw [h, div_zero]
  · rfl

/-- The sum of the squared degrees of the susceptible vertices. -/
private def susSq {N : ℕ} (d : Fin N → ℕ) (x : Fin N → Fin 3) : ℝ :=
  ∑ v, if x v = 0 then (d v : ℝ) ^ 2 else 0

private lemma susDegree_sq_le {N : ℕ} (d : Fin N → ℕ) (x : Fin N → Fin 3) :
    susDegree d x ^ 2 ≤ susTotal x * susSq d x := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun v => if x v = 0 then (1 : ℝ) else 0)
    fun v => if x v = 0 then (d v : ℝ) else 0
  have e1 (v : Fin N) : (if x v = 0 then (1 : ℝ) else 0) * (if x v = 0 then (d v : ℝ) else 0) =
      if x v = 0 then (d v : ℝ) else 0 := by split_ifs <;> simp
  have e2 (v : Fin N) : (if x v = 0 then (1 : ℝ) else 0) ^ 2 = if x v = 0 then 1 else 0 := by
    split_ifs <;> simp
  have e3 (v : Fin N) : (if x v = 0 then (d v : ℝ) else 0) ^ 2 =
      if x v = 0 then (d v : ℝ) ^ 2 else 0 := by
    split_ifs <;> simp
  simp only [e1, e2, e3] at h1
  exact h1

private lemma susSq_nonneg {N : ℕ} (d : Fin N → ℕ) (x : Fin N → Fin 3) : 0 ≤ susSq d x :=
  sum_nonneg fun v _ => by split <;> positivity

private lemma susDegree_nonneg {N : ℕ} (d : Fin N → ℕ) (x : Fin N → Fin 3) : 0 ≤ susDegree d x :=
  sum_nonneg fun v _ => by split <;> positivity

private lemma tripleCount_nonneg {N : ℕ} {d : Fin N → ℕ} (p : Matching d) (x : Fin N → Fin 3)
    (A : Fin 3) : 0 ≤ tripleCount p x A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma tripleCount_le {N : ℕ} {d : Fin N → ℕ} (p : Matching d) (x : Fin N → Fin 3)
    (A : Fin 3) : tripleCount p x A ≤ susSq d x := by
  have h1 := sum_same_vertex (d := d) fun v => if x v = 0 then 1 else 0
  have h2 : susSq d x = ∑ v, (d v : ℝ) ^ 2 * if x v = 0 then 1 else 0 :=
    sum_congr rfl fun v _ => by split_ifs <;> simp
  rw [h2, ← h1, tripleCount]
  refine sum_le_sum fun h₁ _ => sum_le_sum fun h₂ _ => ?_
  by_cases a1 : h₁ ≠ h₂ ∧ h₁.1 = h₂.1
  · rw [ite_eq_left a1, ite_eq_left a1.2]
    by_cases a2 : x h₁.1 = 0
    · rw [ite_eq_left a2]; split_ifs <;> norm_num
    · simp [a2]
  · rw [ite_eq_right a1]
    split_ifs <;> norm_num

private lemma abs_residual_le {N : ℕ} {d : Fin N → ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (p : Matching d)
    (x : Fin N → Fin 3) (A : Fin 3) : |residual d κ p x A| ≤ (1 + κ) * (susSq d x / N) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [residual, closureTerm_eq, count_cast, pairs_left_cast, abs_div, abs_of_nonneg hN,
    mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hN
  have a1 := triples_le_tripleCount p x A
  have a2 := tripleCount_le p x A
  have a3 := pairs_le_pairCount p x A
  have a4 := pairCount_le p x A
  have a5 := pairCount_le p x 1
  have a6 := pairCount_nonneg p x 1
  have a7 : (0 : ℝ) ≤ pairs N d p x A 0 := Nat.cast_nonneg _
  have a8 : (0 : ℝ) ≤ triples N d p x A 0 1 := Nat.cast_nonneg _
  have a9 := susTotal_nonneg x
  have a10 := susSq_nonneg d x
  have a11 := susDegree_nonneg d x
  have b1 : 0 ≤ κ * pairs N d p x A 0 * pairCount p x 1 / susTotal x := by positivity
  have b2 : κ * pairs N d p x A 0 * pairCount p x 1 / susTotal x ≤ κ * susSq d x := by
    refine div_le_of_le_mul₀ a9 (by positivity) ?_
    calc κ * pairs N d p x A 0 * pairCount p x 1 =
          κ * (pairs N d p x A 0 * pairCount p x 1) := by ring
      _ ≤ κ * (susDegree d x * susDegree d x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) a5 a6 a11) hκ
      _ ≤ κ * (susTotal x * susSq d x) := by
        rw [← sq]; exact mul_le_mul_of_nonneg_left (susDegree_sq_le d x) hκ
      _ = κ * susSq d x * susTotal x := by ring
  rw [abs_le]
  constructor <;> nlinarith

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {size : ℕ → ℕ}
  {d : (j : ℕ) → Fin (size j) → ℕ}

omit [IsProbabilityMeasure ν] in
private lemma tendsto_susSq_zero (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hdeg : DegreeApproximation ν size d) {l : Filter ℕ} [l.NeBot] {J : ℕ → ℕ}
    (hJ : Tendsto J l atTop) {x : (n : ℕ) → Fin (size (J n)) → Fin 3}
    (hx : Tendsto (fun n => susDegree (d (J n)) (x n) / size (J n)) l (𝓝 0)) :
    Tendsto (fun n => susSq (d (J n)) (x n) / size (J n)) l (𝓝 0) := by
  refine tendsto_vertex_mean_zero h hdeg hJ (C := 1) (fun n v hv => ?_) fun k => ?_
  · split_ifs
    · rw [abs_of_nonneg (sq_nonneg _), one_mul]
    · rw [abs_zero]; positivity
  · refine squeeze_zero (fun n => ?_) (g := fun n =>
      (k : ℝ) * (susDegree (d (J n)) (x n) / size (J n))) (fun n => ?_)
      (by simpa using hx.const_mul (k : ℝ))
    · exact div_nonneg (sum_nonneg fun v _ => by split_ifs <;> positivity) (Nat.cast_nonneg _)
    · rw [mul_div_assoc', susDegree, mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
      split_ifs with h1 h2 h2
      · rw [h1, sq]
      · simp
      · positivity
      · simp

/-- Along an ultrafilter of near-typical states, either `susDegree / N → 0`, or there exist
`θ ∈ (0, 1]` and `u : Fin 3 → ℝ` such that `susTotal / N → s₀ * ψ(θ)`, `pairCount 1 / N → u 1`,
and each residual `residual A` converges to the explicit expression in `θ` and `u`. -/
private lemma limit_structure (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hmean : 0 < ψ₁ ν 1) (hdeg : DegreeApproximation ν size d) {s₀ κ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1)
    (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    {p : (n : ℕ) → Matching (d (J n))} {x : (n : ℕ) → Fin (size (J n)) → Fin 3}
    (hx : ∀ n, NearTypical (d (J n)) s₀ n (1 / ((n : ℝ) + 1)) (p n) (x n)) :
    Tendsto (fun n => susDegree (d (J n)) (x n) / size (J n)) U (𝓝 0) ∨
      ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∃ u : Fin 3 → ℝ,
        Tendsto (fun n => susTotal (x n) / size (J n)) U (𝓝 (s₀ * pgf id ν θ)) ∧
        Tendsto (fun n => pairCount (p n) (x n) 1 / size (J n)) U (𝓝 (u 1)) ∧
        ∀ A, Tendsto (fun n => residual (d (J n)) κ (p n) (x n) A) U
          (𝓝 (u A * u 1 * (ψ₂ ν θ * pgf id ν θ - κ * ψ₁ ν θ ^ 2) /
            (s₀ * ψ₁ ν θ ^ 2 * pgf id ν θ))) := by
  have hJU : Tendsto J U atTop := hJ.mono_left hU
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hK : Tendsto (fun n : ℕ => n) U atTop := hU
  have hN (n : ℕ) : (0 : ℝ) < size (J n) := size_pos hdeg (J n)
  set I : ℝ := ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν with hI
  have hSq : Tendsto (fun n => (∑ v, (d (J n) v : ℝ) ^ 2) / size (J n)) U (𝓝 I) :=
    hdeg.2.2.2.comp hJU
  have hSqb : ∀ᶠ n in U, (∑ v, (d (J n) v : ℝ) ^ 2) / size (J n) ≤ I + 1 :=
    (hSq.eventually_lt_const (lt_add_one I)).mono fun n hn => hn.le
  have hsusSq (n : ℕ) (z : Fin (size (J n)) → Fin 3) :
      susSq (d (J n)) z ≤ ∑ v, (d (J n) v : ℝ) ^ 2 :=
    sum_le_sum fun v _ => by split_ifs <;> first | exact le_rfl | positivity
  have hsusD (n : ℕ) (z : Fin (size (J n)) → Fin 3) :
      susDegree (d (J n)) z ≤ ∑ v, (d (J n) v : ℝ) ^ 2 :=
    sum_le_sum fun v _ => by
      split_ifs
      · exact nat_le_sq _
      · positivity
  have hbdd {f : (n : ℕ) → ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ ∑ v, (d (J n) v : ℝ) ^ 2) :
      ∃ c ∈ Set.Icc 0 (I + 1), Tendsto (fun n => f n / size (J n)) U (𝓝 c) :=
    exists_ultra_limit U (hSqb.mono fun n hn => ⟨div_nonneg (hf n).1 (hN n).le,
      (div_le_div_of_nonneg_right (hf n).2 (hN n).le).trans hn⟩)
  obtain ⟨m, hm, hmlim⟩ := hbdd fun n => ⟨susDegree_nonneg (d (J n)) (x n), hsusD n (x n)⟩
  rcases hm.1.eq_or_lt with rfl | hm0
  · exact Or.inl hmlim
  right
  choose y hyT hyx hyr using hx
  -- the changes between `x` and `y`
  have hchg : Tendsto (fun n => changeCount (x n) (y n) / size (J n)) U (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (changeCount_nonneg _ _) (hN n).le) (fun n => ?_) hδ
    rw [div_le_iff₀ (hN n)]
    linarith [changeCount_le_rank (hyx n), hyr n]
  have hchgD : Tendsto (fun n => changeDegree (d (J n)) (x n) (y n) / size (J n)) U (𝓝 0) :=
    tendsto_changed h hdeg hJU hchg (fun k => (k : ℝ)) fun k _ => by
      rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact nat_le_sq k
  have hchgSq : Tendsto (fun n => (∑ v, if x n v ≠ y n v then (d (J n) v : ℝ) ^ 2 else 0) /
      size (J n)) U (𝓝 0) :=
    tendsto_changed h hdeg hJU hchg (fun k => (k : ℝ) ^ 2) fun k _ => by
      rw [abs_of_nonneg (sq_nonneg _)]
  have hchgN := tendsto_changedNbr h hdeg hJU p hchg
  -- transfer of a limit between two sequences
  have htrans {f g e : ℕ → ℝ} {c : ℝ} (hf : Tendsto (fun n => f n / size (J n)) U (𝓝 c))
      (he : Tendsto (fun n => e n / size (J n)) U (𝓝 0)) (hfg : ∀ n, |f n - g n| ≤ e n) :
      Tendsto (fun n => g n / size (J n)) U (𝓝 c) := by
    have h1 : Tendsto (fun n => f n / size (J n) - g n / size (J n)) U (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) he
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (hN n)]
      exact div_le_div_of_nonneg_right (hfg n) (hN n).le
    simpa using hf.sub h1
  have hDy : Tendsto (fun n => susDegree (d (J n)) (y n) / size (J n)) U (𝓝 m) := by
    refine htrans hmlim hchgD fun n => ?_
    rw [susDegree, susDegree, changeDegree, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    by_cases h1 : x n v = y n v
    · simp [h1]
    · simp only [h1, ne_eq, not_false_eq_true, ite_true]
      have h2 : (0 : ℝ) ≤ d (J n) v := Nat.cast_nonneg _
      split_ifs <;> simp [abs_of_nonneg h2]
  have hlarge : ∀ᶠ n in U, ¬ susDegree (d (J n)) (y n) < 1 / ((n : ℝ) + 1) * size (J n) := by
    filter_upwards [hδ.eventually_lt hDy hm0] with n hn
    rw [lt_div_iff₀ (hN n)] at hn
    exact not_lt.2 hn.le
  -- the parameter
  have hθex (n : ℕ) : ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      ¬ susDegree (d (J n)) (y n) < 1 / ((n : ℝ) + 1) * size (J n) → ∀ k < n,
        |susCount (d (J n)) (y n) k - s₀ * degCount (d (J n)) k * θ ^ k| ≤
          1 / ((n : ℝ) + 1) * size (J n) := by
    rcases (hyT n).2 with h1 | ⟨⟨θ, hθ, h1⟩, -⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h2 => absurd h1 h2⟩
    · exact ⟨θ, hθ, fun _ => h1⟩
  choose τ hτ hτk using hθex
  obtain ⟨θ, hθ, hθlim⟩ := exists_ultra_limit U (f := τ) (Eventually.of_forall hτ)
  have hclassy (k : ℕ) : Tendsto (fun n => susCount (d (J n)) (y n) k / size (J n)) U
      (𝓝 (s₀ * ν.real {k} * θ ^ k)) := by
    have h1 : Tendsto (fun n => s₀ * (degCount (d (J n)) k / size (J n)) * τ n ^ k) U
        (𝓝 (s₀ * ν.real {k} * θ ^ k)) :=
      ((tendsto_degCount hdeg hJU k).const_mul s₀).mul (hθlim.pow k)
    have h2 : Tendsto (fun n => susCount (d (J n)) (y n) k / size (J n) -
        s₀ * (degCount (d (J n)) k / size (J n)) * τ n ^ k) U (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hδ
      filter_upwards [hlarge, hK.eventually_gt_atTop k] with n h3 h4
      have h5 := hτk n h3 k h4
      have h6 : susCount (d (J n)) (y n) k / size (J n) -
          s₀ * (degCount (d (J n)) k / size (J n)) * τ n ^ k =
          (susCount (d (J n)) (y n) k - s₀ * degCount (d (J n)) k * τ n ^ k) / size (J n) := by
        ring
      rw [h6, Real.norm_eq_abs, abs_div, abs_of_pos (hN n), div_le_iff₀ (hN n)]
      exact h5
    simpa using h2.add h1
  have hclassx (k : ℕ) : Tendsto (fun n => susCount (d (J n)) (x n) k / size (J n)) U
      (𝓝 (s₀ * ν.real {k} * θ ^ k)) :=
    htrans (hclassy k) hchg fun n => by
      rw [abs_sub_comm]; exact abs_susCount_sub_le (d (J n)) (x n) (y n) k
  -- averages over the susceptible vertices
  have havg {z : (n : ℕ) → Fin (size (J n)) → Fin 3} (hz : ∀ k,
      Tendsto (fun n => susCount (d (J n)) (z n) k / size (J n)) U (𝓝 (s₀ * ν.real {k} * θ ^ k)))
      (w : ℕ → ℝ) (hw : ∀ k, 0 < k → |w k| ≤ (k : ℝ) ^ 2) :
      Tendsto (fun n => (∑ v, if z n v = 0 then w (d (J n) v) else 0) / size (J n)) U
        (𝓝 (∑' k, w k * (s₀ * ν.real {k} * θ ^ k))) := by
    refine tendsto_vertex_mean h hdeg hJU (C := 1) (fun n v hv => ?_) fun k => ?_
    · split_ifs
      · rw [one_mul]; exact hw _ hv
      · rw [abs_zero]; positivity
    · refine ((hz k).const_mul (w k)).congr fun n => ?_
      rw [mul_div_assoc', susCount, mul_sum]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      by_cases h1 : d (J n) v = k <;> by_cases h2 : z n v = 0 <;> simp [h1, h2]
  have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := hθ
  have hσ : Tendsto (fun n => susTotal (x n) / size (J n)) U (𝓝 (s₀ * pgf id ν θ)) := by
    have h1 := havg hclassx (fun _ => 1) fun k hk => by
      rw [abs_one]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have h2 : ∑' k, (1 : ℝ) * (s₀ * ν.real {k} * θ ^ k) = s₀ * pgf id ν θ := by
      rw [pgf_eq ν hθ', ← tsum_mul_left]
      exact tsum_congr fun k => by ring
    rwa [h2] at h1
  have hmθ : m = s₀ * (θ * ψ₁ ν θ) := by
    refine tendsto_nhds_unique hmlim ?_
    have h1 := havg hclassx (fun k => (k : ℝ)) fun k _ => by
      rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact nat_le_sq k
    have h2 : ∑' k : ℕ, (k : ℝ) * (s₀ * ν.real {k} * θ ^ k) = s₀ * (θ * ψ₁ ν θ) := by
      rw [(hasDerivWithinAt_pgf h hθ').2, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    rwa [h2] at h1
  have hD2 : Tendsto (fun n => pairTotal (d (J n)) (y n) / size (J n)) U
      (𝓝 (s₀ * (θ ^ 2 * ψ₂ ν θ))) := by
    have h1 := havg hclassy (fun k => (k : ℝ) * ((k : ℝ) - 1)) fun k _ => by
      rw [abs_of_nonneg (mul_pred_nonneg k)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * (s₀ * ν.real {k} * θ ^ k) =
        s₀ * (θ ^ 2 * ψ₂ ν θ) := by
      rw [(hasDerivWithinAt_psi_one h hθ').2, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [show k + 1 + 1 - 2 = k by omega, pow_succ, pow_succ]; push_cast; ring
    rwa [h2] at h1
  have hθ0 : 0 < θ := by
    refine lt_of_le_of_ne hθ.1 fun h0 => ?_
    rw [← h0] at hmθ
    simp [hmθ] at hm0
  have hψ1 : 0 < ψ₁ ν θ := psi_one_pos h hmean hθ0 hθ.2
  have hψ0 : 0 < pgf id ν θ := pgf_pos h hmean hθ0 hθ.2
  have hdefect : Tendsto (fun n => defect (p n) / size (J n)) U (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (defect_nonneg _) (hN n).le) (fun n => ?_) hδ
    rw [div_le_iff₀ (hN n)]
    exact (hyT n).1
  -- contacts with vertices in state `A`
  have huex (A : Fin 3) := hbdd fun n => ⟨pairCount_nonneg (p n) (x n) A,
    (pairCount_le (p n) (x n) A).trans (hsusD n (x n))⟩
  choose u hu hulim using huex
  have huy (A : Fin 3) : Tendsto (fun n => pairCount (p n) (y n) A / size (J n)) U (𝓝 (u A)) :=
    htrans (e := fun n => 2 * changeDegree (d (J n)) (x n) (y n)) (hulim A)
      (by simpa [mul_div_assoc] using hchgD.const_mul 2) fun n =>
        abs_pairCount_sub_le (p n) (x n) (y n) A
  -- triples
  have htex (A : Fin 3) := hbdd fun n => ⟨tripleCount_nonneg (p n) (x n) A,
    (tripleCount_le (p n) (x n) A).trans (hsusSq n (x n))⟩
  choose t ht htlim using htex
  have hty (A : Fin 3) : Tendsto (fun n => tripleCount (p n) (y n) A / size (J n)) U (𝓝 (t A)) := by
    refine htrans (htlim A) ?_ fun n => abs_tripleCount_sub_le (p n) (x n) (y n) A
    have h1 := hchgSq.add (hchgN.const_mul 2)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr fun n => ?_
    rw [sum_add_distrib, add_div, ← mul_sum, mul_div_assoc]
  have htail := tendsto_degreeTail h hdeg hJU hK
  have htr (A : Fin 3) : Tendsto (fun n => tripleTrunc n (p n) (y n) A / size (J n)) U
      (𝓝 (t A)) :=
    htrans (hty A) htail fun n => by
      obtain ⟨h1, h2⟩ := tripleCount_sub_trunc n (p n) (y n) A
      rwa [abs_of_nonneg h1]
  have hP : Tendsto (fun n => (#(pairSet (d (J n)) n (y n)) : ℝ) / size (J n)) U
      (𝓝 (s₀ * (θ ^ 2 * ψ₂ ν θ))) :=
    htrans hD2 htail fun n => by
      obtain ⟨h1, h2⟩ := pairTotal_sub_card (d := d (J n)) n (y n)
      rwa [abs_of_nonneg h1]
  have hkey (A : Fin 3) : m ^ 2 * t A = s₀ * (θ ^ 2 * ψ₂ ν θ) * (u A * u 1) := by
    have h1 := ((hDy.pow 2).mul (htr A)).sub (hP.mul ((huy A).mul (huy 1)))
    refine sub_eq_zero.1 (tendsto_nhds_unique h1 (squeeze_zero_norm' ?_ hδ))
    filter_upwards [hlarge] with n hn
    rcases (hyT n).2 with h2 | ⟨-, h2⟩
    · exact absurd h2 hn
    · have h3 := h2 A
      have hNn := hN n
      have e1 : (susDegree (d (J n)) (y n) / size (J n)) ^ 2 *
          (tripleTrunc n (p n) (y n) A / size (J n)) -
          (#(pairSet (d (J n)) n (y n)) : ℝ) / size (J n) *
            (pairCount (p n) (y n) A / size (J n) * (pairCount (p n) (y n) 1 / size (J n))) =
          (susDegree (d (J n)) (y n) ^ 2 * tripleTrunc n (p n) (y n) A -
            #(pairSet (d (J n)) n (y n)) *
              (pairCount (p n) (y n) A * pairCount (p n) (y n) 1)) / (size (J n) : ℝ) ^ 3 := by
        field_simp
      rw [e1, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hNn 3),
        div_le_iff₀ (pow_pos hNn 3)]
      exact h3
  have htriples (A : Fin 3) : Tendsto (fun n =>
      (triples (size (J n)) (d (J n)) (p n) (x n) A 0 1 : ℝ) / size (J n)) U (𝓝 (t A)) :=
    htrans (htlim A) hdefect fun n => by
      obtain ⟨h1, h2⟩ := triples_le_tripleCount (p n) (x n) A
      rwa [abs_of_nonneg h1]
  have hpairs (A : Fin 3) : Tendsto (fun n =>
      (pairs (size (J n)) (d (J n)) (p n) (x n) A 0 : ℝ) / size (J n)) U (𝓝 (u A)) :=
    htrans (hulim A) hdefect fun n => by
      obtain ⟨h1, h2⟩ := pairs_le_pairCount (p n) (x n) A
      rwa [abs_of_nonneg h1]
  refine ⟨θ, ⟨hθ0, hθ.2⟩, u, hσ, hulim 1, fun A => ?_⟩
  have hs0 := hs.1
  have h1 := (htriples A).sub ((((hpairs A).const_mul κ).mul (hulim 1)).div hσ
    (mul_pos hs.1 hψ0).ne')
  have h2 : t A - κ * u A * u 1 / (s₀ * pgf id ν θ) =
      u A * u 1 * (ψ₂ ν θ * pgf id ν θ - κ * ψ₁ ν θ ^ 2) / (s₀ * ψ₁ ν θ ^ 2 * pgf id ν θ) := by
    have h3 : t A = s₀ * (θ ^ 2 * ψ₂ ν θ) * (u A * u 1) / m ^ 2 := by
      rw [← hkey A]
      field_simp
    rw [h3, hmθ]
    field_simp
  rw [h2] at h1
  refine h1.congr fun n => ?_
  have hNn := hN n
  rw [residual, closureTerm_eq, count_cast, pairs_left_cast, sub_div]
  congr 1
  rcases eq_or_ne (susTotal (x n)) 0 with h4 | h4
  · simp [h4]
  · simp only [Pi.div_apply]
    field_simp

end Structure

/-! ### Typical states, uniformly in time -/

section Uniformity

open Finset Filter

variable {N : ℕ} {d : Fin N → ℕ}

private lemma card_halfEdge (d : Fin N → ℕ) : (Fintype.card (HalfEdge d) : ℝ) = ∑ v, (d v : ℝ) := by
  simp [HalfEdge, Fintype.card_sigma]

/-- The mean number of defects of a uniform pairing. -/
private noncomputable def defectMean (d : Fin N → ℕ) : ℝ :=
  (∑ p : Matching d, defect p) / Fintype.card (Matching d)

private lemma defectMean_nonneg (d : Fin N → ℕ) : 0 ≤ defectMean d :=
  div_nonneg (sum_nonneg fun p _ => defect_nonneg p) (Nat.cast_nonneg _)

private lemma sum_epiLaw_state {β γ s₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (t : ℝ) (p : Matching d) :
    ∑ x, epiLaw d β γ s₀ t p x = 1 / Fintype.card (Matching d) := by
  simp only [epiLaw, sum_evolve (isRateMatrix_sir _ hβ hγ), initLaw]
  rw [← mul_sum, Nat.card_eq_fintype_card]
  have h := stateMean_one (N := N) s₀
  simp only [stateMean, mul_one] at h
  rw [h, mul_one]

private lemma rank_mono {x y : Fin N → Fin 3} (h : x ≤ y) : rank x ≤ rank y :=
  sum_le_sum fun v _ => Fin.le_def.1 (h v)

section Single

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matching d} {X : ℝ → Ω → Fin N → Fin 3} {β γ s₀ : ℝ}

private lemma prob_not_typical (h : ConfigurationSIR Ω P N d G X β γ s₀) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs₀ : 0 < s₀ ∧ s₀ < 1) (hN : 0 < N) {B : ℝ} (hB : ∑ v, (d v : ℝ) ^ 2 ≤ B * N) {t : ℝ}
    (ht : 0 ≤ t) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ¬ Typical d s₀ K δ (G ω) (X t ω)} ≤ defectMean d / (δ * N) +
      (driftConst K δ + 1) * N / (δ * N) ^ 2 +
        3 * (18 * (K : ℝ) ^ 2 * (B * N) ^ 5 / (δ * (N : ℝ) ^ 3) ^ 2) := by
  classical
  have := nonempty_matching h
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have c1 : P.real {ω | δ * N ≤ defect (G ω)} ≤ defectMean d / (δ * N) := by
    refine prob_state_le h hβ hγ hs₀ ht (f := fun p _ => defect p) (fun p _ => defect_nonneg p)
      (by positivity) (le_of_eq ?_)
    rw [sum_comm]
    simp only [← sum_mul, sum_epiLaw_state hβ hγ]
    rw [defectMean, ← mul_sum]
    ring
  have c2 : P.real {ω | (δ * N) ^ 2 ≤ (if susDegree d (X t ω) < δ * N then 0 else
      profileDist d s₀ K (X t ω))} ≤ (driftConst K δ + 1) * N / (δ * N) ^ 2 :=
    prob_state_le h hβ hγ hs₀ ht
      (f := fun _ x => if susDegree d x < δ * N then 0 else profileDist d s₀ K x)
      (fun _ x => by split_ifs; exacts [le_rfl, profileDist_nonneg s₀ K x]) (by positivity)
      (profile_bound hβ hγ hs₀ K hδ hN ht)
  have c3 (A : Fin 3) : P.real {ω | (δ * (N : ℝ) ^ 3) ^ 2 ≤
      (susDegree d (X t ω) ^ 2 * tripleTrunc K (G ω) (X t ω) A - #(pairSet d K (X t ω)) *
        (pairCount (G ω) (X t ω) A * pairCount (G ω) (X t ω) 1)) ^ 2} ≤
      18 * (K : ℝ) ^ 2 * (B * N) ^ 5 / (δ * (N : ℝ) ^ 3) ^ 2 := by
    refine prob_state_le h hβ hγ hs₀ ht (f := fun p x => (susDegree d x ^ 2 * tripleTrunc K p x A -
      #(pairSet d K x) * (pairCount p x A * pairCount p x 1)) ^ 2) (fun _ _ => sq_nonneg _)
      (by positivity) ?_
    calc _ ≤ ∑ x, (∑ p, epiLaw d β γ s₀ t p x) * (18 * (K : ℝ) ^ 2 * (B * N) ^ 5) := by
          refine sum_le_sum fun x _ => (tripleTrunc_variance (invar_epiLaw β γ s₀ t)
            (epiLaw_nonneg hβ hγ hs₀ ht) x K A).trans (mul_le_mul_of_nonneg_left ?_
              (sum_nonneg fun p _ => epiLaw_nonneg hβ hγ hs₀ ht p x))
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (susDegree_nonneg d x) ?_ 5)
            (by positivity)
          refine le_trans (sum_le_sum fun v _ => ?_) hB
          split_ifs
          · exact nat_le_sq _
          · positivity
      _ = _ := by rw [← sum_mul, sum_epiLaw hβ hγ, one_mul]
  set S₁ := {ω | δ * N ≤ defect (G ω)}
  set S₂ := {ω | (δ * N) ^ 2 ≤ (if susDegree d (X t ω) < δ * N then 0 else
      profileDist d s₀ K (X t ω))}
  set S₃ := fun A : Fin 3 => {ω | (δ * (N : ℝ) ^ 3) ^ 2 ≤
      (susDegree d (X t ω) ^ 2 * tripleTrunc K (G ω) (X t ω) A - #(pairSet d K (X t ω)) *
        (pairCount (G ω) (X t ω) A * pairCount (G ω) (X t ω) 1)) ^ 2}
  have hsub : {ω | ¬ Typical d s₀ K δ (G ω) (X t ω)} ⊆ (S₁ ∪ S₂) ∪ ((S₃ 0 ∪ S₃ 1) ∪ S₃ 2) := by
    intro ω hω
    by_contra hout
    simp only [Set.mem_union, not_or] at hout
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hout
    have a6 (A : Fin 3) : ω ∉ S₃ A := by
      fin_cases A
      exacts [a3, a4, a5]
    refine hω ⟨(not_le.1 a1).le, or_iff_not_imp_left.2 fun a7 => ⟨?_, fun A => ?_⟩⟩
    · have a8 : ¬ (δ * N) ^ 2 ≤ (if susDegree d (X t ω) < δ * N then 0 else
        profileDist d s₀ K (X t ω)) := a2
      rw [ite_eq_right a7, not_le] at a8
      obtain ⟨θ, hθ, a9⟩ := exists_profileGap_lt (d := d) s₀ K (X t ω) (sub_pos.2 a8)
      rw [add_sub_cancel] at a9
      refine ⟨θ, hθ, fun k hk => (abs_lt_of_sq_lt_sq (lt_of_le_of_lt ?_ a9) (by positivity)).le⟩
      exact single_le_sum (f := fun k => (susCount d (X t ω) k - s₀ * degCount d k * θ ^ k) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_range.2 hk)
    · exact (abs_lt_of_sq_lt_sq (not_le.1 (a6 A)) (by positivity)).le
  have h1 := measureReal_mono (μ := P) hsub
  have h2 := measureReal_union_le (μ := P) (S₁ ∪ S₂) ((S₃ 0 ∪ S₃ 1) ∪ S₃ 2)
  have h3 := measureReal_union_le (μ := P) S₁ S₂
  have h4 := measureReal_union_le (μ := P) (S₃ 0 ∪ S₃ 1) (S₃ 2)
  have h5 := measureReal_union_le (μ := P) (S₃ 0) (S₃ 1)
  linarith [c3 0, c3 1, c3 2]

private lemma prob_rank_step (h : ConfigurationSIR Ω P N d G X β γ s₀) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs₀ : 0 < s₀ ∧ s₀ < 1) {B : ℝ} (hB : ∑ v, (d v : ℝ) ^ 2 ≤ B * N) {s t δ : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (htδ : (β * B + γ) * t ≤ δ / 4) :
    P.real {ω | rank (X s ω) + (⌊δ * N⌋₊ + 1) ≤ rank (X (s + t) ω)} ≤ Real.exp (-(δ / 4 * N)) := by
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (prob_rank_le h hβ hγ hs₀ hs ht _).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ (⌊δ * N⌋₊ + 1) = Real.exp ((⌊δ * N⌋₊ + 1 : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h1, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : δ * N ≤ (⌊δ * N⌋₊ + 1 : ℕ) := by push_cast; exact (Nat.lt_floor_add_one _).le
  have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos two_pos
    norm_num at this ⊢
    linarith
  have h4 : δ * N * (1 / 2) ≤ (⌊δ * N⌋₊ + 1 : ℕ) * Real.log 2 :=
    mul_le_mul h2 h3 (by norm_num) (Nat.cast_nonneg _)
  have h5 : ∑ v, (d v : ℝ) ≤ B * N := (sum_le_sum fun v _ => nat_le_sq _).trans hB
  have h6 : (β * ∑ v, (d v : ℝ) + γ * N) * t ≤ δ / 4 * N := by
    calc (β * ∑ v, (d v : ℝ) + γ * N) * t ≤ (β * (B * N) + γ * N) * t :=
          mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h5 hβ]) ht
      _ = (β * B + γ) * t * N := by ring
      _ ≤ δ / 4 * N := mul_le_mul_of_nonneg_right htδ hNr
  linarith

end Single

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {size : ℕ → ℕ}
  {d : (j : ℕ) → Fin (size j) → ℕ}

omit [IsProbabilityMeasure ν] in
private lemma exists_sq_bound (hdeg : DegreeApproximation ν size d) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, ∑ v, (d j v : ℝ) ^ 2 ≤ B * size j := by
  obtain ⟨B, hB⟩ := hdeg.2.2.2.bddAbove_range
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun j => ?_⟩
  have h1 : (∑ v, (d j v : ℝ) ^ 2) / size j ≤ max B 1 := (hB ⟨j, rfl⟩).trans (le_max_left _ _)
  rwa [div_le_iff₀ (size_pos hdeg j)] at h1

omit [IsProbabilityMeasure ν] in
private lemma tendsto_size_cast (hdeg : DegreeApproximation ν size d) :
    Tendsto (fun j => (size j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hdeg.2.1

private lemma tendsto_halfEdges (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hdeg : DegreeApproximation ν size d) :
    Tendsto (fun j => (∑ v, (d j v : ℝ)) / size j) atTop (𝓝 (ψ₁ ν 1)) := by
  have h1 : ψ₁ ν 1 = ∑' k : ℕ, ν.real {k} * k := by
    rw [(hasDerivWithinAt_pgf h ⟨zero_le_one, le_rfl⟩).2]
    exact tsum_congr fun k => by rw [one_pow, mul_one]
  rw [h1]
  refine tendsto_vertex_mean h hdeg (J := fun n => n) tendsto_id (f := fun j v => (d j v : ℝ))
    (C := 1) (fun n v _ => ?_) fun k => ?_
  · rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]; exact nat_le_sq _
  · refine ((tendsto_degCount hdeg tendsto_id k).mul_const (k : ℝ)).congr fun n => ?_
    rw [div_mul_eq_mul_div, degCount, sum_mul]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    by_cases h2 : d n v = k
    · simp [h2]
    · simp [h2]

omit [IsProbabilityMeasure ν] in
private lemma tendsto_cube (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hdeg : DegreeApproximation ν size d) :
    Tendsto (fun j => (∑ v, (d j v : ℝ) ^ 3 / size j) / size j) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_sq_bound hdeg
  refine tendsto_vertex_mean_zero h hdeg (J := fun n => n) tendsto_id
    (f := fun j v => (d j v : ℝ) ^ 3 / size j) (C := B) (fun n v _ => ?_) fun k => ?_
  · have hN := size_pos hdeg n
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hN]
    have h1 : (d n v : ℝ) ^ 2 ≤ ∑ v, (d n v : ℝ) ^ 2 :=
      single_le_sum (f := fun v => (d n v : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ v)
    have h2 := (nat_le_sq (d n v)).trans (h1.trans (hB n))
    calc (d n v : ℝ) ^ 3 = d n v * (d n v : ℝ) ^ 2 := by ring
      _ ≤ B * size n * (d n v : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by ring
  · refine squeeze_zero (g := fun n => (k : ℝ) ^ 3 / size n) (fun n => ?_) (fun n => ?_)
      (tendsto_const_nhds.div_atTop (tendsto_size_cast hdeg))
    · exact div_nonneg (sum_nonneg fun v _ => by split_ifs <;> positivity) (Nat.cast_nonneg _)
    · have hN := size_pos hdeg n
      refine div_le_div_of_nonneg_right ?_ hN.le
      calc _ ≤ ∑ _v : Fin (size n), (k : ℝ) ^ 3 / size n := sum_le_sum fun v _ => by
            split_ifs with h2
            · rw [h2]
            · positivity
        _ = (k : ℝ) ^ 3 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp

private lemma tendsto_defectMean (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hmean : 0 < ψ₁ ν 1) (hdeg : DegreeApproximation ν size d)
    (hne : ∀ j, Nonempty (Matching (d j))) :
    Tendsto (fun j => defectMean (d j) / size j) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_sq_bound hdeg
  set μ := ψ₁ ν 1 with hμ
  have hsz := tendsto_size_cast hdeg
  have hlim : Tendsto (fun j => 4 / μ * ((∑ v, (d j v : ℝ) ^ 3 / size j) / size j) +
      16 * B ^ 2 / μ ^ 2 / size j) atTop (𝓝 0) := by
    simpa using ((tendsto_cube h hdeg).const_mul (4 / μ)).add
      (tendsto_const_nhds (x := 16 * B ^ 2 / μ ^ 2).div_atTop hsz)
  refine squeeze_zero' (Eventually.of_forall fun j =>
    div_nonneg (defectMean_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [(tendsto_halfEdges h hdeg).eventually_const_lt (half_lt_self hmean),
    hsz.eventually_ge_atTop (12 / μ + 4)] with j h1 h2
  have hN := size_pos hdeg j
  have := hne j
  rw [lt_div_iff₀ hN] at h1
  have h3 : 12 ≤ μ * size j := by
    have : 12 / μ ≤ size j := by linarith
    rwa [div_le_iff₀' hmean] at this
  set M : ℝ := ((Fintype.card (HalfEdge (d j)) : ℕ) : ℝ) with hM
  have hMe : M = ∑ v, (d j v : ℝ) := card_halfEdge (d j)
  rw [← hMe] at h1
  have h4 : μ / 4 * size j ≤ M - 3 := by linarith
  have h5 : 4 ≤ Fintype.card (HalfEdge (d j)) := by
    have h10 : (4 : ℝ) ≤ M := by linarith
    rw [hM] at h10
    exact_mod_cast h10
  have hq : 0 < μ / 4 * size j := by positivity
  have hcard : (0 : ℝ) < Fintype.card (Matching (d j)) := Nat.cast_pos.2 Fintype.card_pos
  have h6 : defectMean (d j) ≤ (∑ v, (d j v : ℝ) ^ 3) / (M - 1) +
      (∑ v, (d j v : ℝ) ^ 2) ^ 2 / ((M - 2) * (M - 3)) := by
    rw [defectMean, div_le_iff₀' hcard]
    exact sum_defect_le h5
  have h7 : (∑ v, (d j v : ℝ) ^ 3) / (M - 1) ≤ (∑ v, (d j v : ℝ) ^ 3) / (μ / 4 * size j) :=
    div_le_div_of_nonneg_left (sum_nonneg fun v _ => by positivity) hq (by linarith)
  have h8 : (∑ v, (d j v : ℝ) ^ 2) ^ 2 / ((M - 2) * (M - 3)) ≤
      (B * size j) ^ 2 / ((μ / 4 * size j) * (μ / 4 * size j)) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (sum_nonneg fun v _ => sq_nonneg _) (hB j) 2)
      (mul_pos hq hq) (mul_le_mul (by linarith) h4 hq.le (by linarith))
  have h9 : 4 / μ * ((∑ v, (d j v : ℝ) ^ 3 / size j) / size j) + 16 * B ^ 2 / μ ^ 2 / size j =
      ((∑ v, (d j v : ℝ) ^ 3) / (μ / 4 * size j) +
        (B * size j) ^ 2 / ((μ / 4 * size j) * (μ / 4 * size j))) / size j := by
    rw [← sum_div]
    field_simp
    ring
  rw [h9]
  exact div_le_div_of_nonneg_right (by linarith) hN.le

/-- On compact time intervals the epidemic stays close to typical states. -/
private lemma tendsto_nearTypical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (j : ℕ) → Ω → Matching (d j)}
    {X : (j : ℕ) → ℝ → Ω → Fin (size j) → Fin 3} {β γ s₀ : ℝ}
    (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hmean : 0 < ψ₁ ν 1) (hdeg : DegreeApproximation ν size d)
    (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) β γ s₀) (hβ : 0 < β) (hγ : 0 < γ)
    (hs₀ : 0 < s₀ ∧ s₀ < 1) (T : ℝ) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun j => P {ω | ∃ t ∈ Set.Icc 0 T,
      ¬ NearTypical (d j) s₀ K δ (G j ω) (X j t ω)}) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_sq_bound hdeg
  have hL : 0 < β * B + γ := by positivity
  set η := δ / 4 / (β * B + γ) with hη
  have hη0 : 0 < η := by positivity
  set m := ⌊T / η⌋₊ + 1 with hm
  set b : ℕ → ℝ := fun j => (defectMean (d j) / (δ * size j) +
      (driftConst K δ + 1) * size j / (δ * size j) ^ 2 +
        3 * (18 * (K : ℝ) ^ 2 * (B * size j) ^ 5 / (δ * (size j : ℝ) ^ 3) ^ 2)) +
          Real.exp (-(δ / 4 * size j)) with hb
  have hsz := tendsto_size_cast hdeg
  have hblim : Tendsto b atTop (𝓝 0) := by
    have t1 :=
      (tendsto_defectMean h hmean hdeg fun j => nonempty_matching (hSIR j)).const_mul (1 / δ)
    have t2 := tendsto_const_nhds (x := (driftConst K δ + 1) / δ ^ 2 +
      54 * (K : ℝ) ^ 2 * B ^ 5 / δ ^ 2).div_atTop hsz
    have t3 : Tendsto (fun j => Real.exp (-(δ / 4 * size j))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hsz.const_mul_atTop (by positivity))
    have t4 := (t1.add t2).add t3
    simp only [mul_zero, add_zero] at t4
    refine t4.congr fun j => ?_
    have hN := size_pos hdeg j
    simp only [hb]
    field_simp
    ring
  have hbd (j : ℕ) : P {ω | ∃ t ∈ Set.Icc 0 T, ¬ NearTypical (d j) s₀ K δ (G j ω) (X j t ω)} ≤
      ENNReal.ofReal (m * b j) := by
    set A : ℕ → Set Ω := fun i => {ω | ¬ Typical (d j) s₀ K δ (G j ω) (X j (i * η) ω)}
    set R : ℕ → Set Ω := fun i =>
      {ω | rank (X j (i * η) ω) + (⌊δ * size j⌋₊ + 1) ≤ rank (X j (i * η + η) ω)}
    set Z : Set Ω := {ω | ∃ s t, 0 ≤ s ∧ s ≤ t ∧ ¬ X j s ω ≤ X j t ω}
    have hsub : {ω | ∃ t ∈ Set.Icc 0 T, ¬ NearTypical (d j) s₀ K δ (G j ω) (X j t ω)} ⊆
        Z ∪ ⋃ i ∈ range m, (A i ∪ R i) := by
      rintro ω ⟨t, ht, hω⟩
      by_contra hout
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, mem_range] at hout
      obtain ⟨hZ, hAR⟩ := hout
      have hmono (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : X j s ω ≤ X j t ω := by
        by_contra h1
        exact hZ ⟨s, t, hs, hst, h1⟩
      have hi0 : 0 ≤ t / η := div_nonneg ht.1 hη0.le
      have hi : ⌊t / η⌋₊ < m :=
        Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right ht.2 hη0.le))
      obtain ⟨h1, h2⟩ := hAR _ hi
      have h3 : (⌊t / η⌋₊ : ℝ) * η ≤ t := by
        rw [← le_div_iff₀ hη0]; exact Nat.floor_le hi0
      have h4 : t ≤ (⌊t / η⌋₊ : ℝ) * η + η := by
        have := (Nat.lt_floor_add_one (t / η)).le
        rw [div_le_iff₀ hη0] at this
        linarith
      have h5 : (0 : ℝ) ≤ (⌊t / η⌋₊ : ℝ) * η := by positivity
      refine hω ⟨X j ((⌊t / η⌋₊ : ℝ) * η) ω, not_not.1 h1, hmono _ _ h5 h3, ?_⟩
      have h6 : rank (X j t ω) ≤ rank (X j ((⌊t / η⌋₊ : ℝ) * η + η) ω) :=
        rank_mono (hmono _ _ (h5.trans h3) h4)
      have h7 : ¬ rank (X j ((⌊t / η⌋₊ : ℝ) * η) ω) + (⌊δ * size j⌋₊ + 1) ≤
          rank (X j ((⌊t / η⌋₊ : ℝ) * η + η) ω) := h2
      have h8 : rank (X j t ω) ≤ rank (X j ((⌊t / η⌋₊ : ℝ) * η) ω) + ⌊δ * size j⌋₊ := by omega
      have h9 : (⌊δ * size j⌋₊ : ℝ) ≤ δ * size j := Nat.floor_le (by positivity)
      have h10 : (rank (X j t ω) : ℝ) ≤ rank (X j ((⌊t / η⌋₊ : ℝ) * η) ω) + ⌊δ * size j⌋₊ := by
        exact_mod_cast h8
      linarith
    have hone (i : ℕ) : P (A i ∪ R i) ≤ ENNReal.ofReal (b j) := by
      have hiη : (0 : ℝ) ≤ i * η := by positivity
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
      · exact prob_not_typical (hSIR j) hβ.le hγ.le hs₀ (hdeg.1 j).1 (hB j) hiη K hδ
      · refine prob_rank_step (hSIR j) hβ.le hγ.le hs₀ (hB j) hiη hη0.le (le_of_eq ?_)
        rw [hη]; field_simp
    calc _ ≤ P (Z ∪ ⋃ i ∈ range m, (A i ∪ R i)) := measure_mono hsub
      _ ≤ P Z + P (⋃ i ∈ range m, (A i ∪ R i)) := measure_union_le _ _
      _ ≤ 0 + ∑ i ∈ range m, P (A i ∪ R i) :=
        add_le_add (measure_not_mono (hSIR j) hβ.le hγ.le).le (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _i ∈ range m, ENNReal.ofReal (b j) := by
        rw [zero_add]; exact sum_le_sum fun i _ => hone i
      _ = ENNReal.ofReal (m * b j) := by
        rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbd
  have := ENNReal.tendsto_ofReal (hblim.const_mul (m : ℝ))
  simpa using this

end Uniformity

/-! ### The identity `ψ'' ψ = κ ψ' ^ 2` makes the closure exact -/

section Exactness

open Finset Filter

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {size : ℕ → ℕ}
  {d : (j : ℕ) → Fin (size j) → ℕ}

private lemma exists_residual_lt (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hmean : 0 < ψ₁ ν 1) (hdeg : DegreeApproximation ν size d) {s₀ κ : ℝ} (hs : 0 < s₀ ∧ s₀ < 1)
    (hκ : 0 ≤ κ) (hid : DegreeIdentity ν κ) (A : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (δ : ℝ), 0 < δ ∧ ∃ j₀, ∀ j ≥ j₀, ∀ p x, NearTypical (d j) s₀ K δ p x →
      |residual (d j) κ p x A| < ε := by
  by_contra! hcon
  have h1 (n : ℕ) := hcon n (1 / ((n : ℝ) + 1)) (by positivity) n
  choose J hJ p x hnear hres using h1
  have hJt : Tendsto J atTop atTop := tendsto_atTop_mono hJ tendsto_id
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hlim : Tendsto (fun n => residual (d (J n)) κ (p n) (x n) A) U (𝓝 0) := by
    rcases limit_structure h hmean hdeg hs U hU hJt hnear (κ := κ) with h0 | ⟨θ, hθ, u, -, -, hr⟩
    · refine squeeze_zero_norm (fun n => abs_residual_le hκ (p n) (x n) A) ?_
      simpa using (tendsto_susSq_zero h hdeg (hJt.mono_left hU) h0).const_mul (1 + κ)
    · have h2 := hr A
      rwa [hid θ ⟨hθ.1.le, hθ.2⟩, sub_self, mul_zero, zero_div] at h2
  have h2 := (hlim.abs.eventually_lt_const (by rwa [abs_zero])).exists
  obtain ⟨n, hn⟩ := h2
  exact absurd hn (not_lt.2 (hres n))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : (j : ℕ) → Ω → Matching (d j)} {X : (j : ℕ) → ℝ → Ω → Fin (size j) → Fin 3} {β γ s₀ κ : ℝ}

private lemma exactClosure_of_identity (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hmean : 0 < ψ₁ ν 1) (hdeg : DegreeApproximation ν size d)
    (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) β γ s₀) (hβ : 0 < β) (hγ : 0 < γ)
    (hs₀ : 0 < s₀ ∧ s₀ < 1) (hκ : 0 ≤ κ) (hid : DegreeIdentity ν κ) :
    ExactClosure Ω P size d G X κ := by
  intro A _ T _ ε hε
  obtain ⟨K, δ, hδ, j₀, hj⟩ := exists_residual_lt h hmean hdeg hs₀ hκ hid A hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nearTypical h hmean hdeg hSIR hβ hγ hs₀ T K hδ)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop j₀] with j hjj
  refine measure_mono ?_
  rintro ω ⟨t, ht, hω⟩
  refine ⟨t, ht, fun hnear => ?_⟩
  have h1 := hj j hjj _ _ hnear
  rw [sub_zero] at hω
  exact absurd h1 (not_lt.2 hω)

/-! ### An exact closure forces the identity -/

private lemma exists_pairCount_small (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hmean : 0 < ψ₁ ν 1) (hdeg : DegreeApproximation ν size d) (hs : 0 < s₀ ∧ s₀ < 1)
    {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h2 : θ₂ ≤ 1) (h12 : θ₁ ≤ θ₂)
    (hD : ∀ θ ∈ Set.Icc θ₁ θ₂, ψ₂ ν θ * pgf id ν θ - κ * ψ₁ ν θ ^ 2 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (δ : ℝ), 0 < δ ∧ ∃ j₀, ∀ j ≥ j₀, ∀ p x, NearTypical (d j) s₀ K δ p x →
      |residual (d j) κ p x 1| < δ → s₀ * pgf id ν θ₁ * size j ≤ susTotal x →
      susTotal x ≤ s₀ * pgf id ν θ₂ * size j + 1 → pairCount p x 1 < ε * size j := by
  by_contra! hcon
  have h3 (n : ℕ) := hcon n (1 / ((n : ℝ) + 1)) (by positivity) n
  choose J hJ p x hnear hres hlow hup hbig using h3
  have hJt : Tendsto J atTop atTop := tendsto_atTop_mono hJ tendsto_id
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hJU := hJt.mono_left hU
  have hN (n : ℕ) : (0 : ℝ) < size (J n) := size_pos hdeg (J n)
  have hlim : Tendsto (fun n => pairCount (p n) (x n) 1 / size (J n)) U (𝓝 0) := by
    rcases limit_structure h hmean hdeg hs U hU hJt hnear (κ := κ) with h0 | ⟨θ, hθ, u, hσ, hu, hr⟩
    · exact squeeze_zero (fun n => div_nonneg (pairCount_nonneg _ _ _) (hN n).le)
        (fun n => div_le_div_of_nonneg_right (pairCount_le _ _ _) (hN n).le) h0
    · have hr0 : Tendsto (fun n => residual (d (J n)) κ (p n) (x n) 1) U (𝓝 0) :=
        squeeze_zero_norm (fun n => (hres n).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU)
      have h4 := tendsto_nhds_unique (hr 1) hr0
      have hθI : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
      have a1 : s₀ * pgf id ν θ₁ ≤ s₀ * pgf id ν θ :=
        ge_of_tendsto hσ (Eventually.of_forall fun n => (le_div_iff₀ (hN n)).2 (hlow n))
      have a2 : s₀ * pgf id ν θ ≤ s₀ * pgf id ν θ₂ := by
        have a3 : Tendsto (fun n => s₀ * pgf id ν θ₂ + 1 / (size (J n) : ℝ)) U
            (𝓝 (s₀ * pgf id ν θ₂ + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ((tendsto_size_cast hdeg).comp hJU))
        rw [add_zero] at a3
        refine le_of_tendsto_of_tendsto hσ a3 (Eventually.of_forall fun n => ?_)
        rw [div_le_iff₀ (hN n), add_mul, one_div_mul_cancel (hN n).ne']
        exact hup n
      have hsm := strictMonoOn_pgf h hmean
      have a4 : θ₁ ≤ θ := (hsm.le_iff_le ⟨h1.le, h12.trans h2⟩ hθI).1
        (le_of_mul_le_mul_left a1 hs.1)
      have a5 : θ ≤ θ₂ := (hsm.le_iff_le hθI ⟨h1.le.trans h12, h2⟩).1
        (le_of_mul_le_mul_left a2 hs.1)
      have a6 : s₀ * ψ₁ ν θ ^ 2 * pgf id ν θ ≠ 0 :=
        (mul_pos (mul_pos hs.1 (pow_pos (psi_one_pos h hmean hθ.1 hθ.2) 2))
          (pgf_pos h hmean hθ.1 hθ.2)).ne'
      have a7 : u 1 = 0 := by
        rcases div_eq_zero_iff.1 h4 with a8 | a8
        · rcases mul_eq_zero.1 a8 with a9 | a9
          · exact mul_self_eq_zero.1 a9
          · exact absurd a9 (hD θ ⟨a4, a5⟩)
        · exact absurd a8 a6
      rwa [a7] at hu
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  rw [div_lt_iff₀ (hN n)] at hn
  exact absurd hn (not_lt.2 (hbig n))

section Mean

variable {N : ℕ} {e : Fin N → ℕ}

/-- The expectation of a function of the pairing and the state at time `t`. -/
private noncomputable def epiMean (e : Fin N → ℕ) (β γ s₀ t : ℝ)
    (f : Matching e → (Fin N → Fin 3) → ℝ) : ℝ :=
  ∑ p, ∑ x, epiLaw e β γ s₀ t p x * f p x

private lemma epiMean_mono (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 < s₀ ∧ s₀ < 1) {t : ℝ} (ht : 0 ≤ t)
    {f g : Matching e → (Fin N → Fin 3) → ℝ} (hfg : ∀ p x, f p x ≤ g p x) :
    epiMean e β γ s₀ t f ≤ epiMean e β γ s₀ t g :=
  sum_le_sum fun p _ => sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hfg p x) (epiLaw_nonneg hβ hγ hs ht p x)

private lemma epiMean_affine [Nonempty (Matching e)] (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (t a b : ℝ)
    (f : Matching e → (Fin N → Fin 3) → ℝ) :
    epiMean e β γ s₀ t (fun p x => a + b * f p x) = a + b * epiMean e β γ s₀ t f := by
  have h1 := sum_epiLaw (d := e) (s₀ := s₀) hβ hγ t
  rw [sum_comm] at h1
  have h2 : epiMean e β γ s₀ t (fun p x => a + b * f p x) =
      a * (∑ p, ∑ x, epiLaw e β γ s₀ t p x) + b * epiMean e β γ s₀ t f := by
    simp only [epiMean, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun x _ => by ring
  rw [h2, h1, mul_one]

private lemma epiMean_zero [Nonempty (Matching e)] (f : (Fin N → Fin 3) → ℝ) :
    epiMean e β γ s₀ 0 (fun _ x => f x) = stateMean s₀ f := by
  rw [← sum_initLaw (d := e) s₀ f]
  simp only [epiMean, epiLaw, evolve_zero]

/-- A function of the state whose drift is at least `-r` loses at most `r T` on average. -/
private lemma epiMean_drift (f : (Fin N → Fin 3) → ℝ) {r T : ℝ} (hT : 0 ≤ T)
    (hr : ∀ t ∈ Set.Icc 0 T, -r ≤ epiMean e β γ s₀ t
      fun p x => ∑ z, sirRateMatrix (mult p) β γ x z * f z) :
    epiMean e β γ s₀ 0 (fun _ x => f x) - r * T ≤ epiMean e β γ s₀ T fun _ x => f x := by
  have hd (t : ℝ) : HasDerivAt (fun t => epiMean e β γ s₀ t (fun _ x => f x) + r * t)
      (epiMean e β γ s₀ t (fun p x => ∑ z, sirRateMatrix (mult p) β γ x z * f z) + r * 1) t :=
    (HasDerivAt.fun_sum fun p _ => hasDerivAt_evolve _ _ _ t).add ((hasDerivAt_id t).const_mul r)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs' => by
      rw [interior_Icc] at hs'
      rw [(hd s).deriv]
      linarith [hr s ⟨hs'.1.le, hs'.2.le⟩]
  have := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [mul_zero, add_zero] at this
  linarith

/-- The number of susceptible vertices, clamped to `[a, b]`. -/
private noncomputable def clampS (a b : ℝ) (x : Fin N → Fin 3) : ℝ := max a (min (susTotal x) b)

private lemma sum_rate_clamp (p : Matching e) (hβ : 0 ≤ β) (γ a b : ℝ) (x : Fin N → Fin 3) :
    -β * (if a ≤ susTotal x ∧ susTotal x ≤ b + 1 then pairCount p x 1 else 0) ≤
      ∑ y, sirRateMatrix (mult p) β γ x y * clampS a b y := by
  have h2 : pairCount p x 1 = _ := (sum_susceptible_infNbr p x).symm
  have h3 : -β * (if a ≤ susTotal x ∧ susTotal x ≤ b + 1 then pairCount p x 1 else 0) =
      ∑ i, if x i = 0 then -β * (if a ≤ susTotal x ∧ susTotal x ≤ b + 1 then infNbr p x i else 0)
        else 0 := by
    rw [h2]
    split_ifs with h4
    · rw [mul_sum]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp
  rw [h3, sum_rate_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases h0 : x i = 0
  · have h5 : x i ≠ 1 := by rw [h0]; decide
    rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right h5, add_zero, clampS, clampS,
      susTotal_update h0]
    have h6 := infNbr_nonneg p x i
    have h7 : 0 ≤ β * infNbr p x i := mul_nonneg hβ h6
    split_ifs with h4
    · have h8 : -1 ≤ max a (min (susTotal x - 1) b) - max a (min (susTotal x) b) := by
        have h9 : min (susTotal x) b ≤ min (susTotal x - 1) b + 1 := by
          rcases min_cases (susTotal x - 1) b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
          · linarith [min_le_left (susTotal x) b]
          · linarith [min_le_right (susTotal x) b]
        have h10 : max a (min (susTotal x) b) ≤ max a (min (susTotal x - 1) b) + 1 :=
          max_le (by linarith [le_max_left a (min (susTotal x - 1) b)])
            (by linarith [le_max_right a (min (susTotal x - 1) b)])
        linarith
      nlinarith
    · have h8 : max a (min (susTotal x - 1) b) - max a (min (susTotal x) b) = 0 := by
        rw [sub_eq_zero]
        rcases not_and_or.1 h4 with h9 | h9
        · rw [max_eq_left ((min_le_left _ _).trans (by linarith)),
            max_eq_left ((min_le_left _ _).trans (by linarith))]
        · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      rw [h8]; simp
  · by_cases h1 : x i = 1
    · have h5 : susTotal (Function.update x i 2) = susTotal x := sum_update_recover h1 fun _ => 1
      simp [h1, clampS, h5]
    · simp [h0, h1]

/-- The initial number of infectious contacts of the susceptible vertices. -/
private lemma initial_pairCount (hs : 0 < s₀ ∧ s₀ < 1) (p : Matching e) :
    s₀ * (1 - s₀) * (∑ v, (e v : ℝ) - defect p) ≤ stateMean s₀ fun x => pairCount p x 1 := by
  have h1 (h : HalfEdge e) : s₀ * (1 - s₀) * (1 - if (p.1 h).1 = h.1 then 1 else 0) ≤
      stateMean s₀ fun x => if x h.1 = 0 ∧ partner p x h = 1 then 1 else 0 := by
    split_ifs with h2
    · rw [sub_self, mul_zero]
      exact stateMean_nonneg hs fun x => by split_ifs <;> norm_num
    · have h3 := stateMean_pair s₀ (fun c => if c = 0 then 1 else 0)
        (fun c => if c = 1 then 1 else 0) (Ne.symm h2)
      rw [siteMean_eq, siteMean_eq] at h3
      have h4 : (fun x : Fin N → Fin 3 => if x h.1 = 0 ∧ partner p x h = 1 then (1 : ℝ) else 0) =
          fun x => (if x h.1 = 0 then 1 else 0) * if x (p.1 h).1 = 1 then 1 else 0 := by
        ext x
        by_cases h5 : x h.1 = 0 <;> by_cases h6 : x (p.1 h).1 = 1 <;> simp [partner, h5, h6]
      rw [h4, h3]
      simp
  have h5 : (stateMean s₀ fun x => pairCount p x 1) = ∑ h : HalfEdge e,
      stateMean s₀ fun x => if x h.1 = 0 ∧ partner p x h = 1 then 1 else 0 := by
    simp only [pairCount, stateMean_sum]
  have h6 : (∑ h : HalfEdge e, if (p.1 h).1 = h.1 then (1 : ℝ) else 0) ≤ defect p := by
    refine sum_le_sum fun h _ => ?_
    refine le_trans ?_ (single_le_sum (fun k _ => ?_) (mem_univ (p.1 h)))
    · split_ifs with h2 h7 h7
      · norm_num
      · norm_num
      · exact absurd ⟨((p.2 h).1).symm, h2.symm⟩ h7
      all_goals norm_num
    · split_ifs <;> norm_num
  rw [h5]
  refine le_trans ?_ (sum_le_sum fun h _ => h1 h)
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, card_halfEdge]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hs.1.le (by linarith [hs.2]))

private lemma mean_pairCount_ge [Nonempty (Matching e)] (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : 0 < s₀ ∧ s₀ < 1) {t : ℝ} (ht : 0 ≤ t) :
    s₀ * (1 - s₀) * (∑ v, (e v : ℝ) - defectMean e) - 2 * ((β + γ) * (∑ v, (e v : ℝ) ^ 2) * t) ≤
      epiMean e β γ s₀ t fun p x => pairCount p x 1 := by
  have hc : (0 : ℝ) < Fintype.card (Matching e) := Nat.cast_pos.2 Fintype.card_pos
  have h1 (p : Matching e) : 1 / (Fintype.card (Matching e) : ℝ) * (s₀ * (1 - s₀) *
      (∑ v, (e v : ℝ) - defect p) - 2 * ((β + γ) * (∑ v, (e v : ℝ) ^ 2) * t)) ≤
      ∑ x, epiLaw e β γ s₀ t p x * pairCount p x 1 := by
    have h2 (z : Fin N → Fin 3) : pairCount p z 1 - 2 * ((β + γ) * (∑ v, (e v : ℝ) ^ 2) * t) ≤
        ∑ x, ctmcTransition (sirRateMatrix (mult p) β γ) t z x * pairCount p x 1 := by
      have h3 := transition_changeDegree p hβ hγ z ht
      have h4 := (isRateMatrix_sir p hβ hγ).sum_ctmcTransition t z
      have h5 : ∑ x, ctmcTransition (sirRateMatrix (mult p) β γ) t z x *
          (pairCount p z 1 - 2 * changeDegree e z x) ≤
          ∑ x, ctmcTransition (sirRateMatrix (mult p) β γ) t z x * pairCount p x 1 := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
          ((isRateMatrix_sir p hβ hγ).ctmcTransition_nonneg ht z x)
        have := (abs_le.1 (abs_pairCount_sub_le p z x 1)).2
        linarith
      refine le_trans ?_ h5
      have h6 : ∑ x, ctmcTransition (sirRateMatrix (mult p) β γ) t z x *
          (pairCount p z 1 - 2 * changeDegree e z x) =
          (∑ x, ctmcTransition (sirRateMatrix (mult p) β γ) t z x) * pairCount p z 1 -
            2 * ∑ x, ctmcTransition (sirRateMatrix (mult p) β γ) t z x * changeDegree e z x := by
        rw [sum_mul, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [h6, h4, one_mul]
      linarith
    have h7 : ∑ x, epiLaw e β γ s₀ t p x * pairCount p x 1 = ∑ z, initLaw e s₀ p z *
        ∑ x, ctmcTransition (sirRateMatrix (mult p) β γ) t z x * pairCount p x 1 := by
      simp only [epiLaw, evolve, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => mul_assoc _ _ _
    rw [h7]
    refine le_trans ?_ (sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (h2 z) (initLaw_nonneg hs p z))
    have h8 : ∑ z, initLaw e s₀ p z *
        (pairCount p z 1 - 2 * ((β + γ) * (∑ v, (e v : ℝ) ^ 2) * t)) =
        1 / (Fintype.card (Matching e) : ℝ) * ((stateMean s₀ fun z => pairCount p z 1) -
          2 * ((β + γ) * (∑ v, (e v : ℝ) ^ 2) * t)) := by
      have h9 := stateMean_one (N := N) s₀
      simp only [stateMean, mul_one] at h9
      simp only [initLaw, stateMean, Nat.card_eq_fintype_card, mul_assoc, ← mul_sum]
      congr 1
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, h9, one_mul]
    rw [h8]
    exact mul_le_mul_of_nonneg_left (by linarith [initial_pairCount hs p]) (by positivity)
  refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => h1 p)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul, defectMean]
  field_simp

private lemma stateMean_affine (a b : ℝ) (f : (Fin N → Fin 3) → ℝ) :
    stateMean s₀ (fun x => a + b * f x) = a + b * stateMean s₀ f := by
  have h9 := stateMean_one (N := N) s₀
  simp only [stateMean, mul_one] at h9 ⊢
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, h9, one_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => by ring

private lemma stateMean_susTotal : stateMean (N := N) s₀ susTotal = s₀ * N := by
  have h1 : stateMean (N := N) s₀ susTotal =
      ∑ v : Fin N, stateMean s₀ fun x => (fun c : Fin 3 => if c = 0 then (1 : ℝ) else 0) (x v) := by
    rw [← stateMean_sum]; rfl
  have h2 (v : Fin N) := stateMean_site s₀ (fun c : Fin 3 => if c = 0 then (1 : ℝ) else 0) v
  refine (h1.trans (sum_congr rfl fun v _ => h2 v)).trans ?_
  rw [siteMean_eq]
  simp [mul_comm]

end Mean

end Exactness

/-! ### An exact closure forces the identity `ψ'' ψ = κ ψ' ^ 2` -/

section Converse

open Finset Filter

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {size : ℕ → ℕ}
  {d : (j : ℕ) → Fin (size j) → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : (j : ℕ) → Ω → Matching (d j)}
  {X : (j : ℕ) → ℝ → Ω → Fin (size j) → Fin 3} {β γ s₀ κ : ℝ}

omit [IsProbabilityMeasure ν] in
private lemma epiMean_ind {N : ℕ} {e : Fin N → ℕ} {H : Ω → Matching e} {Y : ℝ → Ω → Fin N → Fin 3}
    (h : ConfigurationSIR Ω P N e H Y β γ s₀) {t : ℝ} (ht : 0 ≤ t)
    (Q : Matching e → (Fin N → Fin 3) → Prop) [∀ p x, Decidable (Q p x)] :
    epiMean e β γ s₀ t (fun p x => if Q p x then 1 else 0) = P.real {ω | Q (H ω) (Y t ω)} := by
  rw [prob_state h ht Q, epiMean, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun p _ => by split_ifs <;> simp

/-- If the closure is exact and the identity fails between `θ₁` and `θ₂`, there are few infectious
contacts on average while the susceptible fraction lies in the corresponding window. -/
private lemma mean_window_small (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hmean : 0 < ψ₁ ν 1) (hdeg : DegreeApproximation ν size d)
    (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) β γ s₀) (hβ : 0 < β) (hγ : 0 < γ)
    (hs₀ : 0 < s₀ ∧ s₀ < 1) (hex : ExactClosure Ω P size d G X κ) {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁)
    (h2 : θ₂ ≤ 1) (h12 : θ₁ ≤ θ₂)
    (hD : ∀ θ ∈ Set.Icc θ₁ θ₂, ψ₂ ν θ * pgf id ν θ - κ * ψ₁ ν θ ^ 2 ≠ 0) {ε T : ℝ} (hε : 0 < ε)
    (hT : 0 ≤ T) :
    ∀ᶠ j in atTop, ∀ t ∈ Set.Icc 0 T, epiMean (d j) β γ s₀ t (fun p x =>
      if s₀ * pgf id ν θ₁ * size j ≤ susTotal x ∧ susTotal x ≤ s₀ * pgf id ν θ₂ * size j + 1 then
        pairCount p x 1 else 0) ≤ ε * size j := by
  classical
  obtain ⟨B, hB0, hB⟩ := exists_sq_bound hdeg
  obtain ⟨K, δ, hδ, j₀, hj⟩ :=
    exists_pairCount_small (κ := κ) h hmean hdeg hs₀ h1 h2 h12 hD (half_pos hε)
  have t1 := (tendsto_nearTypical h hmean hdeg hSIR hβ hγ hs₀ T K hδ).add
    (hex 1 (by simp) T hT δ hδ)
  rw [add_zero] at t1
  have t2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t1
  rw [ENNReal.toReal_zero] at t2
  filter_upwards [eventually_ge_atTop j₀,
    t2.eventually_lt_const (show (0 : ℝ) < ε / 2 / B by positivity)] with j hjj hq t ht
  have hN := size_pos hdeg j
  have := nonempty_matching (hSIR j)
  rw [Function.comp_apply] at hq
  set q := _root_.id (P {ω | ∃ t ∈ Set.Icc 0 T, ¬ NearTypical (d j) s₀ K δ (G j ω) (X j t ω)} +
    P {ω | ∃ t ∈ Set.Icc 0 T, δ ≤ |((triples (size j) (d j) (G j ω) (X j t ω) 1 0 1 : ℝ) -
        closureTerm κ (count 0 (X j t ω))
          (pairs (size j) (d j) (G j ω) (X j t ω) 1 0)
          (pairs (size j) (d j) (G j ω) (X j t ω) 0 1)) / size j - 0|}) with hqdef
  have hq' : q.toReal < ε / 2 / B := hq
  let bad : Matching (d j) → (Fin (size j) → Fin 3) → Prop := fun p x =>
    ¬ NearTypical (d j) s₀ K δ p x ∨ δ ≤ |residual (d j) κ p x 1|
  have hbad : epiMean (d j) β γ s₀ t (fun p x => if bad p x then 1 else 0) ≤ q.toReal := by
    rw [epiMean_ind (hSIR j) ht.1 bad]
    refine ENNReal.toReal_mono ?_ ?_
    · exact (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_lt_top _ _⟩).ne
    · refine (measure_mono ?_).trans (measure_union_le _ _)
      rintro ω (hω | hω)
      · exact Or.inl ⟨t, ht, hω⟩
      · refine Or.inr ⟨t, ht, ?_⟩
        rw [sub_zero]
        exact hω
  have hpt (p : Matching (d j)) (x : Fin (size j) → Fin 3) :
      (if s₀ * pgf id ν θ₁ * size j ≤ susTotal x ∧
        susTotal x ≤ s₀ * pgf id ν θ₂ * size j + 1 then pairCount p x 1 else 0) ≤
      ε / 2 * size j + B * size j * if bad p x then 1 else 0 := by
    have a1 : pairCount p x 1 ≤ B * size j := by
      refine (pairCount_le p x 1).trans (le_trans (sum_le_sum fun v _ => ?_) (hB j))
      split_ifs
      · exact nat_le_sq _
      · positivity
    have a2 : 0 ≤ ε / 2 * size j := by positivity
    have a3 : 0 ≤ B * size j := by positivity
    by_cases hb : bad p x
    · rw [ite_eq_left hb, mul_one]
      split_ifs <;> linarith
    · rw [ite_eq_right hb, mul_zero, add_zero]
      obtain ⟨b1, b2⟩ := not_or.1 hb
      split_ifs with hw
      · exact (hj j hjj p x (not_not.1 b1) (not_le.1 b2) hw.1 hw.2).le
      · exact a2
  refine (epiMean_mono hβ.le hγ.le hs₀ ht.1 hpt).trans ?_
  rw [epiMean_affine hβ.le hγ.le]
  have h3 : B * size j * epiMean (d j) β γ s₀ t (fun p x => if bad p x then 1 else 0) ≤
      B * size j * (ε / 2 / B) :=
    mul_le_mul_of_nonneg_left (hbad.trans hq'.le) (by positivity)
  have h4 : B * size j * (ε / 2 / B) = ε / 2 * size j := by field_simp
  linarith

/-- On a short time interval a positive fraction of the vertices is infected on average. -/
private lemma mean_susTotal_decrease (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hmean : 0 < ψ₁ ν 1) (hdeg : DegreeApproximation ν size d)
    (hne : ∀ j, Nonempty (Matching (d j))) (hβ : 0 < β) (hγ : 0 < γ) (hs₀ : 0 < s₀ ∧ s₀ < 1) :
    ∃ T c : ℝ, 0 < T ∧ 0 < c ∧ ∀ᶠ j in atTop,
      epiMean (d j) β γ s₀ T (fun _ x => susTotal x) ≤ (s₀ - c) * size j := by
  obtain ⟨B, hB0, hB⟩ := exists_sq_bound hdeg
  have hs1 : 0 < s₀ * (1 - s₀) := mul_pos hs₀.1 (sub_pos.2 hs₀.2)
  set c₁ := s₀ * (1 - s₀) * ψ₁ ν 1 / 4 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set T := c₁ / (2 * ((β + γ) * B)) with hTdef
  have hT : 0 < T := by positivity
  refine ⟨T, β * c₁ * T, hT, by positivity, ?_⟩
  have t1 := (tendsto_halfEdges h hdeg).sub (tendsto_defectMean h hmean hdeg hne)
  rw [sub_zero] at t1
  filter_upwards [t1.eventually_const_lt (half_lt_self hmean)] with j hj
  have hN := size_pos hdeg j
  have := hne j
  rw [← sub_div, lt_div_iff₀ hN] at hj
  have h1 := epiMean_drift (e := d j) (β := β) (γ := γ) (s₀ := s₀)
    (fun x => 0 + (-1) * susTotal x) (r := -(β * (c₁ * size j))) hT.le fun t ht => by
      have e1 : (fun (p : Matching (d j)) (x : Fin (size j) → Fin 3) =>
          ∑ z, sirRateMatrix (mult p) β γ x z * (0 + (-1) * susTotal z)) =
          fun p x => 0 + β * pairCount p x 1 := by
        ext p x
        simp only [zero_add, neg_mul, one_mul, mul_neg, sum_neg_distrib, sum_rate_susTotal, neg_neg]
      rw [e1, epiMean_affine hβ.le hγ.le, zero_add, neg_neg]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (mean_pairCount_ge hβ.le hγ.le hs₀ ht.1)) hβ.le
      have a1 : s₀ * (1 - s₀) * (ψ₁ ν 1 / 2 * size j) ≤
          s₀ * (1 - s₀) * (∑ v, (d j v : ℝ) - defectMean (d j)) :=
        mul_le_mul_of_nonneg_left hj.le hs1.le
      have a2 : (β + γ) * (∑ v, (d j v : ℝ) ^ 2) * t ≤ (β + γ) * (B * size j) * T :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB j) (by positivity)) ht.2 ht.1 (by positivity)
      have a3 : 2 * ((β + γ) * (B * size j) * T) = c₁ * size j := by
        rw [hTdef]; field_simp
      have a4 : s₀ * (1 - s₀) * (ψ₁ ν 1 / 2 * size j) = 2 * (c₁ * size j) := by
        rw [hc₁]; ring
      linarith
  rw [epiMean_affine hβ.le hγ.le, epiMean_affine hβ.le hγ.le, epiMean_zero,
    stateMean_susTotal] at h1
  linarith

private lemma clampS_le {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (x : Fin N → Fin 3) : clampS a b x ≤ a + (b - a) / b * susTotal x := by
  have h1 := susTotal_nonneg x
  have h2 : 0 ≤ (b - a) / b := div_nonneg (sub_nonneg.2 hab) hb.le
  refine max_le (by nlinarith [mul_nonneg h2 h1]) ?_
  have h3 : a + (b - a) / b * b = b := by field_simp; ring
  rcases le_total (susTotal x) b with h4 | h4
  · rw [min_eq_left h4]
    have h5 : (b - a) / b = 1 - a / b := by field_simp
    rw [h5]
    have h6 : a / b * susTotal x ≤ a / b * b := mul_le_mul_of_nonneg_left h4 (div_nonneg ha hb.le)
    have h7 : a / b * b = a := by field_simp
    linarith
  · rw [min_eq_right h4]
    linarith [mul_le_mul_of_nonneg_left h4 h2]

private lemma stateMean_clampS_ge {N : ℕ} (hs₀ : 0 < s₀ ∧ s₀ < 1) {a b : ℝ} (hb : b < s₀ * N) :
    b - N / (s₀ * N - b) ≤ stateMean (N := N) s₀ (clampS a b) := by
  have hg : 0 < s₀ * N - b := sub_pos.2 hb
  have h1 (x : Fin N → Fin 3) : b + (-(1 / (s₀ * N - b))) *
      (∑ v ∈ (univ : Finset (Fin N)), ((if x v = 0 then 1 else 0) - s₀)) ^ 2 ≤ clampS a b x := by
    have h2 : ∑ v ∈ (univ : Finset (Fin N)), ((if x v = 0 then (1 : ℝ) else 0) - s₀) =
        susTotal x - s₀ * N := by
      rw [sum_sub_distrib, susTotal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_comm s₀]
    rw [h2]
    refine le_trans ?_ (le_max_right a _)
    have h3 : 0 ≤ 1 / (s₀ * N - b) * (susTotal x - s₀ * N) ^ 2 := by positivity
    refine le_min ?_ (by linarith)
    rcases le_total b (susTotal x) with h4 | h4
    · linarith
    · have h5 : s₀ * N - susTotal x ≤ 1 / (s₀ * N - b) * (susTotal x - s₀ * N) ^ 2 := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hg]
        nlinarith
      linarith
  refine le_trans ?_ (stateMean_mono hs₀ h1)
  rw [stateMean_affine]
  have h6 := stateMean_count_sq hs₀ (univ : Finset (Fin N))
  rw [card_univ, Fintype.card_fin] at h6
  have h7 := mul_le_mul_of_nonneg_left h6 (one_div_nonneg.2 hg.le)
  have h8 : 1 / (s₀ * N - b) * (N : ℝ) = N / (s₀ * N - b) := by ring
  linarith

private lemma identity_of_exactClosure (h : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν)
    (hmean : 0 < ψ₁ ν 1) (hdeg : DegreeApproximation ν size d)
    (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) β γ s₀) (hβ : 0 < β) (hγ : 0 < γ)
    (hs₀ : 0 < s₀ ∧ s₀ < 1) (hex : ExactClosure Ω P size d G X κ) : DegreeIdentity ν κ := by
  have hne := fun j => nonempty_matching (hSIR j)
  obtain ⟨T, c, hT, hc, hdec⟩ := mean_susTotal_decrease h hmean hdeg hne hβ hγ hs₀
  have hone : pgf id ν 1 = 1 := by
    rw [pgf_eq ν ⟨zero_le_one, le_rfl⟩]
    simpa using (hasSum_real_singleton ν).tsum_eq
  obtain ⟨a₀, ha0, ha1, ha⟩ : ∃ a₀ : ℝ, 0 ≤ a₀ ∧ a₀ < 1 ∧
      ∀ u ∈ Set.Ioo a₀ 1, s₀ - c < s₀ * pgf id ν u := by
    have h1 : Tendsto (fun u => s₀ * pgf id ν u) (𝓝[Set.Icc 0 1] 1) (𝓝 s₀) := by
      have := ((continuousOn_pgf h) 1 ⟨zero_le_one, le_rfl⟩).tendsto.const_mul s₀
      rwa [hone, mul_one] at this
    have h2 := h1.eventually_const_lt (sub_lt_self s₀ hc)
    obtain ⟨r, hr, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    refine ⟨max 0 (1 - r), le_max_left _ _, max_lt one_pos (by linarith), fun u hu => ?_⟩
    have h4 := (le_max_left _ _).trans_lt hu.1
    have h5 := (le_max_right _ _).trans_lt hu.1
    refine h3 ⟨?_, h4.le, hu.2.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.2]
  refine identity_of_interval h ha0 ha1 fun u hu => ?_
  by_contra hne0
  have hu0 : 0 < u := ha0.trans_lt hu.1
  obtain ⟨θ₁, θ₂, h1, h12, h2, hD⟩ : ∃ θ₁ θ₂ : ℝ, a₀ < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < 1 ∧
      ∀ θ ∈ Set.Icc θ₁ θ₂, ψ₂ ν θ * pgf id ν θ - κ * ψ₁ ν θ ^ 2 ≠ 0 := by
    have hcont : ContinuousOn (fun θ => ψ₂ ν θ * pgf id ν θ - κ * ψ₁ ν θ ^ 2) (Set.Icc 0 1) :=
      ((continuousOn_psi_two h).mul (continuousOn_pgf h)).sub
        (continuousOn_const.mul ((continuousOn_psi_one h).pow 2))
    have h3 := (hcont.continuousAt (Icc_mem_nhds hu0 hu.2)).eventually_ne (sub_ne_zero.2 hne0)
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhds_iff.1 h3
    set w := min r (min (u - a₀) (1 - u)) / 2 with hw
    have hw0 : 0 < w := by
      have : 0 < min r (min (u - a₀) (1 - u)) :=
        lt_min hr (lt_min (sub_pos.2 hu.1) (sub_pos.2 hu.2))
      positivity
    have w1 : 2 * w ≤ r := by rw [hw]; linarith [min_le_left r (min (u - a₀) (1 - u))]
    have w2 : 2 * w ≤ u - a₀ := by
      rw [hw]
      linarith [(min_le_right r (min (u - a₀) (1 - u))).trans (min_le_left _ _)]
    have w3 : 2 * w ≤ 1 - u := by
      rw [hw]
      linarith [(min_le_right r (min (u - a₀) (1 - u))).trans (min_le_right _ _)]
    refine ⟨u - w, u + w, by linarith, by linarith, by linarith, fun θ hθ => h4 ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]
  have hθ₁ : 0 < θ₁ := ha0.trans_lt h1
  have hsm := strictMonoOn_pgf h hmean
  set A := s₀ * pgf id ν θ₁ with hA
  set E := s₀ * pgf id ν θ₂ with hE
  have hA0 : 0 < A := mul_pos hs₀.1 (pgf_pos h hmean hθ₁ (h12.trans h2).le)
  have hAE : A < E := mul_lt_mul_of_pos_left
    (hsm ⟨hθ₁.le, (h12.trans h2).le⟩ ⟨(hθ₁.trans h12).le, h2.le⟩ h12) hs₀.1
  have hEs : E < s₀ := by
    have := mul_lt_mul_of_pos_left
      (hsm ⟨(hθ₁.trans h12).le, h2.le⟩ ⟨zero_le_one, le_rfl⟩ h2) hs₀.1
    rwa [hone, mul_one] at this
  have hE0 : 0 < E := hA0.trans hAE
  have hEc : s₀ - c < E := ha θ₂ ⟨h1.trans h12, h2⟩
  set g := (E - A) / E * (E - (s₀ - c)) with hg
  have hg0 : 0 < g := mul_pos (div_pos (sub_pos.2 hAE) hE0) (sub_pos.2 hEc)
  have hε : 0 < g / (4 * β * T) := by positivity
  have hwin := mean_window_small h hmean hdeg hSIR hβ hγ hs₀ hex hθ₁ h2.le h12.le hD hε hT.le
  obtain ⟨j, hj1, hj2, hj3⟩ := (hdec.and (hwin.and
    ((tendsto_size_cast hdeg).eventually_gt_atTop (1 / (s₀ - E) / (g / 2))))).exists
  have hN := size_pos hdeg j
  have := hne j
  rw [div_lt_iff₀ (half_pos hg0)] at hj3
  have h3 := epiMean_drift (e := d j) (β := β) (γ := γ) (s₀ := s₀)
    (clampS (A * size j) (E * size j)) (r := β * (g / (4 * β * T) * size j)) hT.le fun t ht => by
      refine le_trans ?_ (epiMean_mono hβ.le hγ.le hs₀ ht.1 fun p x =>
        (le_of_eq (zero_add _)).trans (sum_rate_clamp p hβ.le γ (A * size j) (E * size j) x))
      rw [epiMean_affine hβ.le hγ.le, zero_add, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hj2 t ht) hβ.le)
  rw [epiMean_zero] at h3
  have h4 := stateMean_clampS_ge (N := size j) hs₀ (a := A * size j) (b := E * size j)
    (mul_lt_mul_of_pos_right hEs hN)
  have h5 : (size j : ℝ) / (s₀ * size j - E * size j) = 1 / (s₀ - E) := by
    have := (sub_pos.2 hEs).ne'
    rw [← sub_mul]
    field_simp
  have h6 : epiMean (d j) β γ s₀ T (fun _ x => clampS (A * size j) (E * size j) x) ≤
      A * size j + (E - A) / E * ((s₀ - c) * size j) := by
    refine (epiMean_mono hβ.le hγ.le hs₀ hT.le fun _ x => clampS_le (by positivity)
      (mul_le_mul_of_nonneg_right hAE.le hN.le) (by positivity) x).trans ?_
    rw [epiMean_affine hβ.le hγ.le]
    have h7 : (E * size j - A * size j) / (E * size j) = (E - A) / E := by field_simp
    rw [h7]
    linarith [mul_le_mul_of_nonneg_left hj1 (div_pos (sub_pos.2 hAE) hE0).le]
  have h8 : β * (g / (4 * β * T) * size j) * T = g / 4 * size j := by field_simp
  have h9 : E * size j - (A * size j + (E - A) / E * ((s₀ - c) * size j)) = g * size j := by
    rw [hg]; field_simp; ring
  rw [h5] at h4
  rw [h8] at h3
  have h10 : 0 < g * size j := by positivity
  linarith

private lemma triples_eq_zero {N : ℕ} {e : Fin N → ℕ} (he : ∀ v, e v ≤ 1) (p : Matching e)
    (x : Fin N → Fin 3) (A : Fin 3) : triples N e p x A 0 1 = 0 := by
  have h1 : tripleCount p x A = 0 := by
    refine sum_eq_zero fun h₁ _ => sum_eq_zero fun h₂ _ => ite_eq_right fun h2 => ?_
    obtain ⟨v, a⟩ := h₁
    obtain ⟨w, b⟩ := h₂
    obtain ⟨h3, h4⟩ := h2
    obtain rfl : v = w := h4
    refine absurd ?_ h3
    have h5 := he v
    have h6 := a.2
    have h7 := b.2
    rw [show a = b from Fin.ext (by omega)]
  have h2 := (triples_le_tripleCount p x A).1
  rw [h1] at h2
  have h3 : (triples N e p x A 0 1 : ℝ) ≤ 0 := by linarith
  exact_mod_cast le_antisymm h3 (Nat.cast_nonneg _)

end Converse

/-- **Exactness of pairwise closure on configuration-model networks.** Uniformly paired
degree sequences converge in law and second moment to the probability degree law `ν`.
Initially, vertices are independently susceptible with probability `s₀ ∈ (0,1)` and otherwise
infectious. Positive mean degree and transmission exclude trivial epidemics; recovery has rate
`γ > 0`. These initialization and moment conditions make the configuration-model limit precise.
Assume either `ψ(0)>0`, `ψ'(0)>0` and finite second moment, or `ψ(u)=u^n` with `n>0`.
PGF derivatives are within `[0,1]`; integrability expresses actual moment finiteness.

For `κ ≥ 0`, both ordered-triple closure residuals divided by the number of vertices converge
uniformly in probability on every finite time interval exactly when `ν` is Poisson-type with
coefficient `κ`.
The coefficients are `(n-1)/n` for binomial (including regular), `1` for Poisson, and `(r+1)/r`
for negative binomial. Negative-binomial `p` is the failure probability. Degrees at most one
give identically zero connected triples, including the Bernoulli endpoint `κ=0`.
In the exact case the closed pairwise, edge-based, Volz, and dynamical-survival-analysis
systems agree. DSA uses the degree-dependent coefficient `ψ''(xθ)/ψ'(xθ)^2` from Eqs. (8)–(9),
with initial conditions and pair-density scaling adapted to independent susceptible seeding.
The edge-based correspondence matches susceptible, susceptible–susceptible,
susceptible–infectious and infectious densities. No unproved prerequisite characterization
is assumed.

Source: I. Z. Kiss, E. Kenah and G. A. Rempała, "Necessary and sufficient conditions for exact
closures of epidemic equations on configuration model networks", Journal of Mathematical Biology
(2023), Eqs. (4), (8)–(17), (24), Table 2, Theorem 2 and Lemma 1,
https://doi.org/10.1007/s00285-023-01967-9. The source's positive-coefficient family is extended
by its degree-at-most-one case. -/
public theorem pairwiseClosure_exactness
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (size : ℕ → ℕ) (d : (j : ℕ) → Fin (size j) → ℕ)
    (G : (j : ℕ) → Ω → Matching (d j))
    (X : (j : ℕ) → ℝ → Ω → Fin (size j) → Fin 3)
    (β γ s₀ κ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (hs₀ : 0 < s₀ ∧ s₀ < 1)
    (hκ : 0 ≤ κ) (hmean : 0 < ψ₁ ν 1)
    (hdegree : DegreeApproximation ν size d)
    (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) β γ s₀)
    (hpgf :
      (0 < pgf id ν 0 ∧ 0 < ψ₁ ν 0 ∧ Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) ∨
      (∃ n : ℕ, 0 < n ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, pgf id ν u = u ^ n)) :
    (ExactClosure Ω P size d G X κ ↔ ∃ α : ℝ, 0 < α ∧ PoissonType ν α κ) ∧
    (∀ (n : ℕ) (p : unitInterval), 0 < n → 0 < (p : ℝ) → ν = binomial n p →
      (ExactClosure Ω P size d G X κ ↔ κ = ((n : ℝ) - 1) / n)) ∧
    (∀ n : ℕ, 0 < n → ν = Measure.dirac n →
      (ExactClosure Ω P size d G X κ ↔ κ = ((n : ℝ) - 1) / n)) ∧
    (∀ (rate : NNReal), 0 < rate → ν = poissonMeasure rate →
      (ExactClosure Ω P size d G X κ ↔ κ = 1)) ∧
    (∀ r p : ℝ, 0 < r → 0 < p → p < 1 →
      ν = negBinomialMeasure r (r * p / (1 - p)) →
      (ExactClosure Ω P size d G X κ ↔ κ = (r + 1) / r)) ∧
    (∀ p : unitInterval, 0 < (p : ℝ) → ν = binomial 1 p →
      ExactClosure Ω P size d G X 0) ∧
    (∀ j, (∀ v, d j v ≤ 1) → ∀ ω t A,
      triples (size j) (d j) (G j ω) (X j t ω) A 0 1 = 0 ∧
      closureTerm 0 (count 0 (X j t ω))
        (pairs (size j) (d j) (G j ω) (X j t ω) A 0)
        (pairs (size j) (d j) (G j ω) (X j t ω) 0 1) = 0) ∧
    (ExactClosure Ω P size d G X κ → EquivalentSystems ν κ β γ s₀) := by
  have hsq : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν := by
    rcases hpgf with h | ⟨n, -, h⟩
    · exact h.2.2
    · rw [eq_dirac_of_pgf_eq_pow h]
      exact integrable_dirac eNorm_lt_top
  have key (κ' : ℝ) (hκ' : 0 ≤ κ') : ExactClosure Ω P size d G X κ' ↔ DegreeIdentity ν κ' :=
    ⟨identity_of_exactClosure hsq hmean hdegree hSIR hβ hγ hs₀,
      exactClosure_of_identity hsq hmean hdegree hSIR hβ hγ hs₀ hκ'⟩
  refine ⟨(key κ hκ).trans ⟨fun hid => ?_, fun ⟨_, _, hP⟩ => identity_of_poissonType hsq hmean hP⟩,
    ?_, ?_, ?_, ?_, ?_, fun j hd ω t A => ⟨triples_eq_zero hd _ _ _, ?_⟩,
    fun hex => equivalentSystems_of_identity hsq hmean ((key κ hκ).1 hex) hβ hγ hs₀⟩
  · rcases hpgf with h | ⟨n, hn, h⟩
    · exact ⟨ψ₁ ν 1, hmean, poissonType_of_identity hsq hmean h.1 hid⟩
    · have hν := eq_dirac_of_pgf_eq_pow h
      rw [hν] at hid ⊢
      rw [(identity_dirac_iff hn).1 hid]
      exact ⟨n, Nat.cast_pos.2 hn, poissonType_dirac hn⟩
  · intro n p hn hp hν
    rw [key κ hκ, hν]
    exact identity_binomial_iff hn hp
  · intro n hn hν
    rw [key κ hκ, hν]
    exact identity_dirac_iff hn
  · intro rate hr hν
    rw [key κ hκ, hν]
    exact identity_poisson_iff hr
  · intro r p hr hp hp1 hν
    rw [key κ hκ, hν]
    exact identity_negBinomial_iff hr hp hp1
  · intro p hp hν
    rw [key 0 le_rfl, hν]
    exact (identity_binomial_iff one_pos hp).2 (by norm_num)
  · rw [closureTerm_eq, zero_mul, zero_mul, zero_div]

end WantedExt.Biology.PairwiseClosureExactnessWanted
