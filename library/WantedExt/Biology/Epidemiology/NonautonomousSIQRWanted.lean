/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Permanence and extinction thresholds of the nonautonomous SIQR model

A SIQR model whose recruitment, mortality, recovery, quarantine, disease-death and release rates
are functions of time satisfying `RateConditions` (continuous, bounded and nonnegative, with the
averages of mortality and recruitment eventually bounded away from zero), with a general incidence
`φ` of all four compartments satisfying `IncidenceHypotheses`. Threshold numbers built from time
averages of the per-infective incidence along a solution of the disease-free total-population
equation replace the basic reproduction number and decide permanence or extinction of the
infectives.

Three conditions are added to those of the source, because the statements fail without them.
Solutions of the model are nonnegative on `[0, ∞)`, since the hypotheses say nothing about `φ` at
negative states. The bound `K` serves the disease-free total population as well, since the
thresholds read `φ` there. Near zero infectives the per-infective incidence is controlled
uniformly in time (`IncidenceHypotheses.lower_uniform`, and one more hypothesis in the
asymptotically autonomous case), since the thresholds only see the limit at each fixed time.

## Source

C. M. Silva, "A nonautonomous epidemic model with general incidence and isolation",
*Mathematical Methods in the Applied Sciences* 37(13) (2014), 1974–1991,
doi:10.1002/mma.2950; read in arXiv:1205.5740v3 (the version whose incidence formulas the page
follows; v1 states different hypotheses, among them `inf d > 0`), Section 2 (the model, the
hypotheses (H1)–(H4) and Propositions 1–2), Lemma 1, and Theorems 1, 2, 4 and 5. The published
version was not compared.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace WantedExt.Biology.Epidemiology.NonautonomousSIQRWanted

/-- A solution of the nonautonomous SIQR model with general incidence `φ` on `[0, ∞)`:

`S' = Λ - φ(t, S, R, Q, I) - d S`,
`I' = φ(t, S, R, Q, I) - (γ + σ + d + α₁) I`,
`Q' = σ I - (d + α₂ + ε) Q`,
`R' = γ I + ε Q - d R`,

with recruitment `Λ`, natural mortality `d`, recovery `γ`, removal to quarantine `σ`, disease
deaths `α₁` of infectives and `α₂` of the quarantined, and release `ε` from quarantine. The
derivatives are taken within `[0, ∞)`, so they are two-sided at positive times. The four
compartments are nonnegative at every time. -/
structure IsSolution (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (S I Q R : ℝ → ℝ) : Prop where
  hS : ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt S (Λ t - φ t (S t) (R t) (Q t) (I t) - d t * S t) (Ici 0) t
  hI : ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt I (φ t (S t) (R t) (Q t) (I t) - (γ t + σ t + d t + α₁ t) * I t) (Ici 0) t
  hQ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Q (σ t * I t - (d t + α₂ t + ε t) * Q t) (Ici 0) t
  hR : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt R (γ t * I t + ε t * Q t - d t * R t) (Ici 0) t
  nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ Q t ∧ 0 ≤ R t

/-- The right-hand side of the model at time `t`, on states `(S, I, Q, R)`. -/
noncomputable def rhs (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (Λ t - φ t z.1 z.2.2.2 z.2.2.1 z.2.1 - d t * z.1,
    φ t z.1 z.2.2.2 z.2.2.1 z.2.1 - (γ t + σ t + d t + α₁ t) * z.2.1,
    σ t * z.2.1 - (d t + α₂ t + ε t) * z.2.2.1,
    γ t * z.2.1 + ε t * z.2.2.1 - d t * z.2.2.2)

/-- The right-hand side of an autonomous model with constant rates and incidence `φ₀`. -/
noncomputable def rhsConst (cΛ cd cγ cσ cα₁ cα₂ cε : ℝ) (φ₀ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (cΛ - φ₀ z.1 z.2.2.2 z.2.2.1 z.2.1 - cd * z.1,
    φ₀ z.1 z.2.2.2 z.2.2.1 z.2.1 - (cγ + cσ + cd + cα₁) * z.2.1,
    cσ * z.2.1 - (cd + cα₂ + cε) * z.2.2.1,
    cγ * z.2.1 + cε * z.2.2.1 - cd * z.2.2.2)

/-- The rates are continuous, bounded and nonnegative on `[0, ∞)`, and the averages of `d` and
`Λ` over windows of some fixed lengths are eventually bounded away from zero. -/
structure RateConditions (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) : Prop where
  continuous : ∀ f ∈ [Λ, d, γ, σ, α₁, α₂, ε], ContinuousOn f (Ici 0)
  bounded : ∀ f ∈ [Λ, d, γ, σ, α₁, α₂, ε], Bornology.IsBounded (f '' Ici 0)
  nonneg : ∀ f ∈ [Λ, d, γ, σ, α₁, α₂, ε], ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t
  death : ∃ ω > 0, 0 < liminf (fun t => ∫ s in t..(t + ω), d s) atTop
  recruitment : ∃ ω > 0, 0 < liminf (fun t => ∫ s in t..(t + ω), Λ s) atTop

/-- The total-population equation `x' = Λ(t) - d(t) x` of the model without disease, with the
derivative taken within `[0, ∞)`. -/
def IsTotalSolution (Λ d : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (Λ t - d t * x t) (Ici 0) t

/-- Every solution of the total-population equation with nonnegative initial value is at most `K`
from some time on. The total population of a solution of the model lies below the solution of that
equation with the same initial value, so it is eventually at most `K` too: the solution stays in
`Δ_{0,K}`. Proposition 1(iii) of the source gives a bound for the model. -/
def TotalEventuallyBounded (Λ d : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ x : ℝ → ℝ, IsTotalSolution Λ d x → 0 ≤ x 0 → ∀ᶠ t in atTop, x t ≤ K

/-- The region `Δ_{θ,K} = {θ ≤ S ≤ K, 0 ≤ R, Q, I ≤ K}` of the source, on which the incidence is
Lipschitz in the susceptibles, for states written `(S, R, Q, I)`. -/
def region (θ K : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {z | θ ≤ z.1 ∧ z.1 ≤ K ∧ 0 ≤ z.2.1 ∧ z.2.1 ≤ K ∧ 0 ≤ z.2.2.1 ∧ z.2.2.1 ≤ K ∧
    0 ≤ z.2.2.2 ∧ z.2.2.2 ≤ K}

/-- The incidence hypotheses (H1)–(H4) of the source (Section 2 of arXiv:1205.5740v3), for a
continuous nonnegative incidence on nonnegative states, with the bound `K` of
`TotalEventuallyBounded`, together with the added condition `lower_uniform`. -/
structure IncidenceHypotheses (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (K : ℝ) : Prop where
  continuous : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => φ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  nonneg : ∀ t ∈ Ici (0 : ℝ), ∀ S R Q I, 0 ≤ S → 0 ≤ R → 0 ≤ Q → 0 ≤ I → 0 ≤ φ t S R Q I
  /-- (H1) `S ↦ φ(t, S, R, Q, I)` is nondecreasing on the nonnegative susceptibles. -/
  h1mono : ∀ t ∈ Ici (0 : ℝ), ∀ R Q I, 0 ≤ R → 0 ≤ Q → 0 ≤ I →
    ∀ S₁ S₂, 0 ≤ S₁ → S₁ ≤ S₂ → φ t S₁ R Q I ≤ φ t S₂ R Q I
  /-- (H1) `φ(t, 0, R, Q, I) = 0`. -/
  h1zero : ∀ t ∈ Ici (0 : ℝ), ∀ R Q I, 0 ≤ R → 0 ≤ Q → 0 ≤ I → φ t 0 R Q I = 0
  /-- (H2) on `Δ_{θ,K}`, `φ` is Lipschitz in `S` with a constant times `I`. -/
  h2 : ∀ θ > 0, ∃ C, ∀ t ∈ Ici (0 : ℝ), ∀ S₁ S₂ R Q I, (S₁, R, Q, I) ∈ region θ K →
    (S₂, R, Q, I) ∈ region θ K → |φ t S₁ R Q I - φ t S₂ R Q I| ≤ C * |S₁ - S₂| * I
  /-- (H3) one bound `N` serves every `0 < δ ≤ K`. -/
  h3 : ∃ N > 0, ∀ δ ∈ Ioc (0 : ℝ) K, ∀ t ∈ Ici (0 : ℝ), ∀ S ∈ Icc (0 : ℝ) K, ∀ R Q I,
    R ∈ Ioo 0 δ → Q ∈ Ioo 0 δ → I ∈ Ioo 0 δ →
      (⨅ τ : Ioo (0 : ℝ) (3 * δ), φ t S 0 0 (τ : ℝ) / (τ : ℝ)) ≤ φ t S R Q I / I ∧
        φ t S R Q I / I < N
  /-- (H4) the per-infective incidence is at most the limit superior at zero, which is finite. -/
  h4 : ∀ t ∈ Ici (0 : ℝ), ∀ S ∈ Icc (0 : ℝ) K, ∀ R Q I, R ∈ Ioo 0 K → Q ∈ Ioo 0 K →
    I ∈ Ioo 0 K → φ t S R Q I / I ≤ limsup (fun δ => φ t S 0 0 δ / δ) (𝓝[>] (0 : ℝ))
  h4finite : ∀ t ∈ Ici (0 : ℝ), ∀ S ∈ Icc (0 : ℝ) K,
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) fun δ => φ t S 0 0 δ / δ
  /-- Not in the source: as `δ ↓ 0`, the per-infective incidence falls below its limit inferior by
  at most a small amount, uniformly in time and in susceptibles bounded away from zero. For an
  incidence that does not depend on time this follows from (H2). -/
  lower_uniform : ∀ θ > 0, ∀ η > 0, ∃ δ₀ > 0, ∀ t ∈ Ici (0 : ℝ), ∀ S ∈ Icc θ K, ∀ δ ∈ Ioo 0 δ₀,
    liminf (fun τ => φ t S 0 0 τ / τ) (𝓝[>] (0 : ℝ)) - η ≤ φ t S 0 0 δ / δ

/-- `b_δ(t, x) = φ(t, x, 0, 0, δ)/δ - (γ(t) + σ(t) + d(t) + α₁(t))`. -/
noncomputable def bDelta (d γ σ α₁ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (δ t x : ℝ) : ℝ :=
  φ t x 0 0 δ / δ - (γ t + σ t + d t + α₁ t)

/-- `r_p(λ) = liminf_{t → ∞} ∫_t^{t+λ} liminf_{δ ↓ 0} b_δ(s, x(s)) ds`. -/
noncomputable def rP (d γ σ α₁ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (lam : ℝ) : ℝ :=
  liminf (fun t => ∫ s in t..(t + lam),
    liminf (fun δ => bDelta d γ σ α₁ φ δ s (x s)) (𝓝[>] (0 : ℝ))) atTop

/-- `r_e(λ) = limsup_{t → ∞} ∫_t^{t+λ} limsup_{δ ↓ 0} b_δ(s, x(s)) ds`. -/
noncomputable def rE (d γ σ α₁ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (lam : ℝ) : ℝ :=
  limsup (fun t => ∫ s in t..(t + lam),
    limsup (fun δ => bDelta d γ σ α₁ φ δ s (x s)) (𝓝[>] (0 : ℝ))) atTop

/-- The infectives are permanent: two bounds `0 < m₁ < m₂`, the same for every solution with
positive initial data, trap `I` between them in the limit. -/
def Permanent (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ < m₂ ∧ ∀ S I Q R : ℝ → ℝ,
    IsSolution Λ d γ σ α₁ α₂ ε φ S I Q R → 0 < S 0 → 0 < I 0 → 0 < Q 0 → 0 < R 0 →
      m₁ < liminf I atTop ∧ limsup I atTop < m₂

/-- The infectives go extinct: `I(t) → 0` for every solution of the model. -/
def Extinct (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ S I Q R : ℝ → ℝ, IsSolution Λ d γ σ α₁ α₂ ε φ S I Q R → Tendsto I atTop (𝓝 0)

/-- Every comparison path `(x, 0, 0, 0)` with `IsTotalSolution Λ d x` and `x(0) > 0` attracts every
solution of the model. -/
def DiseaseFreeGloballyAttractive (Λ d γ σ α₁ α₂ ε : ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ → ℝ, IsTotalSolution Λ d x → 0 < x 0 →
    ∀ S I Q R : ℝ → ℝ, IsSolution Λ d γ σ α₁ α₂ ε φ S I Q R →
      Tendsto (fun t => (S t - x t, I t, Q t, R t)) atTop (𝓝 (0, 0, 0, 0))

/-- The autonomous threshold built from a liminf (`R_p^AUT`) or a limsup (`R_e^AUT`). -/
noncomputable def autThreshold (cΛ cd cγ cσ cα₁ : ℝ) (φ₀ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (L : (ℝ → ℝ) → Filter ℝ → ℝ) : ℝ :=
  L (fun δ => φ₀ (cΛ / cd) 0 0 δ / (δ * (cγ + cσ + cd + cα₁))) (𝓝[>] (0 : ℝ))

/-- **Permanence and extinction thresholds of the nonautonomous SIQR model** (Lemma 1(2) and
Theorem 1 of the source).

For rates satisfying `RateConditions`, a bound `K > 0` as in `TotalEventuallyBounded`, an
incidence satisfying `IncidenceHypotheses φ K`, any solution `x` of the total-population
equation with `x(0) > 0` and any `λ > 0`, put `R_p(λ) = exp (r_p(λ))` and
`R_e(λ) = exp (r_e(λ))`. Then the thresholds do not depend on the solution `x` chosen, and:

1. if `R_p(λ) > 1` for some `λ > 0`, the infectives are permanent;
2. if `R_e(λ) < 1` for some `λ > 0`, the infectives go extinct and every comparison path
   `(x, 0, 0, 0)` with `IsTotalSolution Λ d x` and `x(0) > 0` is globally attractive.

Source: C. M. Silva, "A nonautonomous epidemic model with general incidence and isolation",
*Mathematical Methods in the Applied Sciences* 37(13) (2014), 1974–1991, doi:10.1002/mma.2950;
read in arXiv:1205.5740v3, Lemma 1(2) and Theorem 1. -/
theorem_wanted nonautonomous_siqr_permanence_extinction
    (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hrates : RateConditions Λ d γ σ α₁ α₂ ε)
    (hbound : TotalEventuallyBounded Λ d K)
    (hφ : IncidenceHypotheses φ K) :
    (∀ x y : ℝ → ℝ, IsTotalSolution Λ d x → IsTotalSolution Λ d y → 0 < x 0 → 0 < y 0 →
        ∀ lam > 0, rP d γ σ α₁ φ x lam = rP d γ σ α₁ φ y lam ∧
          rE d γ σ α₁ φ x lam = rE d γ σ α₁ φ y lam) ∧
      ∀ x : ℝ → ℝ, IsTotalSolution Λ d x → 0 < x 0 →
        ((∃ lam > 0, 1 < Real.exp (rP d γ σ α₁ φ x lam)) → Permanent Λ d γ σ α₁ α₂ ε φ) ∧
          ((∃ lam > 0, Real.exp (rE d γ σ α₁ φ x lam) < 1) →
            Extinct Λ d γ σ α₁ α₂ ε φ ∧ DiseaseFreeGloballyAttractive Λ d γ σ α₁ α₂ ε φ)

/-- **The autonomous case** (Theorem 2 of the source, with the three incidences of its Theorems
6–7). Assume `RateConditions`, a bound `K > 0` as in `TotalEventuallyBounded` and
`IncidenceHypotheses φ K`. With constant rates and an incidence `φ(t, S, R, Q, I) = φ₀(S, R, Q,
I)`, the thresholds are `R_p^AUT = liminf_{δ ↓ 0} φ₀(Λ/d, 0, 0, δ) / (δ (γ + σ + d + α₁))` and
`R_e^AUT` with `limsup`: the infectives are permanent if `R_p^AUT > 1` and go extinct, with every
comparison path `(x, 0, 0, 0)` with `IsTotalSolution Λ d x` and `x(0) > 0` globally attractive, if
`R_e^AUT < 1`. For mass-action incidence `φ₀ = β S I` both thresholds equal
`β Λ / (d (γ + σ + d + α₁))`, and for standard incidence `β S I / (S + I + Q + R)` and
quarantine-adjusted incidence `β S I / (S + I + R)` both equal `β / (γ + σ + d + α₁)`.

Source: C. M. Silva, "A nonautonomous epidemic model with general incidence and isolation",
*Mathematical Methods in the Applied Sciences* 37(13) (2014), 1974–1991, doi:10.1002/mma.2950;
read in arXiv:1205.5740v3, Theorem 2, with Theorems 6 and 7 for the three incidences. -/
theorem_wanted nonautonomous_siqr_autonomous
    (cΛ cd cγ cσ cα₁ cα₂ cε : ℝ) (φ₀ : ℝ → ℝ → ℝ → ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hΛ : Λ = Function.const ℝ cΛ) (hd : d = Function.const ℝ cd)
    (hγ : γ = Function.const ℝ cγ) (hσ : σ = Function.const ℝ cσ)
    (hα₁ : α₁ = Function.const ℝ cα₁) (hα₂ : α₂ = Function.const ℝ cα₂)
    (hε : ε = Function.const ℝ cε) (hφ₀ : ∀ t S R Q I, φ t S R Q I = φ₀ S R Q I)
    (hrates : RateConditions Λ d γ σ α₁ α₂ ε)
    (hbound : TotalEventuallyBounded Λ d K)
    (hyp : IncidenceHypotheses φ K) :
    ((1 < autThreshold cΛ cd cγ cσ cα₁ φ₀ liminf → Permanent Λ d γ σ α₁ α₂ ε φ) ∧
        (autThreshold cΛ cd cγ cσ cα₁ φ₀ limsup < 1 →
          Extinct Λ d γ σ α₁ α₂ ε φ ∧ DiseaseFreeGloballyAttractive Λ d γ σ α₁ α₂ ε φ)) ∧
      (∀ β : ℝ, (∀ S R Q I, 0 ≤ S → 0 ≤ R → 0 ≤ Q → 0 ≤ I → φ₀ S R Q I = β * S * I) →
          autThreshold cΛ cd cγ cσ cα₁ φ₀ liminf = β * cΛ / (cd * (cγ + cσ + cd + cα₁)) ∧
            autThreshold cΛ cd cγ cσ cα₁ φ₀ limsup = β * cΛ / (cd * (cγ + cσ + cd + cα₁))) ∧
      (∀ β : ℝ,
        ((∀ S R Q I, 0 ≤ S → 0 ≤ R → 0 ≤ Q → 0 ≤ I →
            φ₀ S R Q I = β * S * I / (S + I + Q + R)) ∨
          (∀ S R Q I, 0 ≤ S → 0 ≤ R → 0 ≤ Q → 0 ≤ I → φ₀ S R Q I = β * S * I / (S + I + R))) →
          autThreshold cΛ cd cγ cσ cα₁ φ₀ liminf = β / (cγ + cσ + cd + cα₁) ∧
            autThreshold cΛ cd cγ cσ cα₁ φ₀ limsup = β / (cγ + cσ + cd + cα₁))

/-- **The asymptotically autonomous case** (Theorem 4 of the source). Assume `RateConditions`, a
bound `K > 0` as in `TotalEventuallyBounded` and `IncidenceHypotheses φ K`. If the rates converge
to constants and `φ(t, S, R, Q, I) → φ₀(S, R, Q, I)` for every state, with `φ₀` continuous, the
right-hand sides converging uniformly on every compact subset of `[0, ∞)⁴` and `rhs t` and
`rhsConst` locally Lipschitz in the state, then the autonomous thresholds of the limit system
decide permanence and extinction. The hypothesis `hzero`, which is not in the source, asks that
the per-infective incidence at the limit state `S = Λ/d` settles as `δ ↓ 0` uniformly in time;
convergence on compact sets does not control the quotient by `δ` there.

Source: C. M. Silva, "A nonautonomous epidemic model with general incidence and isolation",
*Mathematical Methods in the Applied Sciences* 37(13) (2014), 1974–1991, doi:10.1002/mma.2950;
read in arXiv:1205.5740v3, Theorem 4. -/
theorem_wanted nonautonomous_siqr_asymptotically_autonomous
    (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (cΛ cd cγ cσ cα₁ cα₂ cε : ℝ) (φ₀ : ℝ → ℝ → ℝ → ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hrates : RateConditions Λ d γ σ α₁ α₂ ε)
    (hbound : TotalEventuallyBounded Λ d K)
    (hyp : IncidenceHypotheses φ K)
    (hΛ : Tendsto Λ atTop (𝓝 cΛ)) (hd : Tendsto d atTop (𝓝 cd))
    (hγ : Tendsto γ atTop (𝓝 cγ)) (hσ : Tendsto σ atTop (𝓝 cσ))
    (hα₁ : Tendsto α₁ atTop (𝓝 cα₁)) (hα₂ : Tendsto α₂ atTop (𝓝 cα₂))
    (hε : Tendsto ε atTop (𝓝 cε))
    (hφ : ∀ S R Q I, Tendsto (fun t => φ t S R Q I) atTop (𝓝 (φ₀ S R Q I)))
    (hzero : ∀ η > 0, ∃ δ₀ > 0, ∀ t ∈ Ici (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ δ' ∈ Ioo 0 δ₀,
      |φ t (cΛ / cd) 0 0 δ / δ - φ t (cΛ / cd) 0 0 δ' / δ'| ≤ η)
    (hφ₀cont : Continuous fun z : ℝ × ℝ × ℝ × ℝ => φ₀ z.1 z.2.1 z.2.2.1 z.2.2.2)
    (hunif : ∀ C ⊆ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), IsCompact C →
      TendstoUniformlyOn (fun t z => rhs Λ d γ σ α₁ α₂ ε φ t z)
        (rhsConst cΛ cd cγ cσ cα₁ cα₂ cε φ₀) atTop C)
    (hlip : ∀ t ∈ Ici (0 : ℝ), LocallyLipschitz (rhs Λ d γ σ α₁ α₂ ε φ t))
    (hlip₀ : LocallyLipschitz (rhsConst cΛ cd cγ cσ cα₁ cα₂ cε φ₀)) :
    (1 < autThreshold cΛ cd cγ cσ cα₁ φ₀ liminf → Permanent Λ d γ σ α₁ α₂ ε φ) ∧
      (autThreshold cΛ cd cγ cσ cα₁ φ₀ limsup < 1 →
        Extinct Λ d γ σ α₁ α₂ ε φ ∧ DiseaseFreeGloballyAttractive Λ d γ σ α₁ α₂ ε φ)

/-- **The periodic case** (Theorem 5 of the source). Assume `RateConditions`, a bound `K > 0` as
in `TotalEventuallyBounded` and `IncidenceHypotheses φ K`. If `Λ` and `d` are constant and the
other rates and the incidence are `T`-periodic, the infectives are permanent when `(1/T) ∫_0^T
liminf_{δ ↓ 0} φ(s, Λ/d, 0, 0, δ)/δ ds > γ̄ + σ̄ + d + ᾱ₁`, and go extinct, with every
comparison path `(x, 0, 0, 0)` with `IsTotalSolution Λ d x` and `x(0) > 0` globally attractive,
when the same inequality with `limsup` is reversed, where `f̄ = (1/T) ∫_0^T f`.

Source: C. M. Silva, "A nonautonomous epidemic model with general incidence and isolation",
*Mathematical Methods in the Applied Sciences* 37(13) (2014), 1974–1991, doi:10.1002/mma.2950;
read in arXiv:1205.5740v3, Theorem 5. -/
theorem_wanted nonautonomous_siqr_periodic
    (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (T cΛ cd : ℝ) (hT : 0 < T)
    (hrates : RateConditions Λ d γ σ α₁ α₂ ε)
    (hbound : TotalEventuallyBounded Λ d K)
    (hyp : IncidenceHypotheses φ K)
    (hΛ : Λ = Function.const ℝ cΛ) (hd : d = Function.const ℝ cd)
    (hγ : ∀ t, γ (t + T) = γ t) (hσ : ∀ t, σ (t + T) = σ t) (hα₁ : ∀ t, α₁ (t + T) = α₁ t)
    (hα₂ : ∀ t, α₂ (t + T) = α₂ t) (hε : ∀ t, ε (t + T) = ε t)
    (hper : ∀ t S R Q I, φ (t + T) S R Q I = φ t S R Q I) :
    (((∫ s in (0 : ℝ)..T, liminf (fun δ => φ s (cΛ / cd) 0 0 δ / δ) (𝓝[>] (0 : ℝ))) / T >
          (∫ s in (0 : ℝ)..T, (γ s + σ s + α₁ s)) / T + cd) →
        Permanent Λ d γ σ α₁ α₂ ε φ) ∧
      (((∫ s in (0 : ℝ)..T, limsup (fun δ => φ s (cΛ / cd) 0 0 δ / δ) (𝓝[>] (0 : ℝ))) / T <
          (∫ s in (0 : ℝ)..T, (γ s + σ s + α₁ s)) / T + cd) →
        Extinct Λ d γ σ α₁ α₂ ε φ ∧ DiseaseFreeGloballyAttractive Λ d γ σ α₁ α₂ ε φ)

end WantedExt.Biology.Epidemiology.NonautonomousSIQRWanted
