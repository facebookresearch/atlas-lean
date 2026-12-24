/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Order.Cadlag

/-!
# Two-level selection: nested Moran groups and their Wright–Fisher limit

`m` groups of `n` individuals have two types, `C` (cooperators) and `D`. Within a group the types
replace each other by Moran events (at rate `w_I`, with the advantage `1 + s` for `D`); groups
replace each other at rates `w_G (1 + r(k / n))` increasing in the fraction `k / n` of `C` in the
copied group. In the limit of many large groups the empirical distribution `μ_t` of the group
compositions solves a nonlinear equation, whose solution is a Feynman–Kac penalisation of a
Wright–Fisher diffusion with selection, and its long-time behaviour is governed by
quasi-stationary distributions of the penalised diffusion killed at fixation.

## Main definitions

* `particleGen`, `IsParticleProcess`: the nested Moran particle system, as a Markov chain through
  its martingale problem.
* `wfGen`, `IsWFDiffusion`: the Wright–Fisher diffusion with selection `s̄` and noise `σ̄`, as a
  continuous process solving the martingale problem.
* `IsMeasureSolution`: a solution of the limit equation of the empirical measures.
* `killedMass`, `IsQSD`, `KilledConvergence`: the penalised and killed semigroup, its
  quasi-stationary distributions and the exponential convergence in total variation.

## Modelling choices

* The Markov chain and the diffusion are given through martingale problems on a probability
  space, with test functions that are bounded for the chain and `C²` with bounded derivatives for
  the diffusion, and with all paths `càdlàg` (resp. continuous).
* Weak convergence in `D([0, T]; M₁([0, 1]))` to a deterministic limit is stated as the
  convergence in probability of `sup_{t ≤ T} |⟨μ^{m;n}_t, f⟩ - ⟨μ_t, f⟩|` to `0` for every
  continuous `f`.
* The total variation distance is the supremum over measurable sets.
* The limit equation is stated in the integrated weak form, with `C²_b` test functions and weak
  continuity in time (for a merely measurable `r̄` the derivative need not exist at every time).
* The group-level penalty `r̄ ≤ 0` is a death rate; the extinction times `τ_∂`, `τ_{0,1,∂}` and
  `τ_{1,∂}` are encoded by the weights `Z_t = exp ∫₀ᵗ r̄(X_u) du` and the indicators that `X` has
  not hit `{0, 1}` (resp. `{1}`) before `t`.
* The limit uses the page's parameters `s̄ = ω_I σ`, `σ̄ = √(2 ω_I)` and `r̄ = w_G r`.

## References

* A. Velleret, *Individual-based models under various time-scales*, ESAIM: Proceedings and Surveys
  68 (2020), 123–152, <https://doi.org/10.1051/proc/202068007> (the journal states that all its
  articles are peer-reviewed: <https://www.esaim-proc.org/submit-a-paper>, Section 5); preprint
  arXiv:1912.00921v2 (March 2020), whose numbering is used: Section 2, Theorem 2.1, Propositions
  2.1.1 and 2.2.1–2.2.7.
* A. Velleret, *Two level natural selection with a quasi-stationarity approach*, Discrete Contin.
  Dyn. Syst. Ser. B 29 (2024), 1019–1057, <https://doi.org/10.3934/dcdsb.2023122>; preprint
  arXiv:1903.10161v3: the results on the quasi-stationary distributions and the rates of
  Propositions 2.2.1, 2.2.2 (without the rate), 2.2.3–2.2.6 of the survey (its Propositions 2.0.1,
  2.5.1 and 2.1.1, 2.8.1–2.8.3).
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.TwoLevelSelection

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- The **natural σ-algebra** of the process `X` up to the time `s`.

Source: Velleret (2020), Section 2. -/
abbrev pastSigma (X : ℝ≥0 → Ω → S) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ u ∈ Iic s, MeasurableSpace.comap (X u) inferInstance

/-- `Y` is a **martingale** on `(Ω, P)` for the natural filtration of the process `X`: every `Y t`
is integrable and `∫_A Y_t = ∫_A Y_s` for `s ≤ t` and `A` in the past of `X` up to the time `s`.

Source: Velleret (2020), Section 2 (the generators of the processes). -/
def IsMartingaleOf (P : Measure Ω) (X : ℝ≥0 → Ω → S) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t, Integrable (Y t) P) ∧
    ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[pastSigma X s] A →
      ∫ w in A, Y t w ∂P = ∫ w in A, Y s w ∂P

/-- The time integral `∫₀ᵗ g(u) du` of a function of the time in `ℝ≥0`. -/
noncomputable def timeIntegral (g : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ u in (0 : ℝ)..t, g u.toNNReal

/-- A function `f : ℝ → ℝ` is **`C²_b`**: twice continuously differentiable, bounded, with bounded
first and second derivatives. -/
def IsC2b (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C ∧ |deriv f x| ≤ C ∧ |deriv (deriv f) x| ≤ C

/-- A function `r : ℝ → ℝ` is **bounded and measurable**. -/
def BoundedMeasurable (r : ℝ → ℝ) : Prop :=
  Measurable r ∧ ∃ C : ℝ, ∀ x, |r x| ≤ C

/-- A **normalised group-level rate** `r̄`: bounded, measurable and nonpositive, a death rate
(subtracting a constant does not change the solution of the limit equation).

Source: Velleret (2020), Section 2.1, the assumption `r ≤ 0`. -/
def IsDeathRate (rbar : ℝ → ℝ) : Prop :=
  BoundedMeasurable rbar ∧ ∀ x, rbar x ≤ 0

/-- The **generator** `ℒ_WF f (x) = -s̄ x (1 - x) f'(x) + (σ̄² / 2) x (1 - x) f''(x)` of the
Wright–Fisher diffusion with selection `s̄` against type `C` and noise `σ̄`.

Source: Velleret (2020), Eq. (6) with the parameters `s̄`, `σ̄` of the limit. -/
noncomputable def wfGen (sbar σbar : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -sbar * x * (1 - x) * deriv f x + σbar ^ 2 / 2 * x * (1 - x) * deriv (deriv f) x

/-- **The Wright–Fisher diffusion with selection**: `X` is a process on `(Ω, P)` with continuous
paths in `[0, 1]`, with the initial law `μ₀`, such that `f(X_t) - ∫₀ᵗ ℒ_WF f(X_u) du` is a
martingale for every `f ∈ C²_b`.

Source: Velleret (2020), Section 2.1, Eq. (7). -/
structure IsWFDiffusion (sbar σbar : ℝ) (μ₀ : Measure ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) :
    Prop where
  /-- Each `X t` is measurable. -/
  measurable : ∀ t, Measurable (X t)
  /-- The paths are continuous. -/
  continuous : ∀ w, Continuous fun t => X t w
  /-- The process stays in `[0, 1]`. -/
  mem_Icc : ∀ t w, X t w ∈ Icc (0 : ℝ) 1
  /-- The initial law is `μ₀`. -/
  law_zero : P.map (X 0) = μ₀
  /-- The martingale problem of the generator `wfGen`. -/
  martingale : ∀ f : ℝ → ℝ, IsC2b f → IsMartingaleOf P X fun t w =>
    f (X t w) - timeIntegral (fun u => wfGen sbar σbar f (X u w)) t

/-- The **Feynman–Kac weight** `Z_t = exp ∫₀ᵗ r̄(X_u) du` of a path.

Source: Velleret (2020), Section 2.1. -/
noncomputable def fkWeight (rbar : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  Real.exp (timeIntegral (fun u => rbar (X u w)) t)

/-- A probability measure supported by `[0, 1]`. -/
def IsLawOn01 (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0

/-- A **solution of the limit equation** (5) in the integrated weak form: probability measures
`μ_t` on `[0, 1]`, weakly continuous in `t`, with the initial value `μ₀`, such that for every
`f ∈ C²_b` and `t ≥ 0`,
`⟨μ_t, f⟩ = ⟨μ₀, f⟩ + ∫₀ᵗ (⟨μ_u, ℒ_WF f⟩ + ⟨μ_u, r̄ f⟩ - ⟨μ_u, f⟩ ⟨μ_u, r̄⟩) du`.

Source: Velleret (2020), Theorem 2.1, Eq. (5), with the parameters `s̄`, `σ̄`, `r̄` of the limit;
the source writes the equation as a derivative in time. -/
def IsMeasureSolution (sbar σbar : ℝ) (rbar : ℝ → ℝ) (μ₀ : Measure ℝ) (μ : ℝ≥0 → Measure ℝ) :
    Prop :=
  (∀ t, IsLawOn01 (μ t)) ∧ μ 0 = μ₀ ∧
    (∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Continuous fun t : ℝ≥0 => ∫ x, f x ∂μ t) ∧
    ∀ f : ℝ → ℝ, IsC2b f → ∀ t : ℝ≥0,
      ∫ x, f x ∂μ t = ∫ x, f x ∂μ₀ + ∫ u in (0 : ℝ)..t,
        (∫ x, wfGen sbar σbar f x ∂μ u.toNNReal + ∫ x, rbar x * f x ∂μ u.toNNReal -
          (∫ x, f x ∂μ u.toNNReal) * ∫ x, rbar x ∂μ u.toNNReal)

/-- The **generator of the nested Moran particle system** on the configurations
`c : Fin m → ℕ` (the numbers of `C` in the `m` groups of `n` individuals): in a group with `k`
individuals of type `C`, `k → k - 1` at rate `w_I k (1 - k / n) (1 + s)` and `k → k + 1` at rate
`w_I k (1 - k / n)`; a group is replaced by a copy of the group `h` at rate
`w_G (1 + r (c h / n)) / m`.

Source: Velleret (2020), Section 2, Eqs. (3) and (4) and the description of the nested Moran
process. -/
noncomputable def particleGen (m n : ℕ) (wI wG s : ℝ) (r : ℝ → ℝ) (F : (Fin m → ℕ) → ℝ)
    (c : Fin m → ℕ) : ℝ :=
  ∑ g, (wI * (c g : ℝ) * (1 - (c g : ℝ) / n) * (1 + s) *
        (F (Function.update c g (c g - 1)) - F c) +
      wI * (c g : ℝ) * (1 - (c g : ℝ) / n) * (F (Function.update c g (c g + 1)) - F c) +
      ∑ h, wG * (1 + r ((c h : ℝ) / n)) / m * (F (Function.update c g (c h)) - F c))

/-- **The nested Moran particle system**: `X` is a process on `(Ω, P)` with `càdlàg` paths in the
configurations `Fin m → ℕ`, whose groups are initially independent with the law `ν₀` on
`{0, …, n}`, such that `F(X_t) - ∫₀ᵗ (particleGen F)(X_u) du` is a martingale for every bounded
`F`.

Source: Velleret (2020), Section 2, the process `μ^{m;n}` and its generator. -/
structure IsParticleProcess (m n : ℕ) (wI wG s : ℝ) (r : ℝ → ℝ) (ν₀ : Measure ℕ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin m → ℕ) : Prop where
  /-- Each `X t` is measurable. -/
  measurable : ∀ t, Measurable (X t)
  /-- The paths are `càdlàg`. -/
  cadlag : ∀ w, IsCadlag fun t => X t w
  /-- The groups are initially independent with the law `ν₀`. -/
  law_zero : P.map (X 0) = Measure.pi fun _ => ν₀
  /-- The initial law is supported by `{0, …, n}`. -/
  support : ν₀ (Ioi n) = 0
  /-- The martingale problem of the generator `particleGen`. -/
  martingale : ∀ F : (Fin m → ℕ) → ℝ, (∃ C, ∀ c, |F c| ≤ C) → IsMartingaleOf P X fun t w =>
    F (X t w) - timeIntegral (fun u => particleGen m n wI wG s r F (X u w)) t

/-- The **empirical integral** `⟨μ^{m;n}, f⟩ = (1 / m) ∑_i f(c_i / n)` of a configuration. -/
noncomputable def empirical (m n : ℕ) (c : Fin m → ℕ) (f : ℝ → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ g, f ((c g : ℝ) / n)

open Classical in
/-- The **killed and penalised mass** `E[Z_t ; X_t ∈ A, X_u ∈ K for all u ≤ t]`: the survival of
the death rate `-r̄` up to the time `t` for a process that stays in `K`.

Source: Velleret (2020), Section 2.1 and Section 2.2 (the extinction times `τ_∂`, `τ_{0,1,∂}`
and `τ_{1,∂}`, i.e. `K = ℝ`, `K = (0, 1)` and `K = {1}ᶜ`). -/
noncomputable def killedMass (rbar : ℝ → ℝ) (K : Set ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (A : Set ℝ) : ℝ :=
  ∫ w, (if X t w ∈ A ∧ ∀ u ≤ t, X u w ∈ K then fkWeight rbar X t w else 0) ∂P

/-- A **quasi-stationary distribution** `α` with the extinction rate `ρ` for the process killed
outside `K`: `α` is supported by `K ∩ [0, 1]` and, for the diffusion started from `α`,
`E[Z_t ; X_t ∈ A, X_u ∈ K for u ≤ t] = e^{-ρ t} α(A)` for every `t` and every measurable `A`.

Source: Velleret (2020), Section 2.2, Proposition 2.2.1. -/
def IsQSD (sbar σbar : ℝ) (rbar : ℝ → ℝ) (K : Set ℝ) (α : Measure ℝ) (ρ : ℝ) : Prop :=
  IsLawOn01 α ∧ α Kᶜ = 0 ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ),
      IsWFDiffusion sbar σbar α P X → ∀ (t : ℝ≥0) (A : Set ℝ), MeasurableSet A →
        killedMass rbar K P X t A = Real.exp (-ρ * t) * α.real A

/-- **Exponential convergence in total variation of the killed and conditioned laws**: for the
diffusion started from `μ`, the law of `X_t` conditioned on survival (killed outside `K`) is within
`C e^{-c t}` of `target` in total variation, i.e. on every measurable set.

Source: Velleret (2020), Section 2.2, Eq. (8) and Propositions 2.2.2, 2.2.6. -/
def KilledConvergence (sbar σbar : ℝ) (rbar : ℝ → ℝ) (K : Set ℝ) (μ target : Measure ℝ)
    (c C : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ),
    IsWFDiffusion sbar σbar μ P X → ∀ (t : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      |killedMass rbar K P X t A / killedMass rbar K P X t univ - target.real A| ≤
        C * Real.exp (-c * t)

/-- The laws `μ` on `[0, 1]` with `μ[1 / n, 1 - 1 / n] ≥ ξ`: the set `ℳ^{0,1}_{n,ξ}` of laws with
a polymorphic mass at least `ξ` away from the fixation states.

Source: Velleret (2020), Section 2.2. -/
def polymorphicLaws (n : ℕ) (ξ : ℝ) : Set (Measure ℝ) :=
  {μ | IsLawOn01 μ ∧ ξ ≤ μ.real (Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ)))}

/-- The laws `μ` on `[0, 1]` with `μ[1 / n, 1] ≥ ξ`: the set `ℳ^{0}_{n,ξ}` of laws with a mass at
least `ξ` away from the state `0`.

Source: Velleret (2020), Section 2.2. -/
def awayFromZeroLaws (n : ℕ) (ξ : ℝ) : Set (Measure ℝ) :=
  {μ | IsLawOn01 μ ∧ ξ ≤ μ.real (Icc (1 / (n : ℝ)) 1)}

end Domains.Biology.PopulationGenetics.TwoLevelSelection
