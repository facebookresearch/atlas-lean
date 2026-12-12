/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TuringBranches
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.Duhamel
import MathlibExt.Analysis.ODE.ForwardLinear
import MathlibExt.Analysis.ODE.ScalarRelaxation
import MathlibExt.Analysis.SpecialFunctions.ExpSumZeros
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Infinite

/-!
# Biphasic environmental decay of pathogens

A pathogen population in an environmental compartment consists of labile individuals `E₁` and
resistant individuals `E₂`. They decay at rates `θ₁` and `θ₂`, labile ones become resistant at
rate `δ₁` (dormancy) and resistant ones labile again at rate `δ₂` (resuscitation), and an input
`u` (shedding) adds a labile fraction `η` and a resistant fraction `1 - η`:

  `E₁' = -(θ₁ + δ₁) E₁ + δ₂ E₂ + η u`,   `E₂' = δ₁ E₁ - (θ₂ + δ₂) E₂ + (1 - η) u`,

with `E₁(0) = ρ ω` and `E₂(0) = (1 - ρ) ω`. One observes either the total population
`E = E₁ + E₂`, with measured input `υ = u`, or only the labile (culturable) population `E₁`, with
measured input `υ = η u`. Population heterogeneity (`δ₁ = δ₂ = 0`, `E` observed), hardening-off
(`δ₂ = 0`, `η = 1`, `E` observed) and viable-but-not-culturable pathogens (`η = 1`, `θ₁ = θ₂`,
`E₁` observed) are special cases.

For inputs continuous on `t ≥ 0` the model has a unique solution there. Assume the standing
conditions `θ₁, θ₂ > 0`, `δ₁, δ₂ ≥ 0`, `ω > 0` and `0 < ρ ≤ 1`, that the system matrix has
distinct eigenvalues `-a < -b`, and that `θ₁ ≠ θ₂` if `E` is observed, `δ₂ ≠ 0` and `0 < η ≤ 1`
if `E₁` is. Then every observed curve has the biphasic form
`d (c e^{-a t} + (1 - c) e^{-b t}) + ∫₀ᵗ (h e^{-a (t - s)} + (1 - h) e^{-b (t - s)}) υ(s) ds`
on `t ≥ 0` (without input, for any `η`), and these apparent parameters `(a, b, c, d, h)` carry
exactly the information in the curves: equal apparent parameters give equal curves under the
same measured input; a parameter set with `c ∉ {0, 1}` has the same `(a, b, c, d)` as every other
with the same unforced curve, and the same `h` as every other with the same `(a, b, c, d)` and
the same forced curve under the same measured input, not zero on `t ≥ 0`; every parameter set
shares its apparent parameters with infinitely many others; and every measurement of `E` with
`0 ≤ η ≤ 1` is also a measurement of `E₁`, with other parameters and the same measured input.

## Main definitions and results

* `Params`, `IsSolution`: the parameters and the model.
* `ApparentParams`, `ApparentParams.curve`, `apparent`: the apparent parameters, the biphasic
  form, and the apparent parameters of a parameter set for an observation.
* `biphasic_decay_identifiability`: well-posedness, the biphasic form (Proposition 1 of Brouwer et
  al.), the identifiability of `(a, b, c, d)` from the unforced curve and of `h` from a forced
  one (Proposition 2), two examples of what the hypotheses allow, the structural
  unidentifiability of the full model (Proposition 3) and the indistinguishability of the two
  observations (Proposition 4).

## References

* A. F. Brouwer, M. C. Eisenberg, J. V. Remais, P. A. Collender, R. Meza and J. N. Eisenberg,
  "Modeling biphasic environmental decay of pathogens and implications for risk analysis",
  Environmental Science & Technology 51(4) (2017), 2186–2196, Eqs. (4)–(9) and
  Propositions 1–4. https://doi.org/10.1021/acs.est.6b04030
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace Domains.Biology.Epidemiology.BiphasicDecay

open MathlibExt.Biology.Dynamics.TuringBranches (leadingEigenvalue)
open MathlibExt.Biology.Dynamics.FeedForwardLoop (relaxation hasDerivAt_relaxation)

/-- **Two-compartment biphasic decay model: parameters.** A parameter set of the model of
environmental pathogen decay with a labile and a resistant population: the decay rate `θ₁` of the
labile and `θ₂` of the resistant population, the dormancy rate `δ₁` (labile to resistant), the
resuscitation rate `δ₂` (resistant to labile), the initial total population `ω`, the initial
labile fraction `ρ` and the labile fraction `η` of the input. The fields are arbitrary real
numbers.

Source: A. F. Brouwer, M. C. Eisenberg, J. V. Remais, P. A. Collender, R. Meza and
J. N. Eisenberg, Environmental Science & Technology 51(4) (2017), 2186–2196, Eq. (4) and
Table 1. -/
structure Params where
  /-- decay rate `θ₁` of the labile population -/
  θ₁ : ℝ
  /-- decay rate `θ₂` of the resistant population -/
  θ₂ : ℝ
  /-- dormancy rate `δ₁` (labile to resistant) -/
  δ₁ : ℝ
  /-- resuscitation rate `δ₂` (resistant to labile) -/
  δ₂ : ℝ
  /-- initial total population `ω` -/
  ω : ℝ
  /-- initial labile fraction `ρ` -/
  ρ : ℝ
  /-- labile fraction `η` of the input -/
  η : ℝ

-- The system matrix of the model, acting on `(E₁, E₂)`.
def systemMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(p.θ₁ + p.δ₁), p.δ₂; p.δ₁, -(p.θ₂ + p.δ₂)]

/-- **Two-compartment biphasic decay model.** `IsSolution p u E₁ E₂` says that the labile
population `E₁` and the resistant population `E₂` solve the model with parameters `p` and input
`u` on `t ≥ 0`: at every `t ≥ 0`,
`E₁' = -(θ₁ + δ₁) E₁ + δ₂ E₂ + η u` and `E₂' = δ₁ E₁ - (θ₂ + δ₂) E₂ + (1 - η) u`,
the derivatives taken within `t ≥ 0` (one-sided at `t = 0`), and `E₁(0) = ρ ω`,
`E₂(0) = (1 - ρ) ω`. The total population is `E₁ + E₂`.

Source: A. F. Brouwer et al., Environmental Science & Technology 51(4) (2017), 2186–2196,
Eq. (4) with its initial conditions; the derivatives within `t ≥ 0` are original to this
formalization. -/
structure IsSolution (p : Params) (u E₁ E₂ : ℝ → ℝ) : Prop where
  init_labile : E₁ 0 = p.ρ * p.ω
  init_resistant : E₂ 0 = (1 - p.ρ) * p.ω
  deriv_labile : ∀ t, 0 ≤ t →
    HasDerivWithinAt E₁ (-(p.θ₁ + p.δ₁) * E₁ t + p.δ₂ * E₂ t + p.η * u t) (Ici 0) t
  deriv_resistant : ∀ t, 0 ≤ t →
    HasDerivWithinAt E₂ (p.δ₁ * E₁ t - (p.θ₂ + p.δ₂) * E₂ t + (1 - p.η) * u t) (Ici 0) t

-- What is observed: the total population `E₁ + E₂` or the labile population `E₁`.
inductive Observation where
  -- the total population `E = E₁ + E₂`
  | total : Observation
  -- the labile (culturable) population `E₁`
  | labile : Observation

namespace Observation

-- The observed curve: `E₁ + E₂` for `total`, `E₁` for `labile`.
def curve : Observation → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | total, E₁, E₂ => fun t => E₁ t + E₂ t
  | labile, E₁, _ => E₁

-- The measured input `υ`: `u` for `total`, `η u` for `labile`.
def measuredInput : Observation → Params → (ℝ → ℝ) → ℝ → ℝ
  | total, _, u => u
  | labile, p, u => fun t => p.η * u t

end Observation

/-- **Two-compartment biphasic decay model: apparent parameters.** A tuple `(a, b, c, d, h)` of
real numbers: the apparent labile and resistant decay rates `a` and `b`, the apparent initial
labile fraction `c`, the initial observed population `d` and the apparent labile fraction `h` of
the input.

Source: A. F. Brouwer et al., Environmental Science & Technology 51(4) (2017), 2186–2196,
Proposition 1 and the paragraphs after it, which introduce `a`, `b`, `c`, `d` and `h` and give
`a`, `b`, `c` and `h` these names. -/
structure ApparentParams where
  /-- the apparent labile decay rate `a` -/
  a : ℝ
  /-- the apparent resistant decay rate `b` -/
  b : ℝ
  /-- the apparent initial labile fraction `c` -/
  c : ℝ
  /-- the initial observed population `d` -/
  d : ℝ
  /-- the apparent labile fraction `h` of the input -/
  h : ℝ

/-- **Two-compartment biphasic decay model: biphasic form.** For apparent parameters
`q = (a, b, c, d, h)`, a measured input `υ` and a time `t`, the value
`d (c e^{-a t} + (1 - c) e^{-b t}) + ∫₀ᵗ (h e^{-a (t - s)} + (1 - h) e^{-b (t - s)}) υ(s) ds`,
with Lean's interval integral, which is `0` when the integrand is not integrable.

Source: A. F. Brouwer et al., Environmental Science & Technology 51(4) (2017), 2186–2196,
Eqs. (5) and (6). -/
noncomputable def ApparentParams.curve (q : ApparentParams) (υ : ℝ → ℝ) (t : ℝ) : ℝ :=
  q.d * (q.c * exp (-q.a * t) + (1 - q.c) * exp (-q.b * t)) +
    ∫ s in (0 : ℝ)..t, (q.h * exp (-q.a * (t - s)) + (1 - q.h) * exp (-q.b * (t - s))) * υ s

-- The slow rate `b`, minus the leading eigenvalue of the system matrix.
noncomputable def slowRate (p : Params) : ℝ := -leadingEigenvalue (systemMatrix p)

-- The fast rate `a`, minus the other eigenvalue of the system matrix.
noncomputable def fastRate (p : Params) : ℝ :=
  leadingEigenvalue (systemMatrix p) - (systemMatrix p).trace

-- The weighted rate `c a + (1 - c) b` of the free response.
noncomputable def initialRate : Observation → Params → ℝ
  | .total, p => p.ρ * p.θ₁ + (1 - p.ρ) * p.θ₂
  | .labile, p => p.θ₁ + p.δ₁ + p.δ₂ * (1 - 1 / p.ρ)

-- The weighted rate `h a + (1 - h) b` of the response to the input.
noncomputable def inputRate : Observation → Params → ℝ
  | .total, p => p.η * p.θ₁ + (1 - p.η) * p.θ₂
  | .labile, p => p.θ₁ + p.δ₁ + p.δ₂ * (1 - 1 / p.η)

-- The initial observed population `d`.
def initialAmount : Observation → Params → ℝ
  | .total, p => p.ω
  | .labile, p => p.ρ * p.ω

/-- **Two-compartment biphasic decay model: apparent parameters of an observation.** For an
observation `Y` (`total`: the total population `E = E₁ + E₂`; `labile`: the labile population
`E₁`) and parameters `p`, the apparent parameters `(a, b, c, d, h)` with
`a = λ - tr M` and `b = -λ`, where `M` is the system matrix with rows `(-(θ₁ + δ₁), δ₂)` and
`(δ₁, -(θ₂ + δ₂))` and `λ = (tr M + √(tr M ^ 2 - 4 det M)) / 2` is its `leadingEigenvalue`, that
is, `a = (S + √D) / 2` and `b = (S - √D) / 2` with `S = θ₁ + θ₂ + δ₁ + δ₂` and
`D = (θ₁ + δ₁ - θ₂ - δ₂) ^ 2 + 4 δ₁ δ₂`; `c = (k - b) / (a - b)` and `h = (k' - b) / (a - b)`, where
`k = ρ θ₁ + (1 - ρ) θ₂` and `k' = η θ₁ + (1 - η) θ₂` for `E`, and `k = θ₁ + δ₁ + δ₂ (1 - 1 / ρ)`
and `k' = θ₁ + δ₁ + δ₂ (1 - 1 / η)` for `E₁`; and `d = ω` for `E`, `d = ρ ω` for `E₁`. Lean's
conventions apply: `x / 0 = 0`, and `√x = 0` for `x < 0`.

Source: A. F. Brouwer et al., Environmental Science & Technology 51(4) (2017), 2186–2196,
Eqs. (7)–(9); Eq. (9) writes `c` and `h` for `E₁` as `(δ₂ / ρ + θ₂ - a) / (b - a)` and
`(δ₂ / η + θ₂ - a) / (b - a)`, the same numbers since `a + b = S`. -/
noncomputable def apparent (Y : Observation) (p : Params) : ApparentParams where
  a := fastRate p
  b := slowRate p
  c := (initialRate Y p - slowRate p) / (fastRate p - slowRate p)
  d := initialAmount Y p
  h := (inputRate Y p - slowRate p) / (fastRate p - slowRate p)

-- The standing conditions `θ₁, θ₂ > 0`, `δ₁, δ₂ ≥ 0`, `ω > 0` and `0 < ρ ≤ 1`.
structure Params.Standing (p : Params) : Prop where
  θ₁_pos : 0 < p.θ₁
  θ₂_pos : 0 < p.θ₂
  δ₁_nonneg : 0 ≤ p.δ₁
  δ₂_nonneg : 0 ≤ p.δ₂
  ω_pos : 0 < p.ω
  ρ_pos : 0 < p.ρ
  ρ_le_one : p.ρ ≤ 1

-- The hypotheses of Proposition 1 for an observation: the standing conditions, distinct
-- eigenvalues of the system matrix, and `θ₁ ≠ θ₂` when `E` is observed, `δ₂ ≠ 0` when `E₁` is.
def Nondegenerate (Y : Observation) (p : Params) : Prop :=
  p.Standing ∧ 0 < (p.θ₁ + p.δ₁ - p.θ₂ - p.δ₂) ^ 2 + 4 * p.δ₁ * p.δ₂ ∧
    match Y with
    | .total => p.θ₁ ≠ p.θ₂
    | .labile => p.δ₂ ≠ 0

/-! ### The rates -/

section Rates

variable (p : Params)

-- `S = θ₁ + θ₂ + δ₁ + δ₂`, `Π = (θ₁ + δ₁)(θ₂ + δ₂) - δ₁ δ₂` and the discriminant `D`.
private def sumRate : ℝ := p.θ₁ + p.θ₂ + p.δ₁ + p.δ₂

private def prodRate : ℝ := (p.θ₁ + p.δ₁) * (p.θ₂ + p.δ₂) - p.δ₁ * p.δ₂

private def disc : ℝ := (p.θ₁ + p.δ₁ - p.θ₂ - p.δ₂) ^ 2 + 4 * p.δ₁ * p.δ₂

private theorem trace_systemMatrix : (systemMatrix p).trace = -sumRate p := by
  simp [systemMatrix, Matrix.trace_fin_two_of, sumRate]
  ring

private theorem det_systemMatrix : (systemMatrix p).det = prodRate p := by
  simp [systemMatrix, Matrix.det_fin_two_of, prodRate]
  ring

private theorem disc_eq : disc p = sumRate p ^ 2 - 4 * prodRate p := by
  simp only [disc, sumRate, prodRate]
  ring

private theorem slowRate_eq : slowRate p = (sumRate p - √(disc p)) / 2 := by
  simp only [slowRate, leadingEigenvalue, trace_systemMatrix, det_systemMatrix, disc_eq]
  ring_nf

private theorem fastRate_eq : fastRate p = (sumRate p + √(disc p)) / 2 := by
  simp only [fastRate, leadingEigenvalue, trace_systemMatrix, det_systemMatrix, disc_eq]
  ring_nf

private theorem fastRate_add_slowRate : fastRate p + slowRate p = sumRate p := by
  rw [fastRate_eq, slowRate_eq]
  ring

private theorem fastRate_sub_slowRate : fastRate p - slowRate p = √(disc p) := by
  rw [fastRate_eq, slowRate_eq]
  ring

variable {p}

private theorem fastRate_mul_slowRate (hD : 0 ≤ disc p) :
    fastRate p * slowRate p = prodRate p := by
  rw [fastRate_eq, slowRate_eq]
  have h := Real.sq_sqrt hD
  linear_combination (-1 / 4 : ℝ) * h + (-1 / 4 : ℝ) * disc_eq p

private theorem slowRate_lt_fastRate (hD : 0 < disc p) : slowRate p < fastRate p := by
  have := fastRate_sub_slowRate p
  have hs : 0 < √(disc p) := Real.sqrt_pos.2 hD
  linarith

private theorem prodRate_pos (hp : p.Standing) : 0 < prodRate p := by
  have := hp.θ₁_pos; have := hp.θ₂_pos; have := hp.δ₁_nonneg; have := hp.δ₂_nonneg
  simp only [prodRate]
  nlinarith [mul_nonneg this ‹0 ≤ p.δ₁›, mul_pos ‹0 < p.θ₁› ‹0 < p.θ₂›,
    mul_nonneg hp.θ₁_pos.le hp.δ₂_nonneg, mul_nonneg hp.δ₁_nonneg hp.θ₂_pos.le]

private theorem sumRate_pos (hp : p.Standing) : 0 < sumRate p := by
  have := hp.θ₁_pos; have := hp.θ₂_pos; have := hp.δ₁_nonneg; have := hp.δ₂_nonneg
  simp only [sumRate]
  linarith

private theorem disc_nonneg (hp : p.Standing) : 0 ≤ disc p := by
  have := hp.δ₁_nonneg; have := hp.δ₂_nonneg
  simp only [disc]
  nlinarith [sq_nonneg (p.θ₁ + p.δ₁ - p.θ₂ - p.δ₂), mul_nonneg this ‹0 ≤ p.δ₁›]

private theorem slowRate_pos (hp : p.Standing) : 0 < slowRate p := by
  have hD := disc_nonneg hp
  have hS := sumRate_pos hp
  have hP := prodRate_pos hp
  rw [slowRate_eq]
  have hlt : √(disc p) < sumRate p := by
    rw [Real.sqrt_lt' hS, disc_eq]
    linarith
  linarith

end Rates

/-! ### Eigenvalues -/

section Eigen

variable {p : Params}

private theorem spectrum_systemMatrix (hD : 0 ≤ disc p) :
    spectrum ℂ ((systemMatrix p).map (algebraMap ℝ ℂ)) =
      {-(fastRate p : ℂ), -(slowRate p : ℂ)} := by
  ext z
  rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot,
    MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot, trace_systemMatrix,
    det_systemMatrix, ← fastRate_add_slowRate p, ← fastRate_mul_slowRate hD]
  have key : z ^ 2 - ((-(fastRate p + slowRate p) : ℝ) : ℂ) * z +
      ((fastRate p * slowRate p : ℝ) : ℂ) = (z + fastRate p) * (z + slowRate p) := by
    push_cast
    ring
  rw [key, mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff, add_eq_zero_iff_eq_neg,
    add_eq_zero_iff_eq_neg]

end Eigen

/-! ### Well-posedness -/

section WellPosed

variable {p : Params}

-- The system matrix as a continuous linear map on `ℝ × ℝ`.
private noncomputable def generator (p : Params) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((-(p.θ₁ + p.δ₁)) • ContinuousLinearMap.fst ℝ ℝ ℝ + p.δ₂ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (p.δ₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(p.θ₂ + p.δ₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem generator_apply (x : ℝ × ℝ) :
    generator p x =
      (-(p.θ₁ + p.δ₁) * x.1 + p.δ₂ * x.2, p.δ₁ * x.1 - (p.θ₂ + p.δ₂) * x.2) := by
  ext <;> simp [generator]
  ring

-- Every solution is the Duhamel solution on `t ≥ 0`.
private theorem IsSolution.eqOn_duhamel {u E₁ E₂ : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (h : IsSolution p u E₁ E₂) :
    EqOn (fun t => (E₁ t, E₂ t)) (fun t => (NormedSpace.exp (t • generator p))
        (p.ρ * p.ω, (1 - p.ρ) * p.ω) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • generator p))
        (p.η * u s, (1 - p.η) * u s)) (Ici 0) := by
  refine MathlibExt.Analysis.ODE.ForwardLinear.forward_duhamel_eqOn (generator p)
    (b := fun t => (p.η * u t, (1 - p.η) * u t))
    ((continuousOn_const.mul hu).prodMk (continuousOn_const.mul hu)) _ ?_ ?_ ?_
  · simp [h.init_labile, h.init_resistant]
  · intro t ht
    exact (h.deriv_labile t ht).continuousWithinAt.prodMk
      (h.deriv_resistant t ht).continuousWithinAt
  · intro t ht
    have h1 := (h.deriv_labile t ht).mono (Ici_subset_Ici.2 ht)
    have h2 := (h.deriv_resistant t ht).mono (Ici_subset_Ici.2 ht)
    convert h1.prodMk h2 using 1
    rw [generator_apply]
    simp only [Prod.mk_add_mk]

-- Two solutions agree on `t ≥ 0`.
private theorem IsSolution.eqOn {u E₁ E₂ F₁ F₂ : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (hE : IsSolution p u E₁ E₂) (hF : IsSolution p u F₁ F₂) :
    EqOn E₁ F₁ (Ici 0) ∧ EqOn E₂ F₂ (Ici 0) := by
  have h1 := hE.eqOn_duhamel hu
  have h2 := hF.eqOn_duhamel hu
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · exact congrArg Prod.fst ((h1 ht).trans (h2 ht).symm)
  · exact congrArg Prod.snd ((h1 ht).trans (h2 ht).symm)

-- A solution exists for every input continuous on `t ≥ 0`.
private theorem exists_isSolution {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) :
    ∃ E₁ E₂, IsSolution p u E₁ E₂ := by
  have hc : Continuous fun t => u (max t 0) :=
    hu.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  obtain ⟨x, hx0, -, hx, -⟩ :=
    MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants (generator p)
      (fun t => (p.η * u (max t 0), (1 - p.η) * u (max t 0))) 0 (p.ρ * p.ω, (1 - p.ρ) * p.ω)
      ((continuous_const.mul hc).prodMk (continuous_const.mul hc))
  refine ⟨fun t => (x t).1, fun t => (x t).2, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp [hx0]
  · simp [hx0]
  · have h : HasDerivAt (fun t => (x t).1)
        (generator p (x t) + (p.η * u (max t 0), (1 - p.η) * u (max t 0))).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx t)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp [generator_apply, max_eq_left ht]
  · have h : HasDerivAt (fun t => (x t).2)
        (generator p (x t) + (p.η * u (max t 0), (1 - p.η) * u (max t 0))).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx t)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp [generator_apply, max_eq_left ht]

end WellPosed

/-! ### The explicit solution -/

section Explicit

variable {p : Params}

-- The input clamped to `t ≥ 0`, continuous on all of `ℝ` when `u` is continuous on `t ≥ 0`.
private noncomputable def clamp (u : ℝ → ℝ) (t : ℝ) : ℝ := u (max t 0)

private theorem continuous_clamp {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) :
    Continuous (clamp u) :=
  hu.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0

private theorem clamp_of_nonneg (u : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : clamp u t = u t := by
  simp [clamp, max_eq_left ht]

-- `∫₀ᵗ e^{-k (t - s)} g(s) ds`.
private noncomputable def conv (k : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, exp (-k * (t - s)) * g s

private theorem relaxation_const_mul (k β z : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    relaxation k (fun s => β * g s) z t = z * exp (-k * t) + β * conv k g t := by
  simp only [relaxation, conv]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  refine integral_congr fun s _ => ?_
  ring

private theorem conv_clamp (k : ℝ) (u : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    conv k (clamp u) t = conv k u t := by
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [clamp_of_nonneg u hs.1]

private theorem hasDerivAt_rel {k z β : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (t : ℝ) :
    HasDerivAt (relaxation k (fun s => β * clamp u s) z)
      (β * clamp u t - k * relaxation k (fun s => β * clamp u s) z t) t :=
  hasDerivAt_relaxation z
    (fun _ _ => (continuous_const.mul (continuous_clamp hu)).intervalIntegrable _ _)
    (continuous_const.mul (continuous_clamp hu)).continuousAt

-- The four relaxations from which the explicit solution is assembled.
private noncomputable def rel (p : Params) (u : ℝ → ℝ) (k : ℝ) (i : Fin 2) : ℝ → ℝ :=
  match i with
  | 0 => relaxation k (fun s => p.η * clamp u s) (p.ρ * p.ω)
  | 1 => relaxation k (fun s => (1 - p.η) * clamp u s) ((1 - p.ρ) * p.ω)

-- The explicit labile and resistant populations.
private noncomputable def candLabile (p : Params) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((p.θ₁ + p.δ₁ - slowRate p) * rel p u (fastRate p) 0 t - p.δ₂ * rel p u (fastRate p) 1 t +
      (fastRate p - (p.θ₁ + p.δ₁)) * rel p u (slowRate p) 0 t +
      p.δ₂ * rel p u (slowRate p) 1 t) / (fastRate p - slowRate p)

private noncomputable def candResistant (p : Params) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-p.δ₁ * rel p u (fastRate p) 0 t + (p.θ₂ + p.δ₂ - slowRate p) * rel p u (fastRate p) 1 t +
      p.δ₁ * rel p u (slowRate p) 0 t +
      (fastRate p - (p.θ₂ + p.δ₂)) * rel p u (slowRate p) 1 t) / (fastRate p - slowRate p)

private theorem hasDerivAt_candLabile (hD : 0 < disc p) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (t : ℝ) :
    HasDerivAt (candLabile p u)
      (-(p.θ₁ + p.δ₁) * candLabile p u t + p.δ₂ * candResistant p u t + p.η * clamp u t) t := by
  have hab : fastRate p - slowRate p ≠ 0 := (sub_pos.2 (slowRate_lt_fastRate hD)).ne'
  have hsum := fastRate_add_slowRate p
  have hprod := fastRate_mul_slowRate hD.le
  have h1 := hasDerivAt_rel (k := fastRate p) (z := p.ρ * p.ω) (β := p.η) hu t
  have h2 := hasDerivAt_rel (k := fastRate p) (z := (1 - p.ρ) * p.ω) (β := 1 - p.η) hu t
  have h3 := hasDerivAt_rel (k := slowRate p) (z := p.ρ * p.ω) (β := p.η) hu t
  have h4 := hasDerivAt_rel (k := slowRate p) (z := (1 - p.ρ) * p.ω) (β := 1 - p.η) hu t
  have h := ((((h1.const_mul (p.θ₁ + p.δ₁ - slowRate p)).sub (h2.const_mul p.δ₂)).add
    (h3.const_mul (fastRate p - (p.θ₁ + p.δ₁)))).add (h4.const_mul p.δ₂)).div_const
    (fastRate p - slowRate p)
  refine h.congr_deriv ?_
  simp only [candLabile, candResistant, rel, sumRate, prodRate] at *
  set r1 := relaxation (fastRate p) (fun s => p.η * clamp u s) (p.ρ * p.ω) t
  set r2 := relaxation (fastRate p) (fun s => (1 - p.η) * clamp u s) ((1 - p.ρ) * p.ω) t
  set r3 := relaxation (slowRate p) (fun s => p.η * clamp u s) (p.ρ * p.ω) t
  set r4 := relaxation (slowRate p) (fun s => (1 - p.η) * clamp u s) ((1 - p.ρ) * p.ω) t
  field_simp
  linear_combination (r1 - r3) * (hprod - (p.θ₁ + p.δ₁) * hsum) + p.δ₂ * (r2 - r4) * hsum

private theorem hasDerivAt_candResistant (hD : 0 < disc p) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (t : ℝ) :
    HasDerivAt (candResistant p u)
      (p.δ₁ * candLabile p u t - (p.θ₂ + p.δ₂) * candResistant p u t +
        (1 - p.η) * clamp u t) t := by
  have hab : fastRate p - slowRate p ≠ 0 := (sub_pos.2 (slowRate_lt_fastRate hD)).ne'
  have hsum := fastRate_add_slowRate p
  have hprod := fastRate_mul_slowRate hD.le
  have h1 := hasDerivAt_rel (k := fastRate p) (z := p.ρ * p.ω) (β := p.η) hu t
  have h2 := hasDerivAt_rel (k := fastRate p) (z := (1 - p.ρ) * p.ω) (β := 1 - p.η) hu t
  have h3 := hasDerivAt_rel (k := slowRate p) (z := p.ρ * p.ω) (β := p.η) hu t
  have h4 := hasDerivAt_rel (k := slowRate p) (z := (1 - p.ρ) * p.ω) (β := 1 - p.η) hu t
  have h := ((((h1.const_mul (-p.δ₁)).add (h2.const_mul (p.θ₂ + p.δ₂ - slowRate p))).add
    (h3.const_mul p.δ₁)).add (h4.const_mul (fastRate p - (p.θ₂ + p.δ₂)))).div_const
    (fastRate p - slowRate p)
  refine h.congr_deriv ?_
  simp only [candLabile, candResistant, rel, sumRate, prodRate] at *
  set r1 := relaxation (fastRate p) (fun s => p.η * clamp u s) (p.ρ * p.ω) t
  set r2 := relaxation (fastRate p) (fun s => (1 - p.η) * clamp u s) ((1 - p.ρ) * p.ω) t
  set r3 := relaxation (slowRate p) (fun s => p.η * clamp u s) (p.ρ * p.ω) t
  set r4 := relaxation (slowRate p) (fun s => (1 - p.η) * clamp u s) ((1 - p.ρ) * p.ω) t
  field_simp
  linear_combination p.δ₁ * (r1 - r3) * hsum + (r2 - r4) * (hprod - (p.θ₂ + p.δ₂) * hsum)

-- The explicit populations solve the model when the eigenvalues are distinct.
private theorem isSolution_cand (hD : 0 < disc p) {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) :
    IsSolution p u (candLabile p u) (candResistant p u) := by
  have hab : fastRate p - slowRate p ≠ 0 := (sub_pos.2 (slowRate_lt_fastRate hD)).ne'
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [candLabile, rel, relaxation, mul_zero, exp_zero, mul_one, integral_same,
      add_zero]
    field_simp
    ring
  · simp only [candResistant, rel, relaxation, mul_zero, exp_zero, mul_one, integral_same,
      add_zero]
    field_simp
    ring
  · have h := (hasDerivAt_candLabile hD hu t).hasDerivWithinAt (s := Ici 0)
    rwa [clamp_of_nonneg u ht] at h
  · have h := (hasDerivAt_candResistant hD hu t).hasDerivWithinAt (s := Ici 0)
    rwa [clamp_of_nonneg u ht] at h

private theorem ApparentParams.curve_eq (q : ApparentParams) {υ : ℝ → ℝ} {t : ℝ}
    (hυ : IntervalIntegrable υ volume 0 t) :
    q.curve υ t = q.d * (q.c * exp (-q.a * t) + (1 - q.c) * exp (-q.b * t)) +
      q.h * conv q.a υ t + (1 - q.h) * conv q.b υ t := by
  have hi : ∀ k : ℝ, IntervalIntegrable (fun s => exp (-k * (t - s)) * υ s) volume 0 t :=
    fun k => hυ.continuousOn_mul (by fun_prop)
  simp only [ApparentParams.curve, conv, add_assoc, ← intervalIntegral.integral_const_mul]
  rw [← integral_add ((hi _).const_mul _) ((hi _).const_mul _)]
  congr 1
  refine integral_congr fun s _ => ?_
  ring

private theorem intervalIntegrable_of_continuousOn {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable u volume 0 t :=
  (hu.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable

private theorem conv_const_mul (k β : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    conv k (fun s => β * g s) t = β * conv k g t := by
  simp only [conv]
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun s _ => ?_
  ring

-- Proposition 1 for every solution, with distinct eigenvalues, `ρ ≠ 0` and, when `E₁` is
-- observed, `η ≠ 0` or no input.
private theorem curve_eq_of_isSolution {Y : Observation} (hD : 0 < disc p) (hρ : p.ρ ≠ 0)
    {u E₁ E₂ : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (hη : Y = .labile → p.η ≠ 0 ∨ ∀ t, 0 ≤ t → u t = 0)
    (h : IsSolution p u E₁ E₂) {t : ℝ} (ht : 0 ≤ t) :
    Y.curve E₁ E₂ t = (apparent Y p).curve (Y.measuredInput p u) t := by
  have hab : fastRate p - slowRate p ≠ 0 := (sub_pos.2 (slowRate_lt_fastRate hD)).ne'
  obtain ⟨h1, h2⟩ := h.eqOn hu (isSolution_cand hD hu)
  have hc : ∀ k (i : Fin 2), rel p u k i t =
      (if i = 0 then p.ρ * p.ω else (1 - p.ρ) * p.ω) * exp (-k * t) +
        (if i = 0 then p.η else 1 - p.η) * conv k u t := by
    intro k i
    fin_cases i <;> simp [rel, relaxation_const_mul, conv_clamp k u ht]
  have hui := intervalIntegrable_of_continuousOn hu ht
  cases Y with
  | total =>
    simp only [Observation.curve, Observation.measuredInput, h1 ht, h2 ht]
    rw [ApparentParams.curve_eq _ hui]
    simp only [candLabile, candResistant, hc, apparent, initialRate, inputRate, initialAmount]
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
    field_simp
    ring
  | labile =>
    simp only [Observation.curve, Observation.measuredInput, h1 ht]
    rw [ApparentParams.curve_eq _ (hui.const_mul p.η), conv_const_mul, conv_const_mul]
    simp only [candLabile, hc, apparent, initialRate, inputRate, initialAmount]
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
    rcases hη rfl with hη | hu0
    · field_simp
      ring
    · have h0 : ∀ k, conv k u t = 0 := fun k => by
        simp only [conv]
        rw [integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
          rw [uIcc_of_le ht] at hs
          simp [hu0 s hs.1]]
        simp
      simp only [h0, mul_zero, add_zero]
      field_simp
      ring

end Explicit

/-! ### Identifiability -/

section Identifiability

variable {p : Params}

-- A biexponential with distinct rates and two nonzero coefficients determines its rates and
-- coefficients among biexponentials with distinct rates (`Real.eq_zero_of_sum_mul_exp_eq_zero`).
private theorem biexp_unique {a b c d a' b' c' d' : ℝ} (hab : b < a) (hab' : b' < a')
    (hd : d ≠ 0) (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (h : ∀ t, 0 ≤ t → d * (c * exp (-a * t) + (1 - c) * exp (-b * t)) =
      d' * (c' * exp (-a' * t) + (1 - c') * exp (-b' * t))) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  classical
  set C : ℝ → ℝ := fun x => (if x = a then d * c else 0) + (if x = b then d * (1 - c) else 0) -
    (if x = a' then d' * c' else 0) - (if x = b' then d' * (1 - c') else 0) with hC
  set S : Finset ℝ := {a, b, a', b'}
  have hS : S.card ≤ ({0, 1, 2, 3} : Finset ℝ).card := by
    refine (Finset.card_le_four).trans ?_
    norm_num
  have hsum : ∀ t ∈ ({0, 1, 2, 3} : Finset ℝ), ∑ x ∈ S, C x * exp (-(t * x)) = 0 := by
    intro t ht
    have ht0 : 0 ≤ t := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> norm_num
    have key : ∀ y z : ℝ, y ∈ S → ∑ x ∈ S, (if x = y then z else 0) * exp (-(t * x)) =
        z * exp (-(t * y)) := by
      intro y z hy
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' S y]
      simp only [hy, ↓reduceIte]
    have hmem : a ∈ S ∧ b ∈ S ∧ a' ∈ S ∧ b' ∈ S := by simp [S]
    simp only [hC, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [key a _ hmem.1, key b _ hmem.2.1, key a' _ hmem.2.2.1, key b' _ hmem.2.2.2]
    have := h t ht0
    rw [mul_comm t a, mul_comm t b, mul_comm t a', mul_comm t b', ← neg_mul, ← neg_mul,
      ← neg_mul, ← neg_mul]
    linear_combination this
  have hz := Real.eq_zero_of_sum_mul_exp_eq_zero hS C hsum
  have hCa := hz a (by simp [S])
  have hCb := hz b (by simp [S])
  have hne : a ≠ b := hab.ne'
  have hne' : a' ≠ b' := hab'.ne'
  simp only [hC, ↓reduceIte, hne, hne.symm, add_zero, zero_add] at hCa hCb
  have hdc : d * c ≠ 0 := mul_ne_zero hd hc0
  have hdc' : d * (1 - c) ≠ 0 := mul_ne_zero hd (sub_ne_zero.2 (Ne.symm hc1))
  -- `a` is one of `a', b'`, and so is `b`
  have ha : a = a' := by
    by_contra ha
    by_cases hb' : a = b'
    · -- then `b = a'`, so `b' < a' = b < a = b'`
      have hb : b = a' := by
        by_contra hb
        have hbb' : b ≠ b' := fun h => hne (hb'.trans h.symm)
        simp only [hb, hbb', ↓reduceIte, sub_zero] at hCb
        exact hdc' hCb
      linarith
    · simp only [ha, hb', ↓reduceIte, sub_zero] at hCa
      exact hdc hCa
  have hb : b = b' := by
    by_contra hb
    have hba : b ≠ a' := fun h => hne (ha.trans h.symm)
    simp only [hb, hba, ↓reduceIte, sub_zero] at hCb
    exact hdc' hCb
  subst ha hb
  simp only [hne', hne'.symm, ↓reduceIte, sub_zero] at hCa hCb
  have hdd : d = d' := by linear_combination hCa + hCb
  subst hdd
  refine ⟨rfl, rfl, ?_, rfl⟩
  have : d * (c - c') = 0 := by linear_combination hCa
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hd
  · linarith

-- The biphasic form with no input on `[0, t]`.
private theorem ApparentParams.curve_of_eqOn_zero (q : ApparentParams) {υ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hυ : ∀ s, 0 ≤ s → υ s = 0) :
    q.curve υ t = q.d * (q.c * exp (-q.a * t) + (1 - q.c) * exp (-q.b * t)) := by
  simp only [ApparentParams.curve]
  rw [integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
    rw [uIcc_of_le ht] at hs
    simp [hυ s hs.1]]
  simp

-- `∫₀ᵗ e^{-a(t-s)} υ(s) ds = ∫₀ᵗ e^{-b(t-s)} υ(s) ds` for all `t ≥ 0`, with `a ≠ b` and `υ`
-- continuous on `t ≥ 0`, forces `υ = 0` on `t ≥ 0`.
private theorem eq_zero_of_conv_eq {a b : ℝ} (hab : a ≠ b) {υ : ℝ → ℝ}
    (hυ : ContinuousOn υ (Ici 0)) (h : ∀ t, 0 ≤ t → conv a υ t = conv b υ t) :
    ∀ t, 0 ≤ t → υ t = 0 := by
  set R : ℝ → ℝ → ℝ := fun k => relaxation k (fun s => 1 * clamp υ s) 0 with hRdef
  have hR : ∀ k t, 0 ≤ t → R k t = conv k υ t := fun k t ht => by
    change relaxation k (fun s => 1 * clamp υ s) 0 t = conv k υ t
    rw [relaxation_const_mul, conv_clamp k υ ht]
    ring
  have hder : ∀ k t, HasDerivAt (R k) (1 * clamp υ t - k * R k t) t :=
    fun k t => hasDerivAt_rel hυ t
  have hloc : ∀ {f : ℝ → ℝ} {f' t : ℝ}, HasDerivAt f f' t → 0 < t →
      (∀ s, 0 ≤ s → f s = 0) → f' = 0 := by
    intro f f' t hf ht h0
    have hev : f =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using h0 s (le_of_lt hs)
    exact hf.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hRb : ∀ t, 0 ≤ t → R b t = 0 := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · simp [hRdef, relaxation]
    · have h0 := hloc ((hder a t).sub (hder b t)) ht fun s hs => by
        change R a s - R b s = 0
        rw [hR a s hs, hR b s hs, h s hs, sub_self]
      have hab' : R a t = R b t := by rw [hR a t ht.le, hR b t ht.le, h t ht.le]
      rw [hab'] at h0
      have h1 : (b - a) * R b t = 0 := by linear_combination h0
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd (sub_eq_zero.1 h2).symm hab
      · exact h2
  have hpos : ∀ t, 0 < t → clamp υ t = 0 := by
    intro t ht
    have h0 := hloc (hder b t) ht hRb
    rw [hRb t ht.le] at h0
    linarith
  have hclosed : IsClosed {s | clamp υ s = 0} := isClosed_eq (continuous_clamp hυ) continuous_const
  intro t ht
  have hsub := hclosed.closure_subset_iff.2 (fun s (hs : s ∈ Ioi (0 : ℝ)) => hpos s hs)
  rw [closure_Ioi] at hsub
  have h' : clamp υ t = 0 := hsub ht
  rwa [clamp_of_nonneg υ ht] at h'

-- With equal `a ≠ b`, `c` and `d`, equal forced curves under a measured input `υ ≢ 0` force
-- equal `h`.
private theorem h_eq_of_curve_eq {q q' : ApparentParams} (hab : q.a ≠ q.b) (ha : q.a = q'.a)
    (hb : q.b = q'.b) (hc : q.c = q'.c) (hd : q.d = q'.d) {υ υ' : ℝ → ℝ}
    (hυ : ContinuousOn υ (Ici 0)) (hυυ' : EqOn υ υ' (Ici 0)) (hne : ∃ t, 0 ≤ t ∧ υ t ≠ 0)
    (h : ∀ t, 0 ≤ t → q.curve υ t = q'.curve υ' t) : q.h = q'.h := by
  by_contra hh
  have hconv : ∀ t, 0 ≤ t → conv q.a υ t = conv q.b υ t := by
    intro t ht
    have hυ' : ContinuousOn υ' (Ici 0) := hυ.congr fun s hs => (hυυ' hs).symm
    have e1 := h t ht
    rw [ApparentParams.curve_eq _ (intervalIntegrable_of_continuousOn hυ ht),
      ApparentParams.curve_eq _ (intervalIntegrable_of_continuousOn hυ' ht)] at e1
    have hcv : ∀ k, conv k υ' t = conv k υ t := fun k => by
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      simp only [hυυ' hs.1]
    rw [hcv, hcv, ← ha, ← hb, ← hc, ← hd] at e1
    have e2 : (q.h - q'.h) * (conv q.a υ t - conv q.b υ t) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact absurd (sub_eq_zero.1 e3) hh
    · exact sub_eq_zero.1 e3
  obtain ⟨t, ht, hυt⟩ := hne
  exact hυt (eq_zero_of_conv_eq hab hυ hconv t ht)

end Identifiability

/-! ### Special parameter sets and the fibres of the apparent parameters -/

section Fibres

variable {p : Params}

private theorem rates_of_δ₁_eq_zero (h : p.δ₁ = 0) (hlt : p.θ₂ + p.δ₂ < p.θ₁) :
    fastRate p = p.θ₁ ∧ slowRate p = p.θ₂ + p.δ₂ := by
  have hD : disc p = (p.θ₁ - (p.θ₂ + p.δ₂)) ^ 2 := by
    simp only [disc, h]
    ring
  have hs : √(disc p) = p.θ₁ - (p.θ₂ + p.δ₂) := by rw [hD, Real.sqrt_sq (by linarith)]
  rw [fastRate_eq, slowRate_eq, hs]
  simp only [sumRate, h]
  constructor <;> ring

-- Equal `S`, `Π`, weighted rates and initial amount give equal apparent parameters.
private theorem apparent_eq_of {Y : Observation} {p' : Params} (hS : sumRate p' = sumRate p)
    (hP : prodRate p' = prodRate p) (hk : initialRate Y p' = initialRate Y p)
    (hk' : inputRate Y p' = inputRate Y p) (hd : initialAmount Y p' = initialAmount Y p) :
    apparent Y p' = apparent Y p := by
  have hD : disc p' = disc p := by rw [disc_eq, disc_eq, hS, hP]
  have ha : fastRate p' = fastRate p := by rw [fastRate_eq, fastRate_eq, hS, hD]
  have hb : slowRate p' = slowRate p := by rw [slowRate_eq, slowRate_eq, hS, hD]
  simp only [apparent, ha, hb, hk, hk', hd]

private theorem disc_eq_of {p' : Params} (hS : sumRate p' = sumRate p)
    (hP : prodRate p' = prodRate p) : disc p' = disc p := by
  rw [disc_eq, disc_eq, hS, hP]

-- Both `θ₁ + δ₁` and `θ₂ + δ₂` lie below the fast rate when `δ₁ δ₂ ≥ 0`.
private theorem le_fastRate (hδ : 0 ≤ p.δ₁ * p.δ₂) :
    p.θ₁ + p.δ₁ ≤ fastRate p ∧ p.θ₂ + p.δ₂ ≤ fastRate p := by
  have h := Real.abs_le_sqrt (x := p.θ₁ + p.δ₁ - (p.θ₂ + p.δ₂)) (y := disc p)
    (by simp only [disc]; nlinarith)
  have h1 := le_abs_self (p.θ₁ + p.δ₁ - (p.θ₂ + p.δ₂))
  have h2 := neg_abs_le (p.θ₁ + p.δ₁ - (p.θ₂ + p.δ₂))
  rw [fastRate_eq]
  simp only [sumRate]
  constructor <;> linarith

-- `χ(x) = x² - S x + Π`.
private def charPoly (p : Params) (x : ℝ) : ℝ := x ^ 2 - sumRate p * x + prodRate p

private theorem charPoly_θ₁ : charPoly p p.θ₁ = p.δ₁ * (p.θ₂ - p.θ₁) := by
  simp only [charPoly, sumRate, prodRate]
  ring

private theorem charPoly_θ₂ : charPoly p p.θ₂ = p.δ₂ * (p.θ₁ - p.θ₂) := by
  simp only [charPoly, sumRate, prodRate]
  ring

-- With `θ₂ < θ₁`, the parameter set with `θ₂` moved to `τ` and the same apparent parameters
-- for `E`.
private noncomputable def moveθ₂ (p : Params) (τ : ℝ) : Params where
  θ₁ := p.θ₁
  θ₂ := τ
  δ₁ := p.δ₁ * (p.θ₁ - p.θ₂) / (p.θ₁ - τ)
  δ₂ := charPoly p τ / (p.θ₁ - τ)
  ω := p.ω
  ρ := (initialRate .total p - τ) / (p.θ₁ - τ)
  η := (inputRate .total p - τ) / (p.θ₁ - τ)

-- With `θ₁ < θ₂`, the parameter set with `θ₁` moved to `σ`.
private noncomputable def moveθ₁ (p : Params) (σ : ℝ) : Params where
  θ₁ := σ
  θ₂ := p.θ₂
  δ₁ := charPoly p σ / (p.θ₂ - σ)
  δ₂ := p.δ₂ * (p.θ₂ - p.θ₁) / (p.θ₂ - σ)
  ω := p.ω
  ρ := (p.θ₂ - initialRate .total p) / (p.θ₂ - σ)
  η := (p.θ₂ - inputRate .total p) / (p.θ₂ - σ)

private theorem mem_fibre_moveθ₂ (hp : Nondegenerate .total p) (hlt : p.θ₂ < p.θ₁) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.θ₂) :
    Nondegenerate .total (moveθ₂ p τ) ∧ apparent .total (moveθ₂ p τ) = apparent .total p := by
  obtain ⟨hs, hD, -⟩ := hp
  obtain ⟨hτ0, hτ2⟩ := hτ
  have hne : p.θ₁ - τ ≠ 0 := by linarith
  have hpos : 0 < p.θ₁ - τ := by linarith
  have hS : sumRate (moveθ₂ p τ) = sumRate p := by
    simp only [sumRate, moveθ₂, charPoly, prodRate]
    field_simp
    ring
  have hP : prodRate (moveθ₂ p τ) = prodRate p := by
    simp only [sumRate, moveθ₂, charPoly, prodRate]
    field_simp
    ring
  have hχ : 0 ≤ charPoly p τ := by
    have h1 : charPoly p τ = charPoly p p.θ₂ + (τ - p.θ₂) * (τ + p.θ₂ - sumRate p) := by
      simp only [charPoly]
      ring
    have h2 : τ + p.θ₂ - sumRate p < 0 := by
      simp only [sumRate]
      linarith [hs.δ₁_nonneg, hs.δ₂_nonneg]
    rw [h1, charPoly_θ₂]
    have := mul_nonneg hs.δ₂_nonneg (sub_nonneg.2 hlt.le)
    nlinarith
  have hk : initialRate .total p - τ = p.θ₂ - τ + p.ρ * (p.θ₁ - p.θ₂) := by
    simp only [initialRate]
    ring
  refine ⟨⟨⟨hs.θ₁_pos, hτ0, ?_, div_nonneg hχ hpos.le, hs.ω_pos, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact div_nonneg (mul_nonneg hs.δ₁_nonneg (sub_nonneg.2 hlt.le)) hpos.le
  · simp only [moveθ₂]
    rw [hk]
    exact div_pos (by nlinarith [hs.ρ_pos]) hpos
  · simp only [moveθ₂]
    rw [hk, div_le_one hpos]
    nlinarith [hs.ρ_le_one]
  · change 0 < disc (moveθ₂ p τ)
    rw [disc_eq_of hS hP]
    exact hD
  · simp only [moveθ₂]
    exact ne_of_gt (by linarith)
  · refine apparent_eq_of hS hP ?_ ?_ rfl
    · simp only [moveθ₂, initialRate]
      field_simp
      ring
    · simp only [moveθ₂, inputRate]
      field_simp
      ring

private theorem mem_fibre_moveθ₁ (hp : Nondegenerate .total p) (hlt : p.θ₁ < p.θ₂) {σ : ℝ}
    (hσ : σ ∈ Ioo 0 p.θ₁) :
    Nondegenerate .total (moveθ₁ p σ) ∧ apparent .total (moveθ₁ p σ) = apparent .total p := by
  obtain ⟨hs, hD, -⟩ := hp
  obtain ⟨hσ0, hσ1⟩ := hσ
  have hne : p.θ₂ - σ ≠ 0 := by linarith
  have hpos : 0 < p.θ₂ - σ := by linarith
  have hS : sumRate (moveθ₁ p σ) = sumRate p := by
    simp only [sumRate, moveθ₁, charPoly, prodRate]
    field_simp
    ring
  have hP : prodRate (moveθ₁ p σ) = prodRate p := by
    simp only [sumRate, moveθ₁, charPoly, prodRate]
    field_simp
    ring
  have hχ : 0 ≤ charPoly p σ := by
    have h1 : charPoly p σ = charPoly p p.θ₁ + (σ - p.θ₁) * (σ + p.θ₁ - sumRate p) := by
      simp only [charPoly]
      ring
    have h2 : σ + p.θ₁ - sumRate p < 0 := by
      simp only [sumRate]
      linarith [hs.δ₁_nonneg, hs.δ₂_nonneg]
    rw [h1, charPoly_θ₁]
    have := mul_nonneg hs.δ₁_nonneg (sub_nonneg.2 hlt.le)
    nlinarith
  have hk : p.θ₂ - initialRate .total p = p.ρ * (p.θ₂ - p.θ₁) := by
    simp only [initialRate]
    ring
  refine ⟨⟨⟨hσ0, hs.θ₂_pos, div_nonneg hχ hpos.le, ?_, hs.ω_pos, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact div_nonneg (mul_nonneg hs.δ₂_nonneg (sub_nonneg.2 hlt.le)) hpos.le
  · simp only [moveθ₁]
    rw [hk]
    exact div_pos (mul_pos hs.ρ_pos (by linarith)) hpos
  · simp only [moveθ₁]
    rw [hk, div_le_one hpos]
    nlinarith [hs.ρ_le_one]
  · change 0 < disc (moveθ₁ p σ)
    rw [disc_eq_of hS hP]
    exact hD
  · simp only [moveθ₁]
    exact ne_of_lt (by linarith)
  · refine apparent_eq_of hS hP ?_ ?_ rfl
    · simp only [moveθ₁, initialRate]
      field_simp
      ring
    · simp only [moveθ₁, inputRate]
      field_simp
      ring

-- With `E₁` observed, the parameter set that rescales the resistant compartment by `1 / l`.
private noncomputable def scaleResistant (p : Params) (l : ℝ) : Params where
  θ₁ := p.θ₁ + p.δ₁ - p.δ₁ / l
  θ₂ := p.θ₂ + p.δ₂ - l * p.δ₂
  δ₁ := p.δ₁ / l
  δ₂ := l * p.δ₂
  ω := (l * p.ρ + 1 - p.ρ) * p.ω / l
  ρ := l * p.ρ / (l * p.ρ + 1 - p.ρ)
  η := l * p.η / (l * p.η + 1 - p.η)

private theorem mem_fibre_scaleResistant (hp : Nondegenerate .labile p) (hη : 0 < p.η)
    (hη1 : p.η ≤ 1) {l : ℝ} (hl : l ∈ Ioo 1 (1 + p.θ₂ / p.δ₂)) :
    (Nondegenerate .labile (scaleResistant p l) ∧
      (Observation.labile = .labile → 0 < (scaleResistant p l).η ∧
        (scaleResistant p l).η ≤ 1)) ∧
      apparent .labile (scaleResistant p l) = apparent .labile p := by
  obtain ⟨hs, hD, hδ₂⟩ := hp
  obtain ⟨hl1, hl2⟩ := hl
  have hδ₂pos : 0 < p.δ₂ := lt_of_le_of_ne hs.δ₂_nonneg (Ne.symm hδ₂)
  have hl0 : 0 < l := by linarith
  have hlne : l ≠ 0 := hl0.ne'
  have hρd : 0 < l * p.ρ + 1 - p.ρ := by nlinarith [hs.ρ_pos, hs.ρ_le_one]
  have hηd : 0 < l * p.η + 1 - p.η := by nlinarith
  have hθ₂ : l * p.δ₂ < p.θ₂ + p.δ₂ := by
    have := (lt_div_iff₀ hδ₂pos).1 (by linarith : l - 1 < p.θ₂ / p.δ₂)
    linarith
  have hδ₁l : p.δ₁ / l ≤ p.δ₁ := div_le_self hs.δ₁_nonneg hl1.le
  have hS : sumRate (scaleResistant p l) = sumRate p := by
    simp only [sumRate, scaleResistant]
    ring
  have hP : prodRate (scaleResistant p l) = prodRate p := by
    simp only [prodRate, scaleResistant]
    field_simp
    ring
  have hρne : p.ρ ≠ 0 := hs.ρ_pos.ne'
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [scaleResistant]
    linarith [hs.θ₁_pos]
  · simp only [scaleResistant]
    linarith
  · exact div_nonneg hs.δ₁_nonneg hl0.le
  · exact mul_nonneg hl0.le hs.δ₂_nonneg
  · exact div_pos (mul_pos hρd hs.ω_pos) hl0
  · exact div_pos (mul_pos hl0 hs.ρ_pos) hρd
  · simp only [scaleResistant]
    rw [div_le_one hρd]
    linarith [hs.ρ_le_one]
  · change 0 < disc (scaleResistant p l)
    rw [disc_eq_of hS hP]
    exact hD
  · exact mul_ne_zero hlne hδ₂
  · exact div_pos (mul_pos hl0 hη) hηd
  · simp only [scaleResistant]
    rw [div_le_one hηd]
    linarith
  · refine apparent_eq_of hS hP ?_ ?_ ?_
    · simp only [scaleResistant, initialRate]
      field_simp
      ring
    · simp only [scaleResistant, inputRate]
      field_simp
      ring
    · simp only [scaleResistant, initialAmount]
      field_simp

-- A parameter set nondegenerate for `Y`, with `0 < η ≤ 1` if `Y = E₁`, shares its apparent
-- parameters with infinitely many such parameter sets.
private theorem infinite_fibre {Y : Observation} (hp : Nondegenerate Y p)
    (hη : Y = .labile → 0 < p.η ∧ p.η ≤ 1) :
    {p' | Nondegenerate Y p' ∧ (Y = .labile → 0 < p'.η ∧ p'.η ≤ 1) ∧
      apparent Y p' = apparent Y p}.Infinite := by
  cases Y with
  | total =>
    have hne : p.θ₁ ≠ p.θ₂ := hp.2.2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine Set.infinite_of_injOn_mapsTo (f := moveθ₁ p) (s := Ioo 0 p.θ₁) ?_ ?_
        (Ioo_infinite hp.1.θ₁_pos)
      · intro x _ y _ hxy
        simpa [moveθ₁] using congrArg Params.θ₁ hxy
      · intro σ hσ
        obtain ⟨h1, h2⟩ := mem_fibre_moveθ₁ hp hlt hσ
        exact ⟨h1, fun h => (by cases h), h2⟩
    · refine Set.infinite_of_injOn_mapsTo (f := moveθ₂ p) (s := Ioo 0 p.θ₂) ?_ ?_
        (Ioo_infinite hp.1.θ₂_pos)
      · intro x _ y _ hxy
        simpa [moveθ₂] using congrArg Params.θ₂ hxy
      · intro τ hτ
        obtain ⟨h1, h2⟩ := mem_fibre_moveθ₂ hp hlt hτ
        exact ⟨h1, fun h => (by cases h), h2⟩
  | labile =>
    obtain ⟨hη0, hη1⟩ := hη rfl
    have hδ₂ : p.δ₂ ≠ 0 := hp.2.2
    have hδ₂pos : 0 < p.δ₂ := lt_of_le_of_ne hp.1.δ₂_nonneg (Ne.symm hδ₂)
    have hlt : (1 : ℝ) < 1 + p.θ₂ / p.δ₂ := by
      have := div_pos hp.1.θ₂_pos hδ₂pos
      linarith
    refine Set.infinite_of_injOn_mapsTo (f := scaleResistant p)
      (s := Ioo 1 (1 + p.θ₂ / p.δ₂)) ?_ ?_ (Ioo_infinite hlt)
    · intro x _ y _ hxy
      have h := congrArg Params.δ₂ hxy
      simp only [scaleResistant] at h
      exact mul_right_cancel₀ hδ₂ h
    · intro l hl
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_fibre_scaleResistant hp hη0 hη1 hl
      exact ⟨h1, h2, h3⟩

-- Every `(a, b, c, d, h)` with `a > b > 0`, `0 < c ≤ 1` and `d > 0` is the apparent parameter set
-- of `E` for a population-heterogeneity parameter set.
private theorem exists_total_of_apparent {q : ApparentParams} (hab : q.b < q.a) (hb : 0 < q.b)
    (hc : 0 < q.c) (hc1 : q.c ≤ 1) (hd : 0 < q.d) :
    ∃ p, Nondegenerate .total p ∧ apparent .total p = q := by
  obtain ⟨a, b, c, d, h⟩ := q
  simp only at hab hb hc hc1 hd
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab.ne'
  refine ⟨⟨a, b, 0, 0, d, c, h⟩, ⟨⟨by linarith, hb, le_rfl, le_rfl, hd, hc, hc1⟩, ?_, hab.ne'⟩,
    ?_⟩
  · change 0 < (a + 0 - b - 0) ^ 2 + 4 * 0 * 0
    nlinarith
  · obtain ⟨ha, hb'⟩ := rates_of_δ₁_eq_zero (p := ⟨a, b, 0, 0, d, c, h⟩) rfl
      (by simp only; linarith)
    simp only [apparent, ha, hb', initialRate, inputRate, initialAmount, add_zero,
      ApparentParams.mk.injEq, true_and]
    constructor <;> field_simp <;> ring

-- Every `(a, b, c, d, h)` with `a > b > 0`, `c ≤ 1`, `d > 0` and `h ≤ 1` is the apparent
-- parameter set of `E₁` for a parameter set with `δ₁ = 0`, `δ₂ ≠ 0` and `0 < η ≤ 1`.
private theorem exists_labile_of_apparent {q : ApparentParams} (hab : q.b < q.a) (hb : 0 < q.b)
    (hc : q.c ≤ 1) (hd : 0 < q.d) (hh : q.h ≤ 1) :
    ∃ p, Nondegenerate .labile p ∧ (0 < p.η ∧ p.η ≤ 1) ∧ apparent .labile p = q := by
  obtain ⟨a, b, c, d, h⟩ := q
  simp only at hab hb hc hd hh
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab.ne'
  have hρd : 0 < b / 2 + (1 - c) * (a - b) := by nlinarith
  have hηd : 0 < b / 2 + (1 - h) * (a - b) := by nlinarith
  set ρ := b / 2 / (b / 2 + (1 - c) * (a - b)) with hρ
  set η := b / 2 / (b / 2 + (1 - h) * (a - b)) with hη
  have hρ0 : 0 < ρ := div_pos (by linarith) hρd
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hρd]
    nlinarith
  have hη0 : 0 < η := div_pos (by linarith) hηd
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hηd]
    nlinarith
  refine ⟨⟨a, b / 2, 0, b / 2, d / ρ, ρ, η⟩,
    ⟨⟨by linarith, by linarith, le_rfl, by linarith, div_pos hd hρ0, hρ0, hρ1⟩, ?_, ?_⟩,
    ⟨hη0, hη1⟩, ?_⟩
  · change 0 < (a + 0 - b / 2 - b / 2) ^ 2 + 4 * 0 * (b / 2)
    nlinarith
  · change b / 2 ≠ 0
    linarith
  · obtain ⟨ha, hb'⟩ := rates_of_δ₁_eq_zero (p := ⟨a, b / 2, 0, b / 2, d / ρ, ρ, η⟩) rfl
      (by simp only; linarith)
    simp only [apparent, ha, hb', initialRate, inputRate, initialAmount, add_zero, add_halves,
      ApparentParams.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ]
      field_simp
      ring
    · field_simp
    · rw [hη]
      field_simp
      ring

-- The apparent parameters of `E` for a parameter set nondegenerate for `E` with `0 ≤ η ≤ 1` are
-- those of `E₁` for a parameter set nondegenerate for `E₁` with `0 < η ≤ 1`.
private theorem exists_labile_twin (hp : Nondegenerate .total p) (hη0 : 0 ≤ p.η)
    (hη1 : p.η ≤ 1) :
    ∃ p', Nondegenerate .labile p' ∧ (0 < p'.η ∧ p'.η ≤ 1) ∧
      apparent .labile p' = apparent .total p := by
  obtain ⟨hs, hD, -⟩ := hp
  have hab := slowRate_lt_fastRate hD
  have hb := slowRate_pos hs
  obtain ⟨hP, hQ⟩ := le_fastRate (mul_nonneg hs.δ₁_nonneg hs.δ₂_nonneg)
  have hθ₁ : p.θ₁ ≤ fastRate p := by linarith [hs.δ₁_nonneg]
  have hθ₂ : p.θ₂ ≤ fastRate p := by linarith [hs.δ₂_nonneg]
  refine exists_labile_of_apparent (q := apparent .total p) hab hb ?_ hs.ω_pos ?_
  · change (initialRate .total p - slowRate p) / (fastRate p - slowRate p) ≤ 1
    rw [div_le_one (sub_pos.2 hab)]
    simp only [initialRate]
    nlinarith [hs.ρ_pos, hs.ρ_le_one]
  · change (inputRate .total p - slowRate p) / (fastRate p - slowRate p) ≤ 1
    rw [div_le_one (sub_pos.2 hab)]
    simp only [inputRate]
    nlinarith

private theorem hasDerivAt_mul_exp (c k t : ℝ) :
    HasDerivAt (fun t => c * exp (k * t)) (c * (k * exp (k * t))) t := by
  have h := ((hasDerivAt_id' t).const_mul k).exp.const_mul c
  convert h using 1
  ring

-- The first example: `θ₁ = 2`, `ρ = 1`, `δ₁ = δ₂ = 0`, no input.
private theorem isSolution_example₁ (θ₂ ω η : ℝ) :
    IsSolution ⟨2, θ₂, 0, 0, ω, 1, η⟩ 0 (fun t => ω * exp (-2 * t)) fun _ => 0 := by
  refine ⟨by simp, by simp, fun t _ => ?_, fun t _ => ?_⟩
  · refine HasDerivAt.hasDerivWithinAt ?_
    convert hasDerivAt_mul_exp ω (-2) t using 1
    simp only [Pi.zero_apply]
    ring
  · refine HasDerivAt.hasDerivWithinAt ?_
    convert hasDerivAt_const t (0 : ℝ) using 1
    simp

-- The second example: population heterogeneity with input `e^{-2t}`.
private theorem isSolution_example₂ {θ₁ ρ η α : ℝ} (hα : α = ρ * 2) (hη₁ : η = (θ₁ - 2) * α)
    (hη₂ : η = 1 - α) :
    IsSolution ⟨θ₁, 1, 0, 0, 2, ρ, η⟩ (fun t => exp (-2 * t)) (fun t => α * exp (-2 * t))
      fun t => 2 * exp (-1 * t) - α * exp (-2 * t) := by
  refine ⟨by simp [hα], ?_, fun t _ => ?_, fun t _ => ?_⟩
  · simp only [mul_zero, exp_zero, mul_one]
    linarith
  · refine HasDerivAt.hasDerivWithinAt ?_
    convert hasDerivAt_mul_exp α (-2) t using 1
    rw [hη₁]
    ring
  · refine HasDerivAt.hasDerivWithinAt ?_
    convert (hasDerivAt_mul_exp 2 (-1) t).sub (hasDerivAt_mul_exp α (-2) t) using 1
    rw [hη₂]
    ring

end Fibres

/-! ### The page -/

section Page

private theorem ApparentParams.curve_congr (q : ApparentParams) {υ υ' : ℝ → ℝ}
    (h : EqOn υ υ' (Ici 0)) {t : ℝ} (ht : 0 ≤ t) : q.curve υ t = q.curve υ' t := by
  simp only [ApparentParams.curve]
  congr 1
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [h hs.1]

private theorem measuredInput_zero (Y : Observation) (p : Params) (s : ℝ) :
    Y.measuredInput p 0 s = 0 := by
  cases Y <;> simp [Observation.measuredInput]

private theorem continuousOn_measuredInput (Y : Observation) (p : Params) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) : ContinuousOn (Y.measuredInput p u) (Ici 0) := by
  cases Y
  · exact hu
  · exact continuousOn_const.mul hu

private theorem initialAmount_pos {Y : Observation} {p : Params} (hs : p.Standing) :
    0 < initialAmount Y p := by
  cases Y
  · exact hs.ω_pos
  · exact mul_pos hs.ρ_pos hs.ω_pos

-- Proposition 1's formula under its hypotheses.
private theorem curve_eq {Y : Observation} {p : Params} (hp : Nondegenerate Y p) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0))
    (hη : Y = .labile → (∃ t, 0 ≤ t ∧ u t ≠ 0) → 0 < p.η ∧ p.η ≤ 1)
    {E₁ E₂ : ℝ → ℝ} (h : IsSolution p u E₁ E₂) {t : ℝ} (ht : 0 ≤ t) :
    Y.curve E₁ E₂ t = (apparent Y p).curve (Y.measuredInput p u) t := by
  refine curve_eq_of_isSolution hp.2.1 hp.1.ρ_pos.ne' hu (fun hY => ?_) h ht
  by_cases hne : ∃ t, 0 ≤ t ∧ u t ≠ 0
  · exact Or.inl (hη hY hne).1.ne'
  · refine Or.inr fun t ht => ?_
    by_contra h
    exact hne ⟨t, ht, h⟩

-- The unforced curve is the free response.
private theorem curve_eq_unforced {Y : Observation} {p : Params} (hp : Nondegenerate Y p)
    {E₁ E₂ : ℝ → ℝ} (h : IsSolution p 0 E₁ E₂) {t : ℝ} (ht : 0 ≤ t) :
    Y.curve E₁ E₂ t = (apparent Y p).d * ((apparent Y p).c * exp (-(apparent Y p).a * t) +
      (1 - (apparent Y p).c) * exp (-(apparent Y p).b * t)) := by
  rw [curve_eq hp continuousOn_const (fun _ ⟨s, _, hs⟩ => absurd rfl hs) h ht]
  exact ApparentParams.curve_of_eqOn_zero _ ht fun s _ => measuredInput_zero Y p s

/-- **Two-compartment biphasic decay: biphasic form and identifiable combinations.** Let `p`
range over parameter sets `(θ₁, θ₂, δ₁, δ₂, ω, ρ, η)` (`Params`), inputs `u` over functions
continuous on `t ≥ 0`, and solutions over pairs `(E₁, E₂)` with `IsSolution p u E₁ E₂`. For an
observation `Y`, the total population `E = E₁ + E₂` with measured input `υ = u`, or the labile
population `E₁` with `υ = η u` (`Observation.curve`, `Observation.measuredInput`), write
`(a, b, c, d, h) = apparent Y p`, and call `p` nondegenerate for `Y` (`Nondegenerate Y p`) when
`θ₁, θ₂ > 0`, `δ₁, δ₂ ≥ 0`, `ω > 0`, `0 < ρ ≤ 1`, the system matrix `M` with rows
`(-(θ₁ + δ₁), δ₂)` and `(δ₁, -(θ₂ + δ₂))` has distinct eigenvalues,
`(θ₁ + δ₁ - θ₂ - δ₂) ^ 2 + 4 δ₁ δ₂ > 0`, and `θ₁ ≠ θ₂` if `Y = E`, `δ₂ ≠ 0` if `Y = E₁`. Then:

1. *The model.* For every `p` and `u` there is a solution, and two solutions agree on `t ≥ 0`.
2. *Proposition 1.* If `p` is nondegenerate for `Y`, then `a > b > 0`,
   `a + b = θ₁ + θ₂ + δ₁ + δ₂`, `a b = (θ₁ + δ₁)(θ₂ + δ₂) - δ₁ δ₂`, and the complex eigenvalues of
   `M` are exactly `-a` and `-b`; `d = ω` and `c a + (1 - c) b = ρ θ₁ + (1 - ρ) θ₂` if `Y = E`, and
   `d = ρ ω` and `c a + (1 - c) b = θ₁ + δ₁ + δ₂ (1 - 1 / ρ)` if `Y = E₁`. For every input, with
   `0 < η ≤ 1` if `Y = E₁` and `u` is not zero on `t ≥ 0`, every solution's observed curve
   equals the biphasic form `ApparentParams.curve` of `(a, b, c, d, h)` and `υ` at every `t ≥ 0`.
3. *Proposition 2.* Let `p` and `p'` be nondegenerate for `Y`, with apparent parameters
   `(a, b, c, d, h)` and `(a', b', c', d', h')`, and let `c ∉ {0, 1}`. If solutions for `p` and
   `p'` without input (`u = 0`) have the same observed curve on `t ≥ 0`, then `a' = a`, `b' = b`,
   `c' = c` and `d' = d`. If `a' = a`, `b' = b`, `c' = c` and `d' = d`, with `0 < η, η' ≤ 1` if
   `Y = E₁`, and inputs `u` for `p` and `u'` for `p'` have the same measured input on `t ≥ 0`,
   not zero there, then solutions with the same observed curve on `t ≥ 0` have `h' = h`.
4. *First example.* For `θ₁ = 2`, `ρ = 1`, `δ₁ = δ₂ = 0` and `u = 0`, every solution has
   `E(t) = ω e^{-2t}` for `t ≥ 0`, whatever `θ₂`, `ω` and `η`; for `0 < θ₂ < 2` and `ω > 0` this
   parameter set is nondegenerate for `E`, with `(a, b, c, d, h) = (2, θ₂, 1, ω, η)`.
5. *Second example (population heterogeneity).* With `u(t) = e^{-2t}`, which is continuous and
   positive, the parameter sets `(3, 1, 0, 0, 2, 1/4, 1/2)` and `(4, 1, 0, 0, 2, 1/6, 2/3)` are
   nondegenerate for `E`, with apparent parameters `(3, 1, 1/4, 2, 1/2)` and
   `(4, 1, 1/6, 2, 2/3)`, and every solution for either has `E(t) = 2 e^{-t}` for `t ≥ 0`.
6. *Proposition 3.* If `p` is nondegenerate for `Y`, with `0 < η ≤ 1` if `Y = E₁`, then
   infinitely many parameter sets that are nondegenerate for `Y`, with `0 < η ≤ 1` if `Y = E₁`,
   have the apparent parameters of `p`. If `p` and `p'` are nondegenerate for `Y`, then equal
   `a, b, c, d` give the same observed curve on `t ≥ 0` for all solutions without input, and
   equal apparent parameters, with `0 < η, η' ≤ 1` if `Y = E₁`, give the same observed curve on
   `t ≥ 0` for all solutions with inputs `u` for `p` and `u'` for `p'` that have the same
   measured input on `t ≥ 0`. Every `(a, b, c, d, h)` with `a > b > 0`, `0 < c < 1`, `d > 0` and
   `0 < h < 1` is `apparent Y p` for some `p` nondegenerate for `Y`, with `0 < η ≤ 1` if
   `Y = E₁`.
7. *Proposition 4.* If `p` is nondegenerate for `E`, `0 ≤ η ≤ 1`, and `u ≥ 0` on `t ≥ 0`, then
   there are parameters `p'` nondegenerate for `E₁` with `0 < η' ≤ 1` and an input `u'`,
   continuous and nonnegative on `t ≥ 0`, with measured input `η' u' = u` on `t ≥ 0`, such that
   the total population of every solution for `(p, u)` equals the labile population of every
   solution for `(p', u')` on `t ≥ 0`. In particular, for every measured input `υ`, continuous
   and nonnegative on `t ≥ 0`, some `p` nondegenerate for `E` with input `υ` has such a `(p', u')`.

Source: A. F. Brouwer, M. C. Eisenberg, J. V. Remais, P. A. Collender, R. Meza and
J. N. Eisenberg, Environmental Science & Technology 51(4) (2017), 2186–2196: Eq. (4) (the
model); Proposition 1 with Eqs. (5)–(9) (item 2, stated there "except for degenerate parameter
combinations", with the degenerate cases `θ₁ = θ₂` for `E` and `δ₂ = 0` for `E₁` in the paragraphs
after it), with `a + b`, `a b` and `c a + (1 - c) b` as in Proposition 3 and the paragraph after
Eq. (9); Proposition 2 (identifiability of `a, b, c, d, h`); Proposition 3 and its take-away (six
parameters, seven with a known input, against four, five, pieces of information); Proposition 4
with Example 2. Original to this formalization: item 1, the eigenvalue clause, the conditions of
distinct eigenvalues and `c ∉ {0, 1}`, the split of Proposition 2 into `a, b, c, d` from
unforced curves and `h` from forced ones, items 4 and 5, the readings of "unidentifiable" as
infinitely many parameter sets with the same apparent parameters, of "independent combinations"
as apparent parameters filling an open set, and of "cannot be determined" as item 7, and the
continuity of the inputs. -/
theorem biphasic_decay_identifiability :
    -- the model is well posed for inputs continuous on `t ≥ 0`
    (∀ (p : Params) (u : ℝ → ℝ), ContinuousOn u (Ici 0) →
      (∃ E₁ E₂, IsSolution p u E₁ E₂) ∧
        ∀ E₁ E₂ F₁ F₂, IsSolution p u E₁ E₂ → IsSolution p u F₁ F₂ →
          EqOn E₁ F₁ (Ici 0) ∧ EqOn E₂ F₂ (Ici 0)) ∧
    -- Proposition 1
    (∀ (Y : Observation) (p : Params), Nondegenerate Y p →
      let q := apparent Y p
      q.b < q.a ∧ 0 < q.b ∧ q.a + q.b = p.θ₁ + p.θ₂ + p.δ₁ + p.δ₂ ∧
        q.a * q.b = (p.θ₁ + p.δ₁) * (p.θ₂ + p.δ₂) - p.δ₁ * p.δ₂ ∧
        spectrum ℂ ((systemMatrix p).map (algebraMap ℝ ℂ)) = {-(q.a : ℂ), -(q.b : ℂ)} ∧
        (Y = .total → q.d = p.ω ∧ q.c * q.a + (1 - q.c) * q.b = p.ρ * p.θ₁ + (1 - p.ρ) * p.θ₂) ∧
        (Y = .labile → q.d = p.ρ * p.ω ∧
          q.c * q.a + (1 - q.c) * q.b = p.θ₁ + p.δ₁ + p.δ₂ * (1 - 1 / p.ρ)) ∧
        ∀ u : ℝ → ℝ, ContinuousOn u (Ici 0) →
          (Y = .labile → (∃ t, 0 ≤ t ∧ u t ≠ 0) → 0 < p.η ∧ p.η ≤ 1) →
          ∀ E₁ E₂, IsSolution p u E₁ E₂ → ∀ t, 0 ≤ t →
            Y.curve E₁ E₂ t = q.curve (Y.measuredInput p u) t) ∧
    -- Proposition 2
    (∀ (Y : Observation) (p p' : Params), Nondegenerate Y p → Nondegenerate Y p' →
      let q := apparent Y p
      let q' := apparent Y p'
      q.c ≠ 0 → q.c ≠ 1 →
      (∀ E₁ E₂ F₁ F₂, IsSolution p 0 E₁ E₂ → IsSolution p' 0 F₁ F₂ →
        EqOn (Y.curve E₁ E₂) (Y.curve F₁ F₂) (Ici 0) →
          q'.a = q.a ∧ q'.b = q.b ∧ q'.c = q.c ∧ q'.d = q.d) ∧
      (q'.a = q.a → q'.b = q.b → q'.c = q.c → q'.d = q.d →
        (Y = .labile → 0 < p.η ∧ p.η ≤ 1 ∧ 0 < p'.η ∧ p'.η ≤ 1) →
        ∀ u u' : ℝ → ℝ, ContinuousOn u (Ici 0) → ContinuousOn u' (Ici 0) →
          EqOn (Y.measuredInput p u) (Y.measuredInput p' u') (Ici 0) →
          (∃ t, 0 ≤ t ∧ Y.measuredInput p u t ≠ 0) →
          ∀ E₁ E₂ F₁ F₂, IsSolution p u E₁ E₂ → IsSolution p' u' F₁ F₂ →
            EqOn (Y.curve E₁ E₂) (Y.curve F₁ F₂) (Ici 0) → q'.h = q.h)) ∧
    -- the first example after Proposition 2
    (∀ θ₂ ω η : ℝ,
      (∀ E₁ E₂, IsSolution ⟨2, θ₂, 0, 0, ω, 1, η⟩ 0 E₁ E₂ → ∀ t, 0 ≤ t →
        E₁ t + E₂ t = ω * exp (-2 * t)) ∧
      (0 < θ₂ → θ₂ < 2 → 0 < ω → Nondegenerate .total ⟨2, θ₂, 0, 0, ω, 1, η⟩ ∧
        apparent .total ⟨2, θ₂, 0, 0, ω, 1, η⟩ = ⟨2, θ₂, 1, ω, η⟩)) ∧
    -- the second example after Proposition 2
    (let u : ℝ → ℝ := fun t => exp (-2 * t)
     let p₁ : Params := ⟨3, 1, 0, 0, 2, 1 / 4, 1 / 2⟩
     let p₂ : Params := ⟨4, 1, 0, 0, 2, 1 / 6, 2 / 3⟩
     (Continuous u ∧ ∀ t, 0 < u t) ∧ Nondegenerate .total p₁ ∧ Nondegenerate .total p₂ ∧
       apparent .total p₁ = ⟨3, 1, 1 / 4, 2, 1 / 2⟩ ∧
       apparent .total p₂ = ⟨4, 1, 1 / 6, 2, 2 / 3⟩ ∧
       (∀ E₁ E₂, IsSolution p₁ u E₁ E₂ → ∀ t, 0 ≤ t → E₁ t + E₂ t = 2 * exp (-t)) ∧
       (∀ E₁ E₂, IsSolution p₂ u E₁ E₂ → ∀ t, 0 ≤ t → E₁ t + E₂ t = 2 * exp (-t))) ∧
    -- Proposition 3
    (∀ (Y : Observation) (p : Params), Nondegenerate Y p →
      (Y = .labile → 0 < p.η ∧ p.η ≤ 1) →
      {p' | Nondegenerate Y p' ∧ (Y = .labile → 0 < p'.η ∧ p'.η ≤ 1) ∧
        apparent Y p' = apparent Y p}.Infinite) ∧
    (∀ (Y : Observation) (p p' : Params), Nondegenerate Y p → Nondegenerate Y p' →
      let q := apparent Y p
      let q' := apparent Y p'
      (q'.a = q.a → q'.b = q.b → q'.c = q.c → q'.d = q.d →
        ∀ E₁ E₂ F₁ F₂, IsSolution p 0 E₁ E₂ → IsSolution p' 0 F₁ F₂ →
          EqOn (Y.curve E₁ E₂) (Y.curve F₁ F₂) (Ici 0)) ∧
      (q' = q → (Y = .labile → 0 < p.η ∧ p.η ≤ 1 ∧ 0 < p'.η ∧ p'.η ≤ 1) →
        ∀ u u' : ℝ → ℝ, ContinuousOn u (Ici 0) → ContinuousOn u' (Ici 0) →
          EqOn (Y.measuredInput p u) (Y.measuredInput p' u') (Ici 0) →
          ∀ E₁ E₂ F₁ F₂, IsSolution p u E₁ E₂ → IsSolution p' u' F₁ F₂ →
            EqOn (Y.curve E₁ E₂) (Y.curve F₁ F₂) (Ici 0))) ∧
    (∀ (Y : Observation) (q : ApparentParams), q.b < q.a → 0 < q.b → 0 < q.c → q.c < 1 →
      0 < q.d → 0 < q.h → q.h < 1 →
      ∃ p, Nondegenerate Y p ∧ (Y = .labile → 0 < p.η ∧ p.η ≤ 1) ∧ apparent Y p = q) ∧
    -- Proposition 4
    (∀ (p : Params) (u : ℝ → ℝ), Nondegenerate .total p → 0 ≤ p.η → p.η ≤ 1 →
      ContinuousOn u (Ici 0) → (∀ t, 0 ≤ t → 0 ≤ u t) →
      ∃ (p' : Params) (u' : ℝ → ℝ), Nondegenerate .labile p' ∧ 0 < p'.η ∧ p'.η ≤ 1 ∧
        ContinuousOn u' (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ u' t) ∧
        EqOn (Observation.labile.measuredInput p' u') u (Ici 0) ∧
        ∀ E₁ E₂ F₁ F₂, IsSolution p u E₁ E₂ → IsSolution p' u' F₁ F₂ →
          EqOn (Observation.total.curve E₁ E₂) (Observation.labile.curve F₁ F₂) (Ici 0)) ∧
    (∀ υ : ℝ → ℝ, ContinuousOn υ (Ici 0) → (∀ t, 0 ≤ t → 0 ≤ υ t) →
      ∃ (p p' : Params) (u' : ℝ → ℝ), Nondegenerate .total p ∧ Nondegenerate .labile p' ∧
        0 < p'.η ∧ p'.η ≤ 1 ∧ ContinuousOn u' (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ u' t) ∧
        EqOn (Observation.labile.measuredInput p' u') υ (Ici 0) ∧
        ∀ E₁ E₂ F₁ F₂, IsSolution p υ E₁ E₂ → IsSolution p' u' F₁ F₂ →
          EqOn (Observation.total.curve E₁ E₂) (Observation.labile.curve F₁ F₂) (Ici 0)) := by
  -- Proposition 4, every `E`-scenario has an `E₁`-twin
  have twin : ∀ (p : Params) (u : ℝ → ℝ), Nondegenerate .total p → 0 ≤ p.η → p.η ≤ 1 →
      ContinuousOn u (Ici 0) → (∀ t, 0 ≤ t → 0 ≤ u t) →
      ∃ (p' : Params) (u' : ℝ → ℝ), Nondegenerate .labile p' ∧ 0 < p'.η ∧ p'.η ≤ 1 ∧
        ContinuousOn u' (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ u' t) ∧
        EqOn (Observation.labile.measuredInput p' u') u (Ici 0) ∧
        ∀ E₁ E₂ F₁ F₂, IsSolution p u E₁ E₂ → IsSolution p' u' F₁ F₂ →
          EqOn (Observation.total.curve E₁ E₂) (Observation.labile.curve F₁ F₂) (Ici 0) := by
    intro p u hp hη0 hη1 hu hu0
    obtain ⟨p', hp', ⟨hη', hη1'⟩, happ⟩ := exists_labile_twin hp hη0 hη1
    have hne : p'.η ≠ 0 := hη'.ne'
    have hinput : (fun t => p'.η * (u t / p'.η)) = u := by
      funext t
      field_simp
    refine ⟨p', fun t => u t / p'.η, hp', hη', hη1', hu.div_const _,
      fun t ht => div_nonneg (hu0 t ht) hη'.le, fun t _ => ?_, ?_⟩
    · simp only [Observation.measuredInput]
      field_simp
    · intro E₁ E₂ F₁ F₂ hE hF t ht
      rw [curve_eq hp hu (fun h => by cases h) hE ht,
        curve_eq hp' (hu.div_const _) (fun _ _ => ⟨hη', hη1'⟩) hF ht, happ]
      simp only [Observation.measuredInput, hinput]
  refine ⟨fun p u hu => ⟨exists_isSolution hu, fun _ _ _ _ hE hF => hE.eqOn hu hF⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, twin, ?_⟩
  · -- Proposition 1
    intro Y p hp
    have hs := hp.1
    have hD := hp.2.1
    have hab : fastRate p - slowRate p ≠ 0 := (sub_pos.2 (slowRate_lt_fastRate hD)).ne'
    refine ⟨slowRate_lt_fastRate hD, slowRate_pos hs, fastRate_add_slowRate p,
      fastRate_mul_slowRate hD.le, spectrum_systemMatrix hD.le, fun hY => ?_, fun hY => ?_,
      fun u hu hη E₁ E₂ h t ht => curve_eq hp hu hη h ht⟩
    · subst hY
      refine ⟨rfl, ?_⟩
      simp only [apparent, initialRate]
      field_simp
      ring
    · subst hY
      refine ⟨rfl, ?_⟩
      simp only [apparent, initialRate]
      field_simp
      ring
  · -- Proposition 2
    intro Y p p' hp hp' q q' hc0 hc1
    refine ⟨fun E₁ E₂ F₁ F₂ hE hF hEF => ?_, fun ha hb hc hd hη u u' hu hu' hυ hne E₁ E₂ F₁ F₂
      hE hF hEF => ?_⟩
    · have key : ∀ t, 0 ≤ t → q.d * (q.c * exp (-q.a * t) + (1 - q.c) * exp (-q.b * t)) =
          q'.d * (q'.c * exp (-q'.a * t) + (1 - q'.c) * exp (-q'.b * t)) := fun t ht =>
        (curve_eq_unforced hp hE ht).symm.trans ((hEF ht).trans (curve_eq_unforced hp' hF ht))
      have h := biexp_unique (slowRate_lt_fastRate hp.2.1) (slowRate_lt_fastRate hp'.2.1)
        (initialAmount_pos hp.1).ne' hc0 hc1 key
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    · have hηp : Y = .labile → (∃ t, 0 ≤ t ∧ u t ≠ 0) → 0 < p.η ∧ p.η ≤ 1 :=
        fun hY _ => ⟨(hη hY).1, (hη hY).2.1⟩
      have hηp' : Y = .labile → (∃ t, 0 ≤ t ∧ u' t ≠ 0) → 0 < p'.η ∧ p'.η ≤ 1 :=
        fun hY _ => ⟨(hη hY).2.2.1, (hη hY).2.2.2⟩
      refine (h_eq_of_curve_eq (q := q) (q' := q')
        (slowRate_lt_fastRate hp.2.1).ne' ha.symm hb.symm hc.symm hd.symm
        (continuousOn_measuredInput Y p hu) hυ hne fun t ht => ?_).symm
      rw [← curve_eq hp hu hηp hE ht, ← curve_eq hp' hu' hηp' hF ht]
      exact hEF ht
  · -- the first example
    intro θ₂ ω η
    refine ⟨fun E₁ E₂ h t ht => ?_, fun h0 h2 hω => ?_⟩
    · obtain ⟨h1, h2⟩ := h.eqOn continuousOn_const (isSolution_example₁ θ₂ ω η)
      rw [h1 ht, h2 ht, add_zero]
    · obtain ⟨ha, hb⟩ := rates_of_δ₁_eq_zero (p := ⟨2, θ₂, 0, 0, ω, 1, η⟩) rfl
        (by simp only; linarith)
      have h2' : (2 : ℝ) - θ₂ ≠ 0 := by linarith
      refine ⟨⟨⟨two_pos, h0, le_rfl, le_rfl, hω, one_pos, le_rfl⟩, ?_, ?_⟩, ?_⟩
      · change 0 < (2 + 0 - θ₂ - 0) ^ 2 + 4 * 0 * 0
        nlinarith
      · change (2 : ℝ) ≠ θ₂
        linarith
      · simp only [apparent, ha, hb, initialRate, inputRate, initialAmount, add_zero,
          ApparentParams.mk.injEq, true_and]
        constructor <;> field_simp <;> ring
  · -- the second example
    intro u p₁ p₂
    have hu : ContinuousOn u (Ici 0) := (by fun_prop : Continuous u).continuousOn
    have hcurve : ∀ {θ₁ ρ η α : ℝ}, α = ρ * 2 → η = (θ₁ - 2) * α → η = 1 - α →
        ∀ E₁ E₂, IsSolution ⟨θ₁, 1, 0, 0, 2, ρ, η⟩ u E₁ E₂ → ∀ t, 0 ≤ t →
          E₁ t + E₂ t = 2 * exp (-t) := by
      intro θ₁ ρ η α hα hη₁ hη₂ E₁ E₂ h t ht
      obtain ⟨h1, h2⟩ := h.eqOn hu (isSolution_example₂ hα hη₁ hη₂)
      rw [h1 ht, h2 ht]
      simp only [neg_one_mul]
      ring
    have hnd : ∀ {θ₁ ρ η : ℝ}, 1 < θ₁ → 0 < ρ → ρ ≤ 1 →
        Nondegenerate .total ⟨θ₁, 1, 0, 0, 2, ρ, η⟩ := by
      intro θ₁ ρ η hθ hρ hρ1
      refine ⟨⟨by linarith, one_pos, le_rfl, le_rfl, two_pos, hρ, hρ1⟩, ?_, ?_⟩
      · change 0 < (θ₁ + 0 - 1 - 0) ^ 2 + 4 * 0 * 0
        nlinarith
      · change θ₁ ≠ 1
        linarith
    refine ⟨⟨by fun_prop, fun t => exp_pos _⟩, hnd (by norm_num) (by norm_num) (by norm_num),
      hnd (by norm_num) (by norm_num) (by norm_num), ?_, ?_,
      hcurve (α := 1 / 2) (by norm_num) (by norm_num) (by norm_num),
      hcurve (α := 1 / 3) (by norm_num) (by norm_num) (by norm_num)⟩
    · obtain ⟨ha, hb⟩ := rates_of_δ₁_eq_zero (p := p₁) rfl (by norm_num [p₁])
      simp only [apparent, ha, hb, initialRate, inputRate, initialAmount, p₁,
        ApparentParams.mk.injEq]
      norm_num
    · obtain ⟨ha, hb⟩ := rates_of_δ₁_eq_zero (p := p₂) rfl (by norm_num [p₂])
      simp only [apparent, ha, hb, initialRate, inputRate, initialAmount, p₂,
        ApparentParams.mk.injEq]
      norm_num
  · -- Proposition 3: infinite fibres
    exact fun Y p hp hη => infinite_fibre hp hη
  · -- Proposition 3: the curves depend only on the apparent parameters
    intro Y p p' hp hp' q q'
    refine ⟨fun ha hb hc hd E₁ E₂ F₁ F₂ hE hF t ht => ?_,
      fun hq hη u u' hu hu' hυ E₁ E₂ F₁ F₂ hE hF t ht => ?_⟩
    · rw [curve_eq_unforced hp hE ht, curve_eq_unforced hp' hF ht]
      change q.d * (q.c * exp (-q.a * t) + (1 - q.c) * exp (-q.b * t)) =
        q'.d * (q'.c * exp (-q'.a * t) + (1 - q'.c) * exp (-q'.b * t))
      rw [ha, hb, hc, hd]
    · have hηp : Y = .labile → (∃ t, 0 ≤ t ∧ u t ≠ 0) → 0 < p.η ∧ p.η ≤ 1 :=
        fun hY _ => ⟨(hη hY).1, (hη hY).2.1⟩
      have hηp' : Y = .labile → (∃ t, 0 ≤ t ∧ u' t ≠ 0) → 0 < p'.η ∧ p'.η ≤ 1 :=
        fun hY _ => ⟨(hη hY).2.2.1, (hη hY).2.2.2⟩
      rw [curve_eq hp hu hηp hE ht, curve_eq hp' hu' hηp' hF ht]
      change q.curve _ t = q'.curve _ t
      rw [hq]
      exact ApparentParams.curve_congr _ hυ ht
  · -- Proposition 3: the apparent parameters fill an open set
    intro Y q hab hb hc hc1 hd hh hh1
    cases Y with
    | total =>
      obtain ⟨p, hp, happ⟩ := exists_total_of_apparent hab hb hc hc1.le hd
      exact ⟨p, hp, fun h => (by cases h), happ⟩
    | labile =>
      obtain ⟨p, hp, hη, happ⟩ := exists_labile_of_apparent hab hb hc1.le hd hh1.le
      exact ⟨p, hp, fun _ => hη, happ⟩
  · -- Proposition 4: the data cannot decide
    intro υ hυ hυ0
    have hp : Nondegenerate .total ⟨2, 1, 0, 0, 1, 1 / 2, 1 / 2⟩ := by
      refine ⟨⟨two_pos, one_pos, le_rfl, le_rfl, one_pos, by norm_num, by norm_num⟩, ?_, ?_⟩
      · change (0 : ℝ) < (2 + 0 - 1 - 0) ^ 2 + 4 * 0 * 0
        norm_num
      · change (2 : ℝ) ≠ 1
        norm_num
    obtain ⟨p', u', h⟩ := twin _ υ hp (by norm_num) (by norm_num) hυ hυ0
    exact ⟨_, p', u', hp, h⟩

end Page

end Domains.Biology.Epidemiology.BiphasicDecay
