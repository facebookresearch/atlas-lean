/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Moments of biomarker-shedding SDEs

A tumour with an immune-evasive subpopulation `E` and an immune-sensitive subpopulation `B`,
sharing a carrying capacity `K` and attacked by T cells `I`, follows a two-prey, one-predator
Lotka–Volterra system. A circulating biomarker is shed at a rate `f(t)`, a nonnegative linear
combination of the apoptotic terms `α E I`, `β B I` and the crowding (necrotic) terms, and is
cleared at rate `η`. Its level `C` follows `dC = (f(t) - η C) dt + σ C dW` (multiplicative noise)
or `dC = (f(t) - η C) dt + σ √C dW` (square-root noise).

This file proves the deterministic and Gaussian parts of the moment and detection-time results:

* positive initial values give positive tumour–immune solutions, and the shedding rate along a
  solution is continuous and nonnegative;
* the mean curve `m(t) = c₀ e^{-η t} + ∫_0^t f(s) e^{-η (t - s)} ds` is the unique solution of
  `m' = f - η m` with `m(0) = c₀`, and the two second-moment curves are the unique solutions of
  `y' = (σ² - 2η) y + 2 m f` and `y' = -2η y + (2 f + σ²) m` with `y(0) = c₀²`;
* for multiplicative noise, the explicit path
  `C t = c₀ Φ(0, t) + ∫_0^t Φ(u, t) f(u) du`, with
  `Φ(u, t) = exp (σ (W t - W u) - (η + σ² / 2) (t - u))`, built from a Brownian motion `W`, is
  positive and has mean `m(t)` and variance
  `c₀² e^{(σ² - 2η) t} + ∫_0^t 2 e^{(σ² - 2η)(t - s)} m(s) f(s) ds - m(t)²`;
* for a constant shedding rate `f*`, a time-independent classical solution of the backward
  equation for the mean detection time is the same as a solution of `k'' + p k' = q` on `(0, 1)`,
  with `p(x) = 2 (f* - η x) / (σ² x²)` and `q(x) = -2 / (σ² x²)`.

The solution notion `IsSolutionFrom`, the detection delay `detectionDelay` and the classical
backward solutions `IsBackwardSolution` state the existence, uniqueness and moment results for
every solution and the characterization of the mean detection time in
`WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted`.

## Conventions

* Brownian time is `ℝ≥0`, and the shedding rate is a function `f : ℝ → ℝ`. The moment results
  take `f` continuous on `ℝ` with `f u ≥ 0` for `u ≥ 0`; `sheddingRate_extend` gives such an `f`
  from a tumour–immune solution by holding its value at `0` for negative times.
* The propagator uses the increment `W t - W s`, so the explicit path depends on `W` only through
  its increments.
* The moment results for the explicit path assume a pre-Brownian motion `W`
  (`IsPreBrownianReal`) whose coordinates are measurable and whose paths are continuous.
* For square-root noise the variance curve is stated for the drift `f` and noise level `σ` of the
  equation; a shift of the shedding rate or a rescaling of the noise is absorbed into them.

## Main definitions

* `IsTumourImmuneSolution`, `sheddingRate`: the tumour–immune system and the shedding rate.
* `meanCurve`, `multVariance`, `sqrtVariance`: the mean and the two variance curves.
* `propagator`, `multPath`: the explicit multiplicative-noise path.
* `IsSolutionFrom`, `detectionDelay`, `IsBackwardSolution`, `detectionDriftP`,
  `detectionSourceQ`: SDE solutions, the detection delay and the backward equation.

## Main results

* `pos_of_isTumourImmuneSolution`, `sheddingRate_extend`.
* `meanCurve_ode`, `multSecondMoment_ode`, `sqrtSecondMoment_ode`.
* `multPath_pos`, `integral_multPath`, `variance_multPath`.
* `isBackwardSolution_const_iff`.

## References

* P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer
  biomarker release", Bulletin of Mathematical Biology (2026),
  <https://doi.org/10.1007/s11538-026-01665-9>, PMCID PMC13290969: model (1)–(3), Tables 2 and 4,
  Theorems 3–5 (Eqs. (5)–(8)), Lemma 6 (Eqs. (9)–(10)), Theorem 7 (Eq. (11)) and Appendix B.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

/-! ### The tumour–immune model and the shedding rate -/

/-- **Tumour–immune model parameters.** The growth rates `r` of the immune-evasive tumour
subpopulation `E` and `γ` of the immune-sensitive subpopulation `B`, the T-cell killing rates `α`
and `β`, the T-cell expansion rates `a` and `b`, the T-cell death rate `δ`, the competition
weights `p` and `q`, and the shared carrying capacity `K`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, model (1) and Table 1. -/
structure TumourImmuneParams where
  r : ℝ
  γ : ℝ
  α : ℝ
  β : ℝ
  a : ℝ
  b : ℝ
  δ : ℝ
  p : ℝ
  q : ℝ
  K : ℝ

/-- **Solution of the tumour–immune system on `[0, ∞)`.** The functions `E`, `B`, `I` have
right derivatives at every `t ≥ 0`, within `[0, ∞)`, given by the two-prey, one-predator
Lotka–Volterra system

* `E' = r E (1 - (E + p B) / K) - α E I`,
* `B' = γ B (1 - (q E + B) / K) - β B I`,
* `I' = a E I + b B I - δ I`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, model (1). -/
def IsTumourImmuneSolution (M : TumourImmuneParams) (E B I : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt E (M.r * E t * (1 - (E t + M.p * B t) / M.K) - M.α * E t * I t)
        (Ici 0) t ∧
      HasDerivWithinAt B (M.γ * B t * (1 - (M.q * E t + B t) / M.K) - M.β * B t * I t)
        (Ici 0) t ∧
      HasDerivWithinAt I (M.a * E t * I t + M.b * B t * I t - M.δ * I t) (Ici 0) t

/-- **Biomarker shedding weights.** The weights of the apoptotic release from the evasive and
the sensitive subpopulation and of the necrotic release from the evasive and the sensitive
subpopulation.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Table 2 and Table 4. -/
structure SheddingWeights where
  apoptoticE : ℝ
  apoptoticB : ℝ
  necroticE : ℝ
  necroticB : ℝ

/-- **Biomarker shedding rate.** The linear combination, with the weights `w`, of the apoptotic
terms `α E I` and `β B I` and the crowding (necrotic) terms `r E (E + p B) / K` and
`γ B (q E + B) / K` at time `t`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Table 2 and Table 4. -/
noncomputable def sheddingRate (M : TumourImmuneParams) (w : SheddingWeights) (E B I : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  w.apoptoticE * (M.α * E t * I t) + w.apoptoticB * (M.β * B t * I t) +
    w.necroticE * (M.r * E t * ((E t + M.p * B t) / M.K)) +
    w.necroticB * (M.γ * B t * ((M.q * E t + B t) / M.K))

/-- A function whose right derivative on `[0, ∞)` is `y t * g t`, with `g` continuous on
`[0, ∞)`, is `y 0` times an exponential there. -/
private theorem eq_mul_exp_of_hasDerivWithinAt {y g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (y t * g t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c, y t = y 0 * exp c := by
  set g' : ℝ → ℝ := fun s ↦ g (max s 0) with hg'
  have hg'c : Continuous g' :=
    hg.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  set G : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..s, g' x
  have hG : ∀ s, HasDerivAt G (g' s) s := fun s ↦ (hg'c.integral_hasStrictDerivAt 0 s).hasDerivAt
  set z : ℝ → ℝ := fun s ↦ y s * exp (-G s)
  have hz : ∀ s, 0 ≤ s → HasDerivWithinAt z 0 (Ici 0) s := by
    intro s hs
    have h1 := (hy s hs).mul ((hG s).neg.exp.hasDerivWithinAt (s := Ici 0))
    have hgs : g' s = g s := by simp [hg', max_eq_left hs]
    convert h1 using 1
    rw [hgs]
    ring
  have hzc : ContinuousOn z (Icc 0 t) := fun s hs ↦ (hz s hs.1).continuousWithinAt.mono
    Icc_subset_Ici_self
  have hconst := constant_of_has_deriv_right_zero hzc (fun s hs ↦
    (hz s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
  refine ⟨G t, ?_⟩
  have h0 : G 0 = 0 := by simp [G]
  have : y t * exp (-G t) = y 0 := by simpa [z, h0] using hconst
  rw [← this, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- **Positivity of tumour–immune solutions.** Let `(E, B, I)` solve the two-prey, one-predator
system of `IsTumourImmuneSolution` on `[0, ∞)` with `E 0 > 0`, `B 0 > 0` and `I 0 > 0`. Then
`E t > 0`, `B t > 0` and `I t > 0` for every `t ≥ 0`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, model (1) with `E(0), B(0), I(0) > 0`. -/
theorem pos_of_isTumourImmuneSolution {M : TumourImmuneParams} {E B I : ℝ → ℝ}
    (h : IsTumourImmuneSolution M E B I) (hE : 0 < E 0) (hB : 0 < B 0) (hI : 0 < I 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < E t ∧ 0 < B t ∧ 0 < I t := by
  have cE : ContinuousOn E (Ici 0) := fun s hs ↦ (h s hs).1.continuousWithinAt
  have cB : ContinuousOn B (Ici 0) := fun s hs ↦ (h s hs).2.1.continuousWithinAt
  have cI : ContinuousOn I (Ici 0) := fun s hs ↦ (h s hs).2.2.continuousWithinAt
  obtain ⟨c₁, h₁⟩ := eq_mul_exp_of_hasDerivWithinAt
    (g := fun s ↦ M.r * (1 - (E s + M.p * B s) / M.K) - M.α * I s)
    (by fun_prop) (fun s hs ↦ by convert (h s hs).1 using 1; ring) ht
  obtain ⟨c₂, h₂⟩ := eq_mul_exp_of_hasDerivWithinAt
    (g := fun s ↦ M.γ * (1 - (M.q * E s + B s) / M.K) - M.β * I s)
    (by fun_prop) (fun s hs ↦ by convert (h s hs).2.1 using 1; ring) ht
  obtain ⟨c₃, h₃⟩ := eq_mul_exp_of_hasDerivWithinAt
    (g := fun s ↦ M.a * E s + M.b * B s - M.δ)
    (by fun_prop) (fun s hs ↦ by convert (h s hs).2.2 using 1; ring) ht
  exact ⟨h₁ ▸ mul_pos hE (exp_pos _), h₂ ▸ mul_pos hB (exp_pos _), h₃ ▸ mul_pos hI (exp_pos _)⟩

/-- **Nonnegativity and continuity of the shedding rate.** Let `(E, B, I)` solve the system of
`IsTumourImmuneSolution` with positive initial values, with `α, β, r, γ, p, q ≥ 0`, `K > 0` and
nonnegative shedding weights. Then the shedding rate extended to negative times by its value at
`0`, `t ↦ sheddingRate M w E B I (max t 0)`, is continuous on `ℝ` and nonnegative.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Table 2 and Table 4. -/
theorem sheddingRate_extend {M : TumourImmuneParams} {w : SheddingWeights} {E B I : ℝ → ℝ}
    (h : IsTumourImmuneSolution M E B I) (hE : 0 < E 0) (hB : 0 < B 0) (hI : 0 < I 0)
    (hα : 0 ≤ M.α) (hβ : 0 ≤ M.β) (hr : 0 ≤ M.r) (hγ : 0 ≤ M.γ) (hp : 0 ≤ M.p) (hq : 0 ≤ M.q)
    (hK : 0 < M.K) (hw₁ : 0 ≤ w.apoptoticE) (hw₂ : 0 ≤ w.apoptoticB) (hw₃ : 0 ≤ w.necroticE)
    (hw₄ : 0 ≤ w.necroticB) :
    Continuous (fun t ↦ sheddingRate M w E B I (max t 0)) ∧
      ∀ t, 0 ≤ sheddingRate M w E B I (max t 0) := by
  have cE : ContinuousOn E (Ici 0) := fun s hs ↦ (h s hs).1.continuousWithinAt
  have cB : ContinuousOn B (Ici 0) := fun s hs ↦ (h s hs).2.1.continuousWithinAt
  have cI : ContinuousOn I (Ici 0) := fun s hs ↦ (h s hs).2.2.continuousWithinAt
  have hc : ContinuousOn (sheddingRate M w E B I) (Ici 0) := by
    unfold sheddingRate
    have hK0 : M.K ≠ 0 := hK.ne'
    fun_prop (disch := exact hK0)
  refine ⟨hc.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0,
    fun t ↦ ?_⟩
  obtain ⟨e, b, i⟩ := pos_of_isTumourImmuneSolution h hE hB hI (le_max_right t 0)
  unfold sheddingRate
  have := hK.le
  positivity

/-! ### Variation of constants -/

/-- Variation of constants: `y₀ e^{a t} + ∫_0^t e^{a (t - s)} g s ds` solves `y' = a y + g`. -/
private theorem hasDerivAt_duhamel {g : ℝ → ℝ} (hg : Continuous g) (a y₀ t : ℝ) :
    HasDerivAt (fun t ↦ y₀ * exp (a * t) + ∫ s in (0 : ℝ)..t, exp (a * (t - s)) * g s)
      (a * (y₀ * exp (a * t) + ∫ s in (0 : ℝ)..t, exp (a * (t - s)) * g s) + g t) t := by
  have key : ∀ t, y₀ * exp (a * t) + ∫ s in (0 : ℝ)..t, exp (a * (t - s)) * g s =
      exp (a * t) * (y₀ + ∫ s in (0 : ℝ)..t, exp (-(a * s)) * g s) := by
    intro t
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    · ring
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show a * (t - s) = a * t + -(a * s) by ring, exp_add]
      ring
  rw [show (fun t ↦ y₀ * exp (a * t) + ∫ s in (0 : ℝ)..t, exp (a * (t - s)) * g s) =
      fun t ↦ exp (a * t) * (y₀ + ∫ s in (0 : ℝ)..t, exp (-(a * s)) * g s) from funext key, key]
  have hc : Continuous fun s ↦ exp (-(a * s)) * g s := by fun_prop
  have h1 : HasDerivAt (fun x ↦ exp (a * x)) (exp (a * t) * (a * 1)) t :=
    ((hasDerivAt_id' t).const_mul a).exp
  have h2 := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add y₀
  convert h1.fun_mul h2 using 1
  rw [show exp (a * t) * (exp (-(a * t)) * g t) = (exp (a * t) * exp (-(a * t))) * g t by ring,
    ← exp_add, add_neg_cancel, exp_zero]
  ring

/-- Uniqueness for `y' = a y + g` with a given value at `0`. -/
private theorem eq_duhamel {g y : ℝ → ℝ} (hg : Continuous g) (a y₀ : ℝ)
    (hy : ∀ t, HasDerivAt y (a * y t + g t) t) (h0 : y 0 = y₀) (t : ℝ) :
    y t = y₀ * exp (a * t) + ∫ s in (0 : ℝ)..t, exp (a * (t - s)) * g s := by
  set D : ℝ → ℝ := fun t ↦ y₀ * exp (a * t) + ∫ s in (0 : ℝ)..t, exp (a * (t - s)) * g s
  set z : ℝ → ℝ := fun t ↦ (y t - D t) * exp (-a * t)
  have hz : ∀ t, HasDerivAt z 0 t := by
    intro t
    have he : HasDerivAt (fun x ↦ exp (-a * x)) (exp (-a * t) * (-a * 1)) t :=
      ((hasDerivAt_id' t).const_mul (-a)).exp
    have h := ((hy t).fun_sub (hasDerivAt_duhamel hg a y₀ t)).fun_mul he
    convert h using 1
    ring
  have hconst : z t = z 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hz t).differentiableAt) (fun t ↦ (hz t).deriv) t 0
  have hD0 : D 0 = y₀ := by simp [D]
  have : (y t - D t) * exp (-a * t) = 0 := by
    have := hconst
    simp only [z, hD0, h0, sub_self, zero_mul] at this
    exact this
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (exp_pos _).ne'

/-! ### Mean and variance curves -/

/-- **Biomarker mean curve.** For a clearance rate `η`, an initial level `c₀` and a shedding rate
`f`, `meanCurve η c₀ f t = c₀ e^{-η t} + ∫_0^t f(s) e^{-η (t - s)} ds`; for `t < 0` the integral
is the oriented interval integral.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 4, Eq. (6). -/
noncomputable def meanCurve (η c₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  c₀ * exp (-η * t) + ∫ s in (0 : ℝ)..t, f s * exp (-η * (t - s))

/-- **Biomarker variance curve under multiplicative noise.** With `m = meanCurve η c₀ f`,
`multVariance σ η c₀ f t = c₀² e^{(σ² - 2η) t} + ∫_0^t 2 e^{(σ² - 2η)(t - s)} m(s) f(s) ds - m(t)²`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 4, Eq. (7). -/
noncomputable def multVariance (σ η c₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  c₀ ^ 2 * exp ((σ ^ 2 - 2 * η) * t) +
    (∫ s in (0 : ℝ)..t, 2 * exp ((σ ^ 2 - 2 * η) * (t - s)) * meanCurve η c₀ f s * f s) -
    meanCurve η c₀ f t ^ 2

/-- **Biomarker variance curve under square-root noise.** With `m = meanCurve η c₀ f`,
`sqrtVariance σ η c₀ f t = c₀² e^{-2η t} + ∫_0^t (2 f(s) + σ²) e^{-2η (t - s)} m(s) ds - m(t)²`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 5, Eq. (8), with the shift `ξ` and the
scaling `1 / √c*` of the noise absorbed into `f` and `σ`. -/
noncomputable def sqrtVariance (σ η c₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  c₀ ^ 2 * exp (-2 * η * t) +
    (∫ s in (0 : ℝ)..t, (2 * f s + σ ^ 2) * exp (-2 * η * (t - s)) * meanCurve η c₀ f s) -
    meanCurve η c₀ f t ^ 2

private theorem meanCurve_eq (η c₀ : ℝ) (f : ℝ → ℝ) :
    meanCurve η c₀ f = fun t ↦ c₀ * exp (-η * t) + ∫ s in (0 : ℝ)..t, exp (-η * (t - s)) * f s :=
  funext fun t ↦ by
    unfold meanCurve
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _

/-- **Mean ODE.** For a continuous shedding rate `f`, the mean curve takes the value `c₀` at `0`,
satisfies `m' = f - η m` at every time, and is the only differentiable function with these two
properties.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Appendix B.1.2, proof of Theorem 4 (mean ODE and
Eq. (B17)). -/
theorem meanCurve_ode {f : ℝ → ℝ} (hf : Continuous f) (η c₀ : ℝ) :
    meanCurve η c₀ f 0 = c₀ ∧
      (∀ t, HasDerivAt (meanCurve η c₀ f) (f t - η * meanCurve η c₀ f t) t) ∧
      ∀ y : ℝ → ℝ, y 0 = c₀ → (∀ t, HasDerivAt y (f t - η * y t) t) →
        ∀ t, y t = meanCurve η c₀ f t := by
  rw [meanCurve_eq]
  refine ⟨by simp, fun t ↦ ?_, fun y hy0 hy t ↦ ?_⟩
  · convert hasDerivAt_duhamel hf (-η) c₀ t using 1
    ring
  · exact eq_duhamel hf (-η) c₀ (fun t ↦ by convert hy t using 1; ring) hy0 t

private theorem continuous_meanCurve {f : ℝ → ℝ} (hf : Continuous f) (η c₀ : ℝ) :
    Continuous (meanCurve η c₀ f) :=
  continuous_iff_continuousAt.2 fun t ↦ ((meanCurve_ode hf η c₀).2.1 t).continuousAt

/-- **Second-moment ODE under multiplicative noise.** For a continuous shedding rate `f`, the
function `y = multVariance σ η c₀ f + m²`, with `m = meanCurve η c₀ f`, takes the value `c₀²` at
`0`, satisfies `y' = (σ² - 2η) y + 2 m f` at every time, and is the only differentiable function
with these two properties.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Appendix B.1.2, proof of Theorem 4 (second-moment
ODE). -/
theorem multSecondMoment_ode {f : ℝ → ℝ} (hf : Continuous f) (σ η c₀ : ℝ) :
    multVariance σ η c₀ f 0 + meanCurve η c₀ f 0 ^ 2 = c₀ ^ 2 ∧
      (∀ t, HasDerivAt (fun t ↦ multVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2)
        ((σ ^ 2 - 2 * η) * (multVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2) +
          2 * meanCurve η c₀ f t * f t) t) ∧
      ∀ y : ℝ → ℝ, y 0 = c₀ ^ 2 →
        (∀ t, HasDerivAt y ((σ ^ 2 - 2 * η) * y t + 2 * meanCurve η c₀ f t * f t) t) →
        ∀ t, y t = multVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2 := by
  have hg : Continuous fun s ↦ 2 * meanCurve η c₀ f s * f s := by
    have := continuous_meanCurve hf η c₀
    fun_prop
  have heq : (fun t ↦ multVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2) = fun t ↦
      c₀ ^ 2 * exp ((σ ^ 2 - 2 * η) * t) +
        ∫ s in (0 : ℝ)..t, exp ((σ ^ 2 - 2 * η) * (t - s)) * (2 * meanCurve η c₀ f s * f s) :=
    funext fun t ↦ by
      unfold multVariance
      rw [sub_add_cancel]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
  refine ⟨?_, fun t ↦ ?_, fun y hy0 hy t ↦ ?_⟩
  · rw [congrFun heq 0]
    simp
  · rw [congrFun heq t, heq]
    exact hasDerivAt_duhamel hg _ _ t
  · rw [show multVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2 = _ from congrFun heq t]
    exact eq_duhamel hg _ _ hy hy0 t

/-- **Second-moment ODE under square-root noise.** For a continuous shedding rate `f`, the
function `y = sqrtVariance σ η c₀ f + m²`, with `m = meanCurve η c₀ f`, takes the value `c₀²` at
`0`, satisfies `y' = -2η y + (2 f + σ²) m` at every time, and is the only differentiable function
with these two properties.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Appendix B.1.5, proof of Theorem 5 (second-moment
ODE). -/
theorem sqrtSecondMoment_ode {f : ℝ → ℝ} (hf : Continuous f) (σ η c₀ : ℝ) :
    sqrtVariance σ η c₀ f 0 + meanCurve η c₀ f 0 ^ 2 = c₀ ^ 2 ∧
      (∀ t, HasDerivAt (fun t ↦ sqrtVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2)
        (-2 * η * (sqrtVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2) +
          (2 * f t + σ ^ 2) * meanCurve η c₀ f t) t) ∧
      ∀ y : ℝ → ℝ, y 0 = c₀ ^ 2 →
        (∀ t, HasDerivAt y (-2 * η * y t + (2 * f t + σ ^ 2) * meanCurve η c₀ f t) t) →
        ∀ t, y t = sqrtVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2 := by
  have hg : Continuous fun s ↦ (2 * f s + σ ^ 2) * meanCurve η c₀ f s := by
    have := continuous_meanCurve hf η c₀
    fun_prop
  have heq : (fun t ↦ sqrtVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2) = fun t ↦
      c₀ ^ 2 * exp (-2 * η * t) +
        ∫ s in (0 : ℝ)..t, exp (-2 * η * (t - s)) * ((2 * f s + σ ^ 2) * meanCurve η c₀ f s) :=
    funext fun t ↦ by
      unfold sqrtVariance
      rw [sub_add_cancel]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
  refine ⟨?_, fun t ↦ ?_, fun y hy0 hy t ↦ ?_⟩
  · rw [congrFun heq 0]
    simp
  · rw [congrFun heq t, heq]
    exact hasDerivAt_duhamel hg _ _ t
  · rw [show sqrtVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2 = _ from congrFun heq t]
    exact eq_duhamel hg _ _ hy hy0 t

/-! ### The backward equation for the mean detection time -/

/-- **Backward-equation drift coefficient.** For a constant shedding rate `f*`,
`detectionDriftP f* η σ x = 2 (f* - η x) / (σ² x²)`; Lean division by `0` gives `0` at `x = 0`
or `σ = 0`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 7, Eq. (11). -/
noncomputable def detectionDriftP (fstar η σ x : ℝ) : ℝ :=
  2 * (fstar - η * x) / (σ ^ 2 * x ^ 2)

/-- **Backward-equation source coefficient.** `detectionSourceQ σ x = -2 / (σ² x²)`; Lean
division by `0` gives `0` at `x = 0` or `σ = 0`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 7, Eq. (11). -/
noncomputable def detectionSourceQ (σ x : ℝ) : ℝ :=
  -2 / (σ ^ 2 * x ^ 2)

/-- **Classical solution of the detection-time backward equation.** A function `u (t, x)` with
continuous partial derivatives `uₜ`, `uₓ`, `uₓₓ` on `[0, ∞) × (0, 1)`, the time derivative taken
from the right at `t = 0`, such that
`uₜ + (f(t) - η x) uₓ + σ² x² uₓₓ / 2 = -1` on `[0, ∞) × (0, 1)`, `u` is continuous on
`[0, ∞) × (0, 1]` and `u (t, 1) = 0` for `t ≥ 0`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Lemma 6, Eqs. (9) and (10). -/
def IsBackwardSolution (f : ℝ → ℝ) (η σ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Ioc 0 1) ∧ (∀ t, 0 ≤ t → u t 1 = 0) ∧
    ∃ ut ux uxx : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry ut) (Ici 0 ×ˢ Ioo 0 1) ∧
      ContinuousOn (Function.uncurry ux) (Ici 0 ×ˢ Ioo 0 1) ∧
      ContinuousOn (Function.uncurry uxx) (Ici 0 ×ˢ Ioo 0 1) ∧
      ∀ t, 0 ≤ t → ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ u s x) (ut t x) (Ici 0) t ∧ HasDerivAt (u t) (ux t x) x ∧
          HasDerivAt (ux t) (uxx t x) x ∧
          ut t x + (f t - η * x) * ux t x + σ ^ 2 * x ^ 2 / 2 * uxx t x = -1

private theorem backward_iff {fstar η σ x k₁ k₂ : ℝ} (hσ : σ ≠ 0) (hx : x ≠ 0) :
    0 + (fstar - η * x) * k₁ + σ ^ 2 * x ^ 2 / 2 * k₂ = -1 ↔
      k₂ + detectionDriftP fstar η σ x * k₁ = detectionSourceQ σ x := by
  have hs : σ ^ 2 * x ^ 2 ≠ 0 := by positivity
  have key : k₂ + detectionDriftP fstar η σ x * k₁ - detectionSourceQ σ x =
      2 / (σ ^ 2 * x ^ 2) * (0 + (fstar - η * x) * k₁ + σ ^ 2 * x ^ 2 / 2 * k₂ - -1) := by
    unfold detectionDriftP detectionSourceQ
    field_simp
    ring
  have h2 : 2 / (σ ^ 2 * x ^ 2) ≠ 0 := div_ne_zero two_ne_zero hs
  rw [← sub_eq_zero, ← sub_eq_zero (a := k₂ + _), key, mul_eq_zero, or_iff_right h2]

/-- **Reduction to an ODE for constant shedding.** Let `σ ≠ 0` and let `k` be continuous on
`(0, 1]` with `k 1 = 0`, with continuous derivative `k₁` and continuous second derivative `k₂` on
`(0, 1)`. For the constant shedding rate `f ≡ f*`, the time-independent function
`u (t, x) = k x` is a classical solution of the backward equation (`IsBackwardSolution`) exactly
when `k₂ + p k₁ = q` on `(0, 1)`, with `p = detectionDriftP f* η σ` and
`q = detectionSourceQ σ`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 7, Eq. (11), and Appendix B.1.3,
Eqs. (B21)–(B23). -/
theorem isBackwardSolution_const_iff {fstar η σ : ℝ} (hσ : σ ≠ 0) {k k₁ k₂ : ℝ → ℝ}
    (hk : ContinuousOn k (Ioc 0 1)) (hk1 : k 1 = 0) (hk₁ : ContinuousOn k₁ (Ioo 0 1))
    (hk₂ : ContinuousOn k₂ (Ioo 0 1)) (hd₁ : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt k (k₁ x) x)
    (hd₂ : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt k₁ (k₂ x) x) :
    IsBackwardSolution (fun _ ↦ fstar) η σ (fun _ x ↦ k x) ↔
      ∀ x ∈ Ioo (0 : ℝ) 1, k₂ x + detectionDriftP fstar η σ x * k₁ x = detectionSourceQ σ x := by
  constructor
  · rintro ⟨-, -, ut, ux, uxx, -, -, -, h⟩ x hx
    obtain ⟨ht, hxd, hxxd, heq⟩ := h 0 le_rfl x hx
    have hux : ∀ y ∈ Ioo (0 : ℝ) 1, ux 0 y = k₁ y := fun y hy ↦
      (h 0 le_rfl y hy).2.1.unique (hd₁ y hy)
    have hev : k₁ =ᶠ[𝓝 x] ux 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hux y hy).symm
    have huxx : uxx 0 x = k₂ x := (hxxd.congr_of_eventuallyEq hev).unique (hd₂ x hx)
    have hut : ut 0 x = 0 :=
      (uniqueDiffOn_Ici (0 : ℝ) 0 (mem_Ici.2 le_rfl)).eq_deriv _ ht (hasDerivWithinAt_const _ _ _)
    rw [hut, hux x hx, huxx] at heq
    exact (backward_iff hσ hx.1.ne').1 heq
  · intro h
    refine ⟨hk.comp continuousOn_snd fun p hp ↦ hp.2, fun _ _ ↦ hk1, fun _ _ ↦ 0,
      fun _ ↦ k₁, fun _ ↦ k₂, continuousOn_const, hk₁.comp continuousOn_snd fun p hp ↦ hp.2,
      hk₂.comp continuousOn_snd fun p hp ↦ hp.2, fun t _ x hx ↦
        ⟨hasDerivWithinAt_const _ _ _, hd₁ x hx, hd₂ x hx,
          (backward_iff hσ hx.1.ne').2 (h x hx)⟩⟩

/-! ### Solutions of the biomarker SDEs -/

/-- **Solution of a biomarker SDE from a starting time.** On a measure space `(Ω, P)` with a
filtration `F` and a driving process `W`, the process `C` solves
`dC = (f(t) - η C) dt + g(C) dW` from level `x` at time `t₀` if `C` is `F`-progressive, almost
surely has continuous paths, `s ↦ g (C s)` is Itô-approximable on every `[0, t]`
(`ProbabilityTheory.IsItoApproximable`), almost surely `C t = x` for every `t ≤ t₀`, and for
every `t ≥ t₀`, almost surely,
`C t = x + ∫_{t₀}^t (f(u) - η C u) du + (∫_0^t g(C) dW - ∫_0^{t₀} g(C) dW)`,
with the `L²` Itô integral `ProbabilityTheory.itoIntegral`. Multiplicative noise is
`g y = σ y` and square-root noise is `g y = σ √y`, with `Real.sqrt`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Eqs. (2) and (3), and Appendix B, Eqs. (B14)–(B16)
and (B29). -/
def IsSolutionFrom {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (η : ℝ) (g : ℝ → ℝ) (t₀ : ℝ≥0)
    (x : ℝ) (C : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive F C ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ C t ω) ∧
    (∀ t, IsItoApproximable P F (fun s ω ↦ g (C s ω)) t) ∧
    (∀ t ≤ t₀, ∀ᵐ ω ∂P, C t ω = x) ∧
    ∀ t, t₀ ≤ t → ∀ᵐ ω ∂P, C t ω = x + (∫ u in (t₀ : ℝ)..t, (f u - η * C u.toNNReal ω)) +
      (itoIntegral P F W (fun s ω ↦ g (C s ω)) t ω -
        itoIntegral P F W (fun s ω ↦ g (C s ω)) t₀ ω)

/-- **Detection delay.** For a path `C` and a time `t₀`,
`detectionDelay C t₀ ω = inf {s - t₀ : s > t₀, C s ω ≥ 1}` in `[0, ∞]`, and `∞` when the path
never reaches `1` after `t₀`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Lemma 6 (the stopping time `τ` and `τ - t`). -/
noncomputable def detectionDelay {Ω : Type*} (C : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : t₀ < s ∧ 1 ≤ C s ω), ((s - t₀ : ℝ≥0) : ℝ≥0∞)

/-! ### The explicit solution under multiplicative noise -/

section Explicit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Multiplicative-noise propagator.** For a real process `W` indexed by `ℝ≥0` and times
`s, t`, `propagator σ η W s t ω = exp (σ (W t ω - W s ω) - (η + σ² / 2) (t - s))`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 3, Eq. (5). -/
noncomputable def propagator (σ η : ℝ) (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  exp (σ * (W t ω - W s ω) - (η + σ ^ 2 / 2) * ((t : ℝ) - s))

/-- **Explicit multiplicative-noise biomarker path.**
`multPath σ η c₀ f W t ω = c₀ Φ(0, t) + ∫_0^t Φ(u, t) f(u) du`, with
`Φ = propagator σ η W` evaluated at `ω`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 3, Eq. (5). -/
noncomputable def multPath (σ η c₀ : ℝ) (f : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  c₀ * propagator σ η W 0 t ω + ∫ u in (0 : ℝ)..t, propagator σ η W u.toNNReal t ω * f u

private theorem propagator_pos (σ η : ℝ) (s t : ℝ≥0) (ω : Ω) : 0 < propagator σ η W s t ω :=
  exp_pos _

/-- **Positivity of the explicit path.** If `c₀ > 0` and `f u ≥ 0` for every `u ≥ 0`, then
`multPath σ η c₀ f W t ω > 0` for every time `t` and every `ω`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 3 (nonnegativity of `C`). -/
theorem multPath_pos {σ η c₀ : ℝ} {f : ℝ → ℝ} (hc₀ : 0 < c₀) (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u)
    (t : ℝ≥0) (ω : Ω) : 0 < multPath σ η c₀ f W t ω := by
  unfold multPath
  have : 0 ≤ ∫ u in (0 : ℝ)..t, propagator σ η W u.toNNReal t ω * f u :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun u hu ↦
      mul_nonneg (propagator_pos σ η _ t ω).le (hf0 u hu.1)
  exact add_pos_of_pos_of_nonneg (mul_pos hc₀ (propagator_pos σ η 0 t ω)) this

private theorem measurable_propagator (hWm : ∀ t, Measurable (W t)) (σ η : ℝ) (s t : ℝ≥0) :
    Measurable (propagator σ η W s t) :=
  ((measurable_const.mul ((hWm t).sub (hWm s))).sub measurable_const).exp

private theorem measurable_propagator_uncurry (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (σ η : ℝ) (t : ℝ≥0) :
    Measurable fun p : ℝ × Ω ↦ propagator σ η W p.1.toNNReal t p.2 := by
  have h : Measurable fun p : ℝ × Ω ↦ W p.1.toNNReal p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (i : ℝ) ω ↦ W i.toNNReal ω)
      (fun ω ↦ (hWc ω).comp continuous_real_toNNReal) fun i ↦ hWm _
  have h2 : Measurable fun p : ℝ × Ω ↦ W t p.2 := (hWm t).comp measurable_snd
  have h3 : Measurable fun p : ℝ × Ω ↦ ((p.1.toNNReal : ℝ≥0) : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_fst)
  exact ((measurable_const.mul (h2.sub h)).sub (measurable_const.mul
    (measurable_const.sub h3))).exp

private theorem continuous_propagator_left (hWc : ∀ ω, Continuous fun t ↦ W t ω) (σ η : ℝ)
    (t : ℝ≥0) (ω : Ω) : Continuous fun u : ℝ ↦ propagator σ η W u.toNNReal t ω := by
  have h : Continuous fun u : ℝ ↦ W u.toNNReal ω := (hWc ω).comp continuous_real_toNNReal
  unfold propagator
  fun_prop

/-- Gaussian exponential moment of a Brownian increment. -/
private theorem lintegral_exp_increment (hW : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t)
    (a c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (exp (a * (W t ω - W s ω) - c)) ∂P =
      ENNReal.ofReal (exp (a ^ 2 * ((t : ℝ) - s) / 2 - c)) := by
  have hL := hW.hasLaw_sub t s
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (exp (a * x - c)) := by fun_prop
  rw [show (∫⁻ ω, ENNReal.ofReal (exp (a * (W t ω - W s ω) - c)) ∂P) =
    ∫⁻ x, ENNReal.ofReal (exp (a * x - c)) ∂(gaussianReal 0 (nndist (t : ℝ) s)) from
      hL.lintegral_comp hmeas.aemeasurable]
  have hfac : (fun x : ℝ ↦ exp (a * x - c)) = fun x ↦ exp (-c) * exp (a * x) := by
    funext x
    rw [← exp_add]
    ring_nf
  have hint : Integrable (fun x : ℝ ↦ exp (a * x - c)) (gaussianReal 0 (nndist (t : ℝ) s)) := by
    rw [hfac]
    exact (integrable_exp_mul_gaussianReal a).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (exp_pos _).le), hfac,
    integral_const_mul]
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := nndist (t : ℝ) s)) a
  simp only [mgf, id_eq] at hm
  rw [hm, ← exp_add]
  have hd : ((nndist (t : ℝ) (s : ℝ) : ℝ≥0) : ℝ) = t - s := by
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
  rw [hd]
  ring_nf

private theorem indepFun_increments (hW : IsPreBrownianReal W P) {v u t : ℝ≥0} (hvu : v ≤ u)
    (hut : u ≤ t) : IndepFun (fun ω ↦ W t ω - W u ω) (fun ω ↦ W u ω - W v ω) P := by
  have hm : Monotone ![v, u, t] := by
    refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
    fin_cases i <;> simp [hvu, hut]
  have h := (hW.hasIndepIncrements 2 ![v, u, t] hm).indepFun (i := 1) (j := 0) (by decide)
  simpa using h

private theorem lintegral_mul_increments (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) {v u t : ℝ≥0} (hvu : v ≤ u) (hut : u ≤ t) {g h : ℝ → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ ω, g (W t ω - W u ω) * h (W u ω - W v ω) ∂P =
      (∫⁻ ω, g (W t ω - W u ω) ∂P) * ∫⁻ ω, h (W u ω - W v ω) ∂P :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hg.comp ((hWm t).sub (hWm u))) (hh.comp ((hWm u).sub (hWm v)))
    ((indepFun_increments hW hvu hut).comp hg hh)

private theorem lintegral_mul_propagator (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) {s u t : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (σ η : ℝ) :
    ∫⁻ ω, g (W t ω - W u ω) * ENNReal.ofReal (propagator σ η W s u ω) ∂P =
      (∫⁻ ω, g (W t ω - W u ω) ∂P) * ENNReal.ofReal (exp (-η * ((u : ℝ) - s))) := by
  have hh : Measurable fun x : ℝ ↦
      ENNReal.ofReal (exp (σ * x - (η + σ ^ 2 / 2) * ((u : ℝ) - s))) := by fun_prop
  have := lintegral_mul_increments hW hWm hsu hut hg hh
  unfold propagator
  rw [this, lintegral_exp_increment hW hsu]
  congr 3
  ring

private theorem lintegral_propagator_sq (hW : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t)
    (σ η : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (propagator σ η W s t ω ^ 2) ∂P =
      ENNReal.ofReal (exp ((σ ^ 2 - 2 * η) * ((t : ℝ) - s))) := by
  have h : ∀ ω, propagator σ η W s t ω ^ 2 =
      exp ((2 * σ) * (W t ω - W s ω) - 2 * (η + σ ^ 2 / 2) * ((t : ℝ) - s)) := by
    intro ω
    unfold propagator
    rw [sq, ← exp_add]
    ring_nf
  simp_rw [h]
  rw [lintegral_exp_increment hW hst]
  congr 2
  ring

variable {σ η c₀ : ℝ} {f : ℝ → ℝ}

private theorem ofReal_multPath (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hf : Continuous f)
    (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u) (hc₀ : 0 ≤ c₀) (u : ℝ≥0) (ω : Ω) :
    ENNReal.ofReal (multPath σ η c₀ f W u ω) =
      ENNReal.ofReal c₀ * ENNReal.ofReal (propagator σ η W 0 u ω) +
        ∫⁻ v in Ioc (0 : ℝ) u,
          ENNReal.ofReal (f v) * ENNReal.ofReal (propagator σ η W v.toNNReal u ω) := by
  unfold multPath
  have hcont : Continuous fun v : ℝ ↦ propagator σ η W v.toNNReal u ω * f v :=
    (continuous_propagator_left hWc σ η u ω).mul hf
  rw [ENNReal.ofReal_add (mul_nonneg hc₀ (propagator_pos σ η 0 u ω).le)
      (intervalIntegral.integral_nonneg u.coe_nonneg fun v hv ↦
        mul_nonneg (propagator_pos σ η _ u ω).le (hf0 v hv.1)),
    ENNReal.ofReal_mul hc₀, intervalIntegral.integral_of_le u.coe_nonneg,
    ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦
        mul_nonneg (propagator_pos σ η _ u ω).le (hf0 v hv.1.le))]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
  rw [ENNReal.ofReal_mul (propagator_pos σ η _ u ω).le, mul_comm]

private theorem measurable_multPath (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hf : Continuous f) (t : ℝ≥0) :
    Measurable (multPath σ η c₀ f W t) := by
  have h1 : Measurable fun ω ↦ c₀ * propagator σ η W 0 t ω :=
    measurable_const.mul (measurable_propagator hWm σ η 0 t)
  have h2 : StronglyMeasurable fun ω ↦
      ∫ u in Ioc (0 : ℝ) t, propagator σ η W u.toNNReal t ω * f u :=
    StronglyMeasurable.integral_prod_left (f := fun u ω ↦ propagator σ η W u.toNNReal t ω * f u)
      ((measurable_propagator_uncurry hWm hWc σ η t).mul
        (hf.measurable.comp measurable_fst)).stronglyMeasurable
  unfold multPath
  simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
  exact h1.add h2.measurable

private theorem meanCurve_nonneg (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u) (hc₀ : 0 ≤ c₀) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ meanCurve η c₀ f t :=
  add_nonneg (mul_nonneg hc₀ (exp_pos _).le) (intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (hf0 s hs.1) (exp_pos _).le)

/-- Independence of a later Brownian increment from the explicit path, in integrated form. -/
private theorem lintegral_mul_ofReal_multPath (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hf : Continuous f)
    (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u) (hc₀ : 0 ≤ c₀) {u t : ℝ≥0} (hut : u ≤ t) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g (W t ω - W u ω) * ENNReal.ofReal (multPath σ η c₀ f W u ω) ∂P =
      (∫⁻ ω, g (W t ω - W u ω) ∂P) * ENNReal.ofReal (meanCurve η c₀ f u) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hX : Measurable fun ω ↦ g (W t ω - W u ω) := hg.comp ((hWm t).sub (hWm u))
  have hF : ∀ ω, Measurable fun v : ℝ ↦
      ENNReal.ofReal (f v) * ENNReal.ofReal (propagator σ η W v.toNNReal u ω) := fun ω ↦
    (ENNReal.measurable_ofReal.comp hf.measurable).mul
      (ENNReal.measurable_ofReal.comp (continuous_propagator_left hWc σ η u ω).measurable)
  simp_rw [ofReal_multPath hWc hf hf0 hc₀ u, mul_add]
  rw [lintegral_add_left (f := fun ω ↦ g (W t ω - W u ω) *
    (ENNReal.ofReal c₀ * ENNReal.ofReal (propagator σ η W 0 u ω)))
    (by exact hX.mul (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (measurable_propagator hWm σ η 0 u))))]
  -- the initial-value term
  have hA : ∫⁻ ω, g (W t ω - W u ω) * (ENNReal.ofReal c₀ *
      ENNReal.ofReal (propagator σ η W 0 u ω)) ∂P =
      ENNReal.ofReal c₀ * ((∫⁻ ω, g (W t ω - W u ω) ∂P) *
        ENNReal.ofReal (exp (-η * ((u : ℝ) - (0 : ℝ≥0))))) := by
    simp_rw [mul_left_comm (g _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_propagator hW hWm (by positivity) hut hg σ η]
  -- the shedding term
  have hB : ∫⁻ ω, g (W t ω - W u ω) * (∫⁻ v in Ioc (0 : ℝ) u,
      ENNReal.ofReal (f v) * ENNReal.ofReal (propagator σ η W v.toNNReal u ω)) ∂P =
      (∫⁻ ω, g (W t ω - W u ω) ∂P) *
        ENNReal.ofReal (∫ v in (0 : ℝ)..u, f v * exp (-η * ((u : ℝ) - v))) := by
    simp_rw [← lintegral_const_mul _ (hF _)]
    rw [lintegral_lintegral_swap (((hX.comp measurable_fst).mul
      ((ENNReal.measurable_ofReal.comp (hf.measurable.comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_propagator_uncurry hWm hWc σ η u).comp measurable_swap)))).aemeasurable)]
    have hcont : Continuous fun v : ℝ ↦ f v * exp (-η * ((u : ℝ) - v)) := by fun_prop
    rw [intervalIntegral.integral_of_le u.coe_nonneg,
      ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦
          mul_nonneg (hf0 v hv.1.le) (exp_pos _).le),
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hvu : v.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hv.2
    simp_rw [mul_left_comm (g _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_propagator hW hWm hvu hut hg σ η, Real.coe_toNNReal v hv.1.le,
      ENNReal.ofReal_mul (hf0 v hv.1.le)]
    ring
  rw [hA, hB, meanCurve, ENNReal.ofReal_add (mul_nonneg hc₀ (exp_pos _).le)
    (intervalIntegral.integral_nonneg u.coe_nonneg fun s hs ↦
      mul_nonneg (hf0 s hs.1) (exp_pos _).le), ENNReal.ofReal_mul hc₀]
  simp only [NNReal.coe_zero, sub_zero]
  ring

/-- **Mean of the explicit multiplicative-noise path.** Let `W` be a pre-Brownian motion under
`P` (`IsPreBrownianReal`) with measurable coordinates and continuous paths, let `f` be continuous
with `f u ≥ 0` for `u ≥ 0`, and let `c₀ ≥ 0`. Then for every time `t`,
`E [multPath σ η c₀ f W t] = meanCurve η c₀ f t = c₀ e^{-η t} + ∫_0^t f(s) e^{-η (t - s)} ds`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 4, Eq. (6), for the solution (5) of
Theorem 3. -/
theorem integral_multPath (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hf : Continuous f) (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hc₀ : 0 ≤ c₀) (t : ℝ≥0) :
    ∫ ω, multPath σ η c₀ f W t ω ∂P = meanCurve η c₀ f t := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h := lintegral_mul_ofReal_multPath (σ := σ) (η := η) hW hWm hWc hf hf0 hc₀ (le_refl t)
    (g := fun _ ↦ 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ ?_)
    (measurable_multPath hWm hWc hf t).aestronglyMeasurable, h,
    ENNReal.toReal_ofReal (meanCurve_nonneg hf0 hc₀ t.coe_nonneg)]
  unfold multPath
  exact add_nonneg (mul_nonneg hc₀ (propagator_pos σ η 0 t ω).le)
    (intervalIntegral.integral_nonneg t.coe_nonneg fun u hu ↦
      mul_nonneg (propagator_pos σ η _ t ω).le (hf0 u hu.1))

private theorem multPath_nonneg (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u) (hc₀ : 0 ≤ c₀) (t : ℝ≥0) (ω : Ω) :
    0 ≤ multPath σ η c₀ f W t ω := by
  unfold multPath
  exact add_nonneg (mul_nonneg hc₀ (propagator_pos σ η 0 t ω).le)
    (intervalIntegral.integral_nonneg t.coe_nonneg fun u hu ↦
      mul_nonneg (propagator_pos σ η _ t ω).le (hf0 u hu.1))

private theorem propagator_div (s t : ℝ≥0) (ω : Ω) :
    propagator σ η W s t ω = propagator σ η W 0 t ω / propagator σ η W 0 s ω := by
  unfold propagator
  rw [← exp_sub]
  congr 1
  push_cast
  ring

private theorem propagator_sq (s t : ℝ≥0) (ω : Ω) :
    propagator σ η W s t ω ^ 2 =
      exp ((2 * σ) * (W t ω - W s ω) - 2 * (η + σ ^ 2 / 2) * ((t : ℝ) - s)) := by
  unfold propagator
  rw [sq, ← exp_add]
  ring_nf

private theorem multPath_eq_mul (s : ℝ≥0) (ω : Ω) :
    multPath σ η c₀ f W s ω = propagator σ η W 0 s ω *
      (c₀ + ∫ u in (0 : ℝ)..s, f u / propagator σ η W 0 u.toNNReal ω) := by
  unfold multPath
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  · ring
  · refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have h := (propagator_pos σ η (W := W) 0 u.toNNReal ω).ne'
    rw [propagator_div u.toNNReal s ω]
    field_simp

private theorem continuous_multPath_left (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hf : Continuous f) (ω : Ω) :
    Continuous fun v : ℝ ↦ multPath σ η c₀ f W v.toNNReal ω := by
  have hW' : Continuous fun u : ℝ ↦ W u.toNNReal ω := (hWc ω).comp continuous_real_toNNReal
  have hc : Continuous fun u : ℝ ↦ ((u.toNNReal : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  have he : Continuous fun u : ℝ ↦ propagator σ η W 0 u.toNNReal ω := by
    unfold propagator
    fun_prop
  have ha : Continuous fun u : ℝ ↦ f u / propagator σ η W 0 u.toNNReal ω :=
    hf.div he fun u ↦ (propagator_pos σ η 0 _ ω).ne'
  have hA : Continuous fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, f u / propagator σ η W 0 u.toNNReal ω :=
    continuous_iff_continuousAt.2 fun x ↦
      ((ha.integral_hasStrictDerivAt 0 x).hasDerivAt).continuousAt
  simp_rw [multPath_eq_mul]
  exact he.mul (continuous_const.add (hA.comp hc))

/-- `(c + ∫_0^t a)² = c² + 2 ∫_0^t a(s) (c + ∫_0^s a) ds` for continuous `a`. -/
private theorem sq_add_integral {a : ℝ → ℝ} (ha : Continuous a) (c t : ℝ) :
    (c + ∫ s in (0 : ℝ)..t, a s) ^ 2 =
      c ^ 2 + ∫ s in (0 : ℝ)..t, 2 * (a s * (c + ∫ v in (0 : ℝ)..s, a v)) := by
  have hA : ∀ x, HasDerivAt (fun s ↦ ∫ v in (0 : ℝ)..s, a v) (a x) x :=
    fun x ↦ (ha.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hAc : Continuous fun s ↦ ∫ v in (0 : ℝ)..s, a v :=
    continuous_iff_continuousAt.2 fun x ↦ (hA x).continuousAt
  have hd : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s ↦ (c + ∫ v in (0 : ℝ)..s, a v) ^ 2)
      (2 * (a x * (c + ∫ v in (0 : ℝ)..x, a v))) x := by
    intro x _
    convert ((hA x).const_add c).pow 2 using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  have hi : Continuous fun s ↦ 2 * (a s * (c + ∫ v in (0 : ℝ)..s, a v)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_same, add_zero]
  ring

/-- Pathwise square of the explicit path. -/
private theorem multPath_sq (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hf : Continuous f)
    (t : ℝ≥0) (ω : Ω) :
    multPath σ η c₀ f W t ω ^ 2 = c₀ ^ 2 * propagator σ η W 0 t ω ^ 2 +
      ∫ v in (0 : ℝ)..t, 2 * (f v * (propagator σ η W v.toNNReal t ω ^ 2 *
        multPath σ η c₀ f W v.toNNReal ω)) := by
  have hW' : Continuous fun u : ℝ ↦ W u.toNNReal ω := (hWc ω).comp continuous_real_toNNReal
  have he : Continuous fun u : ℝ ↦ propagator σ η W 0 u.toNNReal ω := by
    unfold propagator
    fun_prop
  have ha : Continuous fun u : ℝ ↦ f u / propagator σ η W 0 u.toNNReal ω :=
    hf.div he fun u ↦ (propagator_pos σ η 0 _ ω).ne'
  have hint : ∫ v in (0 : ℝ)..t, 2 * (f v * (propagator σ η W v.toNNReal t ω ^ 2 *
        multPath σ η c₀ f W v.toNNReal ω)) =
      propagator σ η W 0 t ω ^ 2 * ∫ v in (0 : ℝ)..t,
        2 * (f v / propagator σ η W 0 v.toNNReal ω * (c₀ + ∫ u in (0 : ℝ)..v,
          f u / propagator σ η W 0 u.toNNReal ω)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    have hv0 : 0 ≤ v := by
      rw [uIcc_of_le t.coe_nonneg] at hv
      exact hv.1
    have h0 := (propagator_pos σ η (W := W) 0 v.toNNReal ω).ne'
    rw [multPath_eq_mul, propagator_div v.toNNReal t ω, Real.coe_toNNReal v hv0]
    field_simp
  rw [hint, multPath_eq_mul, mul_pow, sq_add_integral ha]
  ring

private theorem measurable_multPath_uncurry (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hf : Continuous f) :
    Measurable fun p : ℝ × Ω ↦ multPath σ η c₀ f W p.1.toNNReal p.2 :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun (v : ℝ) ω ↦ multPath σ η c₀ f W v.toNNReal ω)
    (fun ω ↦ continuous_multPath_left hWc hf ω) fun _ ↦ measurable_multPath hWm hWc hf _

private theorem lintegral_ofReal_multPath_sq (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hf : Continuous f)
    (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u) (hc₀ : 0 ≤ c₀) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (multPath σ η c₀ f W t ω ^ 2) ∂P =
      ENNReal.ofReal (multVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hmc := continuous_meanCurve hf η c₀
  -- pointwise expansion
  have hexp : ∀ ω, ENNReal.ofReal (multPath σ η c₀ f W t ω ^ 2) =
      ENNReal.ofReal (c₀ ^ 2) * ENNReal.ofReal (propagator σ η W 0 t ω ^ 2) +
        ∫⁻ v in Ioc (0 : ℝ) t, ENNReal.ofReal (2 * f v) *
          (ENNReal.ofReal (propagator σ η W v.toNNReal t ω ^ 2) *
            ENNReal.ofReal (multPath σ η c₀ f W v.toNNReal ω)) := by
    intro ω
    have hcont : Continuous fun v : ℝ ↦ 2 * (f v * (propagator σ η W v.toNNReal t ω ^ 2 *
        multPath σ η c₀ f W v.toNNReal ω)) := by
      have := continuous_propagator_left hWc σ η t ω
      have := continuous_multPath_left (σ := σ) (η := η) (c₀ := c₀) hWc hf ω
      fun_prop
    rw [multPath_sq hWc hf, ENNReal.ofReal_add (by positivity)
        (intervalIntegral.integral_nonneg t.coe_nonneg fun v hv ↦ by
          have := hf0 v hv.1
          have := multPath_nonneg (σ := σ) (η := η) (W := W) hf0 hc₀ v.toNNReal ω
          positivity),
      ENNReal.ofReal_mul (sq_nonneg _), intervalIntegral.integral_of_le t.coe_nonneg,
      ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ by
          have := hf0 v hv.1.le
          have := multPath_nonneg (σ := σ) (η := η) (W := W) hf0 hc₀ v.toNNReal ω
          positivity)]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have := hf0 v hv.1.le
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hexp]
  have hm1 : Measurable fun ω ↦ ENNReal.ofReal (c₀ ^ 2) *
      ENNReal.ofReal (propagator σ η W 0 t ω ^ 2) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_propagator hWm σ η 0 t).pow_const 2))
  rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_propagator_sq hW (by positivity : (0 : ℝ≥0) ≤ t) σ η]
  have hmeas : Measurable fun p : Ω × ℝ ↦ ENNReal.ofReal (2 * f p.2) *
      (ENNReal.ofReal (propagator σ η W p.2.toNNReal t p.1 ^ 2) *
        ENNReal.ofReal (multPath σ η c₀ f W p.2.toNNReal p.1)) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (hf.measurable.comp measurable_snd))).mul
      ((ENNReal.measurable_ofReal.comp
        (((measurable_propagator_uncurry hWm hWc σ η t).comp measurable_swap).pow_const 2)).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_multPath_uncurry hWm hWc hf).comp measurable_swap)))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hcont : Continuous fun v : ℝ ↦
      2 * exp ((σ ^ 2 - 2 * η) * ((t : ℝ) - v)) * meanCurve η c₀ f v * f v := by fun_prop
  have hI : ∫⁻ v in Ioc (0 : ℝ) t, ∫⁻ ω, ENNReal.ofReal (2 * f v) *
      (ENNReal.ofReal (propagator σ η W v.toNNReal t ω ^ 2) *
        ENNReal.ofReal (multPath σ η c₀ f W v.toNNReal ω)) ∂P =
      ENNReal.ofReal (∫ v in (0 : ℝ)..t,
        2 * exp ((σ ^ 2 - 2 * η) * ((t : ℝ) - v)) * meanCurve η c₀ f v * f v) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ by
          have := hf0 v hv.1.le
          have := meanCurve_nonneg (η := η) hf0 hc₀ hv.1.le
          positivity)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hvt : v.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hv.2
    have hg : Measurable fun x : ℝ ↦ ENNReal.ofReal (exp ((2 * σ) * x -
        2 * (η + σ ^ 2 / 2) * ((t : ℝ) - v.toNNReal))) := by fun_prop
    have h := lintegral_mul_ofReal_multPath (σ := σ) (η := η) hW hWm hWc hf hf0 hc₀ hvt hg
    rw [lintegral_exp_increment hW hvt] at h
    simp_rw [propagator_sq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, Real.coe_toNNReal v hv.1.le]
    have := hf0 v hv.1.le
    have := meanCurve_nonneg (η := η) hf0 hc₀ hv.1.le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (2 * σ) ^ 2 * ((t : ℝ) - v) / 2 - 2 * (η + σ ^ 2 / 2) * ((t : ℝ) - v) =
      (σ ^ 2 - 2 * η) * ((t : ℝ) - v) by ring]
    ring
  rw [hI, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity)
    (intervalIntegral.integral_nonneg t.coe_nonneg fun v hv ↦ by
      have := hf0 v hv.1
      have := meanCurve_nonneg (η := η) hf0 hc₀ hv.1
      positivity)]
  congr 1
  unfold multVariance
  simp only [NNReal.coe_zero, sub_zero, sub_add_cancel]

/-- **Variance of the explicit multiplicative-noise path.** Let `W` be a pre-Brownian motion under
`P` (`IsPreBrownianReal`) with measurable coordinates and continuous paths, let `f` be continuous
with `f u ≥ 0` for `u ≥ 0`, and let `c₀ ≥ 0`. Then for every time `t`, `multPath σ η c₀ f W t` is
square integrable and its variance is `multVariance σ η c₀ f t`, that is
`c₀² e^{(σ² - 2η) t} + ∫_0^t 2 e^{(σ² - 2η)(t - s)} m(s) f(s) ds - m(t)²` with
`m = meanCurve η c₀ f`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 4, Eq. (7), for the solution (5) of
Theorem 3. -/
theorem variance_multPath (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hf : Continuous f) (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hc₀ : 0 ≤ c₀) (t : ℝ≥0) :
    MemLp (multPath σ η c₀ f W t) 2 P ∧
      variance (multPath σ η c₀ f W t) P = multVariance σ η c₀ f t := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hm := measurable_multPath (σ := σ) (η := η) (c₀ := c₀) hWm hWc hf t
  have h2 := lintegral_ofReal_multPath_sq (σ := σ) (η := η) hW hWm hWc hf hf0 hc₀ t
  have hnn : 0 ≤ multVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2 := by
    unfold multVariance
    rw [sub_add_cancel]
    exact add_nonneg (by positivity) (intervalIntegral.integral_nonneg t.coe_nonneg fun v hv ↦ by
      have := hf0 v hv.1
      have := meanCurve_nonneg (η := η) hf0 hc₀ hv.1
      positivity)
  have hsq : Integrable (fun ω ↦ multPath σ η c₀ f W t ω ^ 2) P := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg _), h2]
    exact ENNReal.ofReal_lt_top
  have hL : MemLp (multPath σ η c₀ f W t) 2 P :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq
  refine ⟨hL, ?_⟩
  rw [variance_eq_sub hL, integral_multPath hW hWm hWc hf hf0 hc₀ t]
  have : ∫ ω, (multPath σ η c₀ f W t ^ 2) ω ∂P = multVariance σ η c₀ f t +
      meanCurve η c₀ f t ^ 2 := by
    simp only [Pi.pow_apply]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg _)
      (hm.pow_const 2).aestronglyMeasurable, h2, ENNReal.toReal_ofReal hnn]
  rw [this]
  ring

end Explicit

end Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
