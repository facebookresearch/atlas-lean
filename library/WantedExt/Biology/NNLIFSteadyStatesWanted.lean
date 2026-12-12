/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Domains.Biology.Neuroscience.NNLIFBlowUp

@[expose] public section

namespace WantedExt.Biology.NNLIFSteadyStatesWanted

open MeasureTheory
open scoped ContDiff

open NNLIFBlowUpWanted (IsGlobalWeakSolution weakIntegrand)

/-!
# Steady states and relaxation of the NNLIF population model

Target statements for the steady-state theory of the nonlinear noisy leaky integrate-and-fire
(NNLIF) population model of Cáceres, Carrillo and Perthame, whose blow-up theorem is stated in
`WantedExt.Biology.NNLIFBlowUpWanted`. The density `p(v, t)` of neurons at voltage `v ≤ V_F` and
the mean firing rate `N(t)` solve the Fokker–Planck problem

`∂ₜp + ∂ᵥ[h(v, N) p] - a(N) ∂ᵥ²p = δ(v - V_R) N(t)`,  `p(V_F, t) = 0`,
`N(t) = -a(N) ∂ᵥp(V_F, t)`,

with drift `h(v, N) = b N - v`, reset `V_R < V_F` and diffusion `a(N)`.

## How the stationary problem is described here

For a fixed firing rate the stationary problem is linear. Integrating
`∂ᵥ[(v - b N) p + a(N) ∂ᵥp] + N δ(v - V_R) = 0` twice, with `p(V_F) = 0` and
`N = -a(N) ∂ᵥp(V_F)`, the source finds that its solutions with the regularity it assumes
(continuous on `(-∞, V_F]`, `C¹` off `V_R` and Lipschitz at `V_R`) are exactly the profiles
`steadyProfile` at a rate `N > 0` of unit mass (Section 3.1, eqs. (3.1)–(3.3)); `IsSteadyState`
is that description. For `a(N) > 0`, rescaling the voltage by `√a(N)` turns unit mass into the
fixed-point equation `N I(N) = 1` for the normalization integral `normalization` (the source's `I`,
eq. (3.6)), which is how the source counts steady states. A profile of this Gaussian-integral
shape, in another parameterization and for another model, is
`WantedExt.Biology.PopulationFokkerPlanckWanted.stationaryProfile`.

## The condition `0 < V_R` under linear diffusion

The source's Corollary 3.5 carries the conditions of Theorem 3.1 with `2 a₀ b` replaced by
`2 a₀ b + 2 a₁ V_R`. Its item (i), second alternative, and its item (ii) are stated without
`0 < V_R`, and are false without it: for `V_R = -1`, `V_F = 0`, `a₀ = 1/10`, `a₁ = 1` and
`b = 3` both conditions hold, while `b > max(2 (V_F - V_R), 2 V_F I(0)) = 2` puts the instance in
the non-existence regime of the same corollary's item (iii). In Theorem 3.1 the condition
`0 < 2 a₀ b < (V_F - V_R)² V_R` forces `0 < V_R`, and the argument behind these items — bounding
`I(N)` from below for `N < V_R / b` — uses that. The statements below therefore add `0 < V_R`,
and their docstrings record that the source leaves it out.

## Relaxation in the linear case

The relaxation statements concern `b = 0`, `a ≡ a₀`, for weak solutions that are fast decaying at
`-∞` (`IsFastDecayingWeakSolution`): weak solutions whose weak formulation holds in the
space-time form of eq. (2.1) against tests of algebraic growth in the voltage. Tests `ψ(t) φ(v)`
turn that form into the source's eq. (2.2) for such `φ`, which is how the source states the
condition. `IsRegularDominatedSolution` collects the regularity and the domination by the steady
state that the source assumes throughout its Section 4: the density is `C²` in the voltage on
each side of the reset — across it the jump `a₀ (∂ᵥp(V_R⁻) - ∂ᵥp(V_R⁺)) = N` that integrating
the equation gives rules smoothness out, and the source's Section 1 displays that jump condition
without the diffusion factor — vanishes at the threshold, is differentiable in time, and gives
the firing rate through the threshold flux as in eq. (4.1).
-/

/-- The stationary density profile of the NNLIF model at firing rate `N`, for drift
`h(v, N) = b N - v`, diffusion `a(N)`, reset `V_R` and threshold `V_F`. For `V_R < V_F`, `N > 0`,
`a(N) > 0` and `v ≤ V_F`:

`p(v) = (N / a(N)) exp(-(v - b N)² / (2 a(N))) ∫_{max(v, V_R)}^{V_F} exp((w - b N)² / (2 a(N))) dw`.

Above the threshold the definition integrates over the empty set, so its value is zero.

Source: M. J. Cáceres, J. A. Carrillo and B. Perthame, "Analysis of Nonlinear Noisy
Integrate&Fire Neuron Models: blow-up and steady states", Journal of Mathematical Neuroscience
1 (2011), 7, eq. (3.2), https://doi.org/10.1186/2190-8567-1-7; preprint arXiv:1010.4683. -/
noncomputable def steadyProfile (V_R V_F b : ℝ) (a : ℝ → ℝ) (N v : ℝ) : ℝ :=
  (N / a N) * Real.exp (-((v - b * N) ^ 2) / (2 * a N)) *
    ∫ w in Set.Ioc (max v V_R) V_F, Real.exp ((w - b * N) ^ 2 / (2 * a N))

/-- A steady state of the NNLIF model with drift `h(v, N) = b N - v`, diffusion `a(N)`, reset
`V_R` and threshold `V_F`: a positive firing rate `N` together with the stationary density
`steadyProfile` it determines on `(-∞, V_F]`, of unit mass. This is the description of the
stationary solutions that the source arrives at, its unit-mass condition being eq. (3.3).

Source: Cáceres, Carrillo and Perthame (2011), Section 3.1, eqs. (3.1)–(3.3). -/
structure IsSteadyState (V_R V_F b : ℝ) (a : ℝ → ℝ) (p : ℝ → ℝ) (N : ℝ) : Prop where
  /-- The stationary firing rate is positive. -/
  rate_pos : 0 < N
  /-- On the voltage domain `(-∞, V_F]` the density is the stationary profile of rate `N`. -/
  profile : Set.EqOn p (steadyProfile V_R V_F b a N) (Set.Iic V_F)
  /-- The stationary density is a probability density on `(-∞, V_F)`. -/
  unit_mass : ∫ v in Set.Iio V_F, p v = 1

/-- The normalization integral `I(N)` of the NNLIF stationary profile, in the rescaled variables
`z = (v - b N) / √a(N)`, `w_F = (V_F - b N) / √a(N)` and `w_R = (V_R - b N) / √a(N)`:

`I(N) = ∫_{-∞}^{w_F} exp(-z² / 2) [∫_{max(z, w_R)}^{w_F} exp(u² / 2) du] dz`.

Source: Cáceres, Carrillo and Perthame (2011), eqs. (3.5)–(3.6). -/
noncomputable def normalization (V_R V_F b : ℝ) (a : ℝ → ℝ) (N : ℝ) : ℝ :=
  ∫ z in Set.Iio ((V_F - b * N) / Real.sqrt (a N)),
    Real.exp (-(z ^ 2) / 2) *
      ∫ u in Set.Ioc (max z ((V_R - b * N) / Real.sqrt (a N)))
          ((V_F - b * N) / Real.sqrt (a N)), Real.exp (u ^ 2 / 2)

/-- **A bound on the normalization integral at zero firing rate.** For constant diffusion
`a(N) = a₀ > 0` and reset `V_R < V_F`, the normalization integral `normalization` of the
stationary profile satisfies

`I(0) ≤ √(2π) ((V_F - V_R) / √a₀) exp(max(V_R², V_F²) / (2 a₀))`.

Source: Cáceres, Carrillo and Perthame (2011), eq. (3.12), its first expression. -/
public theorem_wanted normalization_zero_le
    (V_R V_F a₀ b : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀) :
    normalization V_R V_F b (fun _ => a₀) 0 ≤
      Real.sqrt (2 * Real.pi) * ((V_F - V_R) / Real.sqrt a₀) *
        Real.exp (max (V_R ^ 2) (V_F ^ 2) / (2 * a₀))

/-- **An inhibitory NNLIF network has exactly one steady state.** For drift `h(v, N) = b N - v`
with connectivity `b < 0`, constant diffusion `a(N) = a₀ > 0` and reset `V_R < V_F`, exactly one
firing rate `N` carries a steady state `(p, N)` of the NNLIF model; the stationary density is then
the profile `steadyProfile` of that rate.

Source: Cáceres, Carrillo and Perthame (2011), Theorem 3.1(i), the case `b < 0`. -/
public theorem_wanted steadyState_rate_unique_of_inhibitory
    (V_R V_F a₀ b : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀) (hb : b < 0) :
    ∃! N : ℝ, ∃ p : ℝ → ℝ, IsSteadyState V_R V_F b (fun _ => a₀) p N

/-- **A weakly excitatory NNLIF network has exactly one steady state.** For constant diffusion
`a(N) = a₀ > 0` and reset `V_R < V_F` there is a connectivity threshold `b₀ > 0` such that for
every `0 < b < b₀`, with drift `h(v, N) = b N - v`, exactly one firing rate `N` carries a steady
state `(p, N)` of the NNLIF model; the stationary density is then the profile `steadyProfile` of
that rate.

Source: Cáceres, Carrillo and Perthame (2011), Theorem 3.1(i), the case of small `b > 0`. -/
public theorem_wanted steadyState_rate_unique_of_small_connectivity
    (V_R V_F a₀ : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ →
      ∃! N : ℝ, ∃ p : ℝ → ℝ, IsSteadyState V_R V_F b (fun _ => a₀) p N

/-- **Existence of a steady state for moderate excitatory connectivity.** Take drift
`h(v, N) = b N - v`, constant diffusion `a(N) = a₀ > 0` and reset `V_R < V_F`. Under either
`0 < b < V_F - V_R` or `0 < 2 a₀ b < (V_F - V_R)² V_R`, the NNLIF model has at least one steady
state `(p, N)`.

Source: Cáceres, Carrillo and Perthame (2011), Theorem 3.1(ii), conditions (3.8) and (3.9). -/
public theorem_wanted exists_steadyState
    (V_R V_F a₀ b : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀)
    (hb : (0 < b ∧ b < V_F - V_R) ∨
      (0 < 2 * a₀ * b ∧ 2 * a₀ * b < (V_F - V_R) ^ 2 * V_R)) :
    ∃ (p : ℝ → ℝ) (N : ℝ), IsSteadyState V_R V_F b (fun _ => a₀) p N

/-- **Two steady states for strong excitatory connectivity with small noise.** Take drift
`h(v, N) = b N - v`, constant diffusion `a(N) = a₀ > 0` and reset `V_R < V_F`. If both
`2 a₀ b < (V_F - V_R)² V_R` and `b > V_F - V_R` hold, the NNLIF model has at least two steady
states, with distinct firing rates.

Source: Cáceres, Carrillo and Perthame (2011), Theorem 3.1(iii). -/
public theorem_wanted exists_two_steadyStates
    (V_R V_F a₀ b : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀)
    (hnoise : 2 * a₀ * b < (V_F - V_R) ^ 2 * V_R) (hb : V_F - V_R < b) :
    ∃ (p₁ p₂ : ℝ → ℝ) (N₁ N₂ : ℝ), N₁ ≠ N₂ ∧
      IsSteadyState V_R V_F b (fun _ => a₀) p₁ N₁ ∧
      IsSteadyState V_R V_F b (fun _ => a₀) p₂ N₂

/-- **No steady state at high connectivity.** Take drift `h(v, N) = b N - v`, constant diffusion
`a(N) = a₀ > 0` and reset `V_R < V_F`. If `b > max(2 (V_F - V_R), 2 V_F I(0))`, where `I` is the
normalization integral `normalization`, the NNLIF model has no steady state.

Source: Cáceres, Carrillo and Perthame (2011), Theorem 3.1(iv), condition (3.10). -/
public theorem_wanted not_exists_steadyState_of_high_connectivity
    (V_R V_F a₀ b : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀)
    (hb : max (2 * (V_F - V_R)) (2 * V_F * normalization V_R V_F b (fun _ => a₀) 0) < b) :
    ¬ ∃ (p : ℝ → ℝ) (N : ℝ), IsSteadyState V_R V_F b (fun _ => a₀) p N

/-- **Existence of a steady state under linear diffusion.** Take drift `h(v, N) = b N - v`,
diffusion `a(N) = a₀ + a₁ N` with `a₀, a₁ > 0`, and reset `V_R < V_F`. Under either
`b < V_F - V_R`, or `0 < V_R` and `b > 0` together with
`2 a₀ b + 2 a₁ V_R < (V_F - V_R)² V_R`, the NNLIF model has at least one steady state `(p, N)`.

Source: Cáceres, Carrillo and Perthame (2011), Corollary 3.5(i), which states the second
alternative without the condition `0 < V_R`. -/
public theorem_wanted exists_steadyState_linearDiffusion
    (V_R V_F a₀ a₁ b : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hb : b < V_F - V_R ∨
      (0 < V_R ∧ 0 < b ∧ 2 * a₀ * b + 2 * a₁ * V_R < (V_F - V_R) ^ 2 * V_R)) :
    ∃ (p : ℝ → ℝ) (N : ℝ), IsSteadyState V_R V_F b (fun n => a₀ + a₁ * n) p N

/-- **Two steady states under linear diffusion.** Take drift `h(v, N) = b N - v`, diffusion
`a(N) = a₀ + a₁ N` with `a₀, a₁ > 0`, reset `0 < V_R < V_F`. If both
`2 a₀ b + 2 a₁ V_R < (V_F - V_R)² V_R` and `b > V_F - V_R` hold, the NNLIF model has at least two
steady states, with distinct firing rates.

Source: Cáceres, Carrillo and Perthame (2011), Corollary 3.5(ii), which states it without the
condition `0 < V_R`. -/
public theorem_wanted exists_two_steadyStates_linearDiffusion
    (V_R V_F a₀ a₁ b : ℝ) (hreset : V_R < V_F) (hV_R : 0 < V_R) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hnoise : 2 * a₀ * b + 2 * a₁ * V_R < (V_F - V_R) ^ 2 * V_R) (hb : V_F - V_R < b) :
    ∃ (p₁ p₂ : ℝ → ℝ) (N₁ N₂ : ℝ), N₁ ≠ N₂ ∧
      IsSteadyState V_R V_F b (fun n => a₀ + a₁ * n) p₁ N₁ ∧
      IsSteadyState V_R V_F b (fun n => a₀ + a₁ * n) p₂ N₂

/-- **No steady state at high connectivity under linear diffusion.** Take drift
`h(v, N) = b N - v`, diffusion `a(N) = a₀ + a₁ N` with `a₀, a₁ > 0`, and reset `V_R < V_F`. If
`b > max(2 (V_F - V_R), 2 V_F I(0))`, where `I` is the normalization integral `normalization`, the
NNLIF model has no steady state.

Source: Cáceres, Carrillo and Perthame (2011), Corollary 3.5(iii). -/
public theorem_wanted not_exists_steadyState_linearDiffusion_of_high_connectivity
    (V_R V_F a₀ a₁ b : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hb : max (2 * (V_F - V_R))
      (2 * V_F * normalization V_R V_F b (fun n => a₀ + a₁ * n) 0) < b) :
    ¬ ∃ (p : ℝ → ℝ) (N : ℝ), IsSteadyState V_R V_F b (fun n => a₀ + a₁ * n) p N

/-- Smooth tests on the closed voltage-time domain whose values, time derivative, second voltage
derivative and `v ∂φ/∂v` grow at most algebraically in `v` on its interior. These are the test
functions "growing algebraically in `v`" against which a weak solution fast decaying at `-∞` is
required to satisfy the weak formulation; the bounded tests
`NNLIFBlowUpWanted.IsAdmissibleTest` form a subclass of the tests in the source's Definition 2.1.

Source: Cáceres, Carrillo and Perthame (2011), Section 2, the paragraph defining weak solutions
fast decaying at `-∞`. -/
def IsAlgebraicGrowthTest (V_F T : ℝ) (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ φ (Set.Iic V_F ×ˢ Set.Icc 0 T) ∧
    ∃ (C : ℝ) (k : ℕ), ∀ v ∈ Set.Iio V_F, ∀ t ∈ Set.Ioo 0 T,
      |φ (v, t)| ≤ C * (1 + |v|) ^ k ∧
        |deriv (fun s => φ (v, s)) t| ≤ C * (1 + |v|) ^ k ∧
        |iteratedDeriv 2 (fun w => φ (w, t)) v| ≤ C * (1 + |v|) ^ k ∧
        |v * deriv (fun w => φ (w, t)) v| ≤ C * (1 + |v|) ^ k

/-- A global NNLIF weak solution that is *fast decaying at `-∞`*: a weak solution in the sense of
`NNLIFBlowUpWanted.IsGlobalWeakSolution` whose weak formulation, in the space-time form of the
source's eq. (2.1), also holds against the test functions of algebraic growth
`IsAlgebraicGrowthTest`, with all four pairings finite.

Source: Cáceres, Carrillo and Perthame (2011), Definition 2.1 and the paragraph of Section 2
defining solutions fast decaying at `-∞`. -/
structure IsFastDecayingWeakSolution (V_R V_F : ℝ) (h : ℝ → ℝ → ℝ) (a p₀ : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ) : Prop extends IsGlobalWeakSolution V_R V_F h a p₀ p N where
  /-- The weak formulation also holds against tests of algebraic growth in the voltage. -/
  algebraic_growth_formulation : ∀ T : ℝ, 0 < T → ∀ φ : ℝ × ℝ → ℝ,
    IsAlgebraicGrowthTest V_F T φ →
      IntegrableOn (weakIntegrand h a p N φ) (Set.Iio V_F ×ˢ Set.Ioo 0 T) ∧
      IntegrableOn (fun v => p₀ v * φ (v, 0)) (Set.Iio V_F) ∧
      IntegrableOn (fun v => p T v * φ (v, T)) (Set.Iio V_F) ∧
      IntegrableOn (fun t => N t * (φ (V_R, t) - φ (V_F, t))) (Set.Ioo 0 T) ∧
      (∫ t in Set.Ioo 0 T, ∫ v in Set.Iio V_F, weakIntegrand h a p N φ (v, t)) =
        (∫ t in Set.Ioo 0 T, N t * (φ (V_R, t) - φ (V_F, t))) +
          (∫ v in Set.Iio V_F, p₀ v * φ (v, 0)) -
          (∫ v in Set.Iio V_F, p T v * φ (v, T))

/-- The regularity and domination that the source assumes of the solutions of its linear problem
with diffusion `a₀`: at each positive time the density is continuous up to the threshold, where it
vanishes, is twice continuously differentiable in the voltage on each side of the reset `V_R`,
and gives the firing rate through the threshold flux `N(t) = -a₀ ∂ᵥp(V_F, t)`; it is
differentiable in time; and on each time interval `[0, T]` it is dominated by a multiple
`C_T p_∞` of the steady state.

Source: Cáceres, Carrillo and Perthame (2011), eq. (4.1) and the standing assumption stated
before Theorem 4.1 in its Section 4. -/
structure IsRegularDominatedSolution (V_R V_F a₀ : ℝ) (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ)
    (pInf : ℝ → ℝ) : Prop where
  /-- At each positive time the density is continuous up to the threshold. -/
  continuousOn : ∀ t ∈ Set.Ioi (0 : ℝ), ContinuousOn (fun v => p t v) (Set.Iic V_F)
  /-- Below the reset the density is `C²` in the voltage. -/
  contDiffOn_below : ∀ t ∈ Set.Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun v => p t v) (Set.Iic V_R)
  /-- Between the reset and the threshold the density is `C²` in the voltage. -/
  contDiffOn_above : ∀ t ∈ Set.Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun v => p t v) (Set.Icc V_R V_F)
  /-- The density vanishes at the threshold. -/
  threshold : ∀ t ∈ Set.Ioi (0 : ℝ), p t V_F = 0
  /-- The firing rate is the outgoing flux at the threshold. -/
  firing_flux : ∀ t ∈ Set.Ioi (0 : ℝ),
    N t = -a₀ * derivWithin (fun v => p t v) (Set.Iic V_F) V_F
  /-- The density is differentiable in time. -/
  differentiableAt_time : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ v ∈ Set.Iio V_F,
    DifferentiableAt ℝ (fun s => p s v) t
  /-- On every bounded time interval the density is dominated by a multiple of the steady state. -/
  dominated : ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧
    ∀ t ∈ Set.Icc 0 T, ∀ v ∈ Set.Iio V_F, p t v ≤ C * pInf v

/-- The relative entropy `∫_{-∞}^{V_F} p_∞(v) G(q(v) / p_∞(v)) dv` of a density `q` with respect
to the steady state `p_∞`, for a convex function `G`.

Source: Cáceres, Carrillo and Perthame (2011), the left-hand side of eq. (4.3) in its
Theorem 4.1. -/
noncomputable def relativeEntropy (V_F : ℝ) (G pInf q : ℝ → ℝ) : ℝ :=
  ∫ v in Set.Iio V_F, pInf v * G (q v / pInf v)

/-- The dissipation of the relative entropy of the NNLIF density with respect to the steady state
`(p_∞, N_∞)`: the firing term, minus `N_∞` times the Bregman divergence of `G` at the reset voltage,

`-N_∞ [G(N/N_∞) - G(p/p_∞) - (N/N_∞ - p/p_∞) G'(p/p_∞)]|_{v = V_R}`,

minus the diffusion term `a₀ ∫_{-∞}^{V_F} p_∞ G''(p/p_∞) (∂ᵥ(p/p_∞))² dv`.

Source: Cáceres, Carrillo and Perthame (2011), the right-hand side of eq. (4.3). -/
noncomputable def entropyDissipation (V_R V_F a₀ : ℝ) (G pInf : ℝ → ℝ) (nInf : ℝ)
    (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(nInf * (G (N t / nInf) - G (p t V_R / pInf V_R) -
      (N t / nInf - p t V_R / pInf V_R) * deriv G (p t V_R / pInf V_R))) -
    a₀ * ∫ v in Set.Iio V_F, pInf v * iteratedDeriv 2 G (p t v / pInf v) *
      deriv (fun w => p t w / pInf w) v ^ 2

/-- **The relative entropy of the linear NNLIF model dissipates.** Take the linear model, drift
`h(v, N) = -v` and constant diffusion `a(N) = a₀ > 0`, with reset `V_R < V_F` and steady state
`(p_∞, N_∞)`. Let `(p, N)` be a weak solution fast decaying at `-∞` whose initial density `p⁰` is
nonnegative, integrable, of unit mass and the time-zero slice of `p`, and which has the
regularity and domination the source assumes; let `G` be a smooth convex function on `[0, ∞)`.
Then at every positive time the relative entropy `∫_{-∞}^{V_F} p_∞ G(p/p_∞)` is differentiable
with derivative the entropy dissipation `entropyDissipation`, which is nonpositive:

`d/dt ∫ p_∞ G(p/p_∞) = -N_∞ [G(N/N_∞) - G(p/p_∞) - (N/N_∞ - p/p_∞) G'(p/p_∞)]|_{V_R}`
`  - a₀ ∫ p_∞ G''(p/p_∞) (∂ᵥ(p/p_∞))² dv ≤ 0`.

Source: Cáceres, Carrillo and Perthame (2011), Theorem 4.1, eq. (4.3), under the standing
assumptions stated at the start of its Section 4. -/
public theorem_wanted relativeEntropy_hasDerivAt_entropyDissipation
    (V_R V_F a₀ : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀)
    (pInf p₀ G : ℝ → ℝ) (nInf : ℝ) (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ)
    (hsteady : IsSteadyState V_R V_F 0 (fun _ => a₀) pInf nInf)
    (hsol : IsFastDecayingWeakSolution V_R V_F (fun v _ => -v) (fun _ => a₀) p₀ p N)
    (hreg : IsRegularDominatedSolution V_R V_F a₀ p N pInf)
    (hp₀_nonneg : ∀ᵐ v ∂(volume.restrict (Set.Iio V_F)), 0 ≤ p₀ v)
    (hp₀_integrable : IntegrableOn p₀ (Set.Iio V_F))
    (hp₀_mass : ∫ v in Set.Iio V_F, p₀ v = 1)
    (hp₀_initial : ∀ᵐ v ∂(volume.restrict (Set.Iio V_F)), p 0 v = p₀ v)
    (hG : ContDiff ℝ ∞ G) (hGconvex : ConvexOn ℝ (Set.Ici 0) G) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s => relativeEntropy V_F G pInf (p s))
          (entropyDissipation V_R V_F a₀ G pInf nInf p N t) t ∧
        entropyDissipation V_R V_F a₀ G pInf nInf p N t ≤ 0

/-- **Exponential relaxation to the steady state of the linear NNLIF model.** Take the linear
model, drift `h(v, N) = -v` and constant diffusion `a(N) = a₀ > 0`, with reset `V_R < V_F` and
steady state `(p_∞, N_∞)`. There is a rate `ν > 0`, a Poincaré constant for the weight `p_∞`, such
that every weak solution `(p, N)` fast decaying at `-∞` whose initial density `p⁰` is nonnegative,
integrable, of unit mass and the time-zero slice of `p`, and which has the regularity and
domination the source assumes, obeys

`∫_{-∞}^{V_F} p_∞ ((p(v, t) - p_∞(v)) / p_∞(v))² dv`
`  ≤ exp(-2 a₀ ν t) ∫_{-∞}^{V_F} p_∞ ((p⁰(v) - p_∞(v)) / p_∞(v))² dv`

for every time `t ≥ 0`.

Source: Cáceres, Carrillo and Perthame (2011), Corollary 4.3, with the Poincaré inequality of its
Proposition 4.2, under the standing assumptions stated at the start of its Section 4. -/
public theorem_wanted exists_exponential_decay_of_relativeEntropy
    (V_R V_F a₀ : ℝ) (hreset : V_R < V_F) (ha₀ : 0 < a₀) (pInf : ℝ → ℝ) (nInf : ℝ)
    (hsteady : IsSteadyState V_R V_F 0 (fun _ => a₀) pInf nInf) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ (p₀ : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ),
      IsFastDecayingWeakSolution V_R V_F (fun v _ => -v) (fun _ => a₀) p₀ p N →
      IsRegularDominatedSolution V_R V_F a₀ p N pInf →
      (∀ᵐ v ∂(volume.restrict (Set.Iio V_F)), 0 ≤ p₀ v) →
      IntegrableOn p₀ (Set.Iio V_F) →
      (∫ v in Set.Iio V_F, p₀ v) = 1 →
      (∀ᵐ v ∂(volume.restrict (Set.Iio V_F)), p 0 v = p₀ v) →
      ∀ t ∈ Set.Ici (0 : ℝ),
        (∫ v in Set.Iio V_F, pInf v * ((p t v - pInf v) / pInf v) ^ 2) ≤
          Real.exp (-2 * a₀ * ν * t) *
            ∫ v in Set.Iio V_F, pInf v * ((p₀ v - pInf v) / pInf v) ^ 2

end WantedExt.Biology.NNLIFSteadyStatesWanted
