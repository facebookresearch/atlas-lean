/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.SpeedMeasure
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Stochastic exponential driven by a one-dimensional diffusion

Mijatović and Urusov consider a diffusion `dY = μ(Y) dt + σ(Y) dW` on an interval `J = (l, r)`,
with Borel coefficients satisfying the Engelbert–Schmidt conditions, absorbed after its exit time
`ζ` at the endpoint where it exits, and the stochastic exponential
`Z_t = exp (∫_0^{t∧ζ} b(Y) dW - ½ ∫_0^{t∧ζ} b²(Y) du)`, set to `0` after `ζ` when
`∫_0^ζ b²(Y) du = ∞`. Their deterministic criteria for the martingale property of `Z` are in
terms of the scale functions `s` and `s̃` of `Y` and of the auxiliary diffusion with drift
`μ + b σ`, and of the classification of the endpoints of `J` as good or bad.

This file defines these objects. The deterministic part (the Engelbert–Schmidt conditions,
`ρ`, `ρ̃`, `s`, `s̃`, their values at the endpoints and good and bad endpoints) is stated exactly.
For the stochastic part, Brownian motion for a filtration is spelled out by hypotheses (fields of
`IsDiffusionSolution`), as for `ProbabilityTheory.itoIntegral`, and stochastic integrals before
the exit time are localized versions of `ProbabilityTheory.itoIntegral`.

The scale formulas are totalized; their interpretation uses the integrability hypotheses below.
In the definitions of good endpoints and of stochastic integrals, integrability is required as a
`Prop` (`IntegrableOn`, `IntervalIntegrable`). Integrals of squares are taken in `ℝ≥0∞`, and the
values of the scale functions at the endpoints are suprema and infima in `EReal`.

## References

[A. Mijatović and M. Urusov, *On the martingale property of certain local martingales* (§2,
(4)–(8), (15)–(19), (24) and (26), and the definitions of exiting at an endpoint and of good and
bad endpoints, arXiv v3 pp. 3–6)][mijatovic2010martingale]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Domains.Economics.Finance.DiffusionStochasticExponential

/-! ### The deterministic part -/

/-- **State space of the diffusion.** For endpoints `-∞ ≤ l < r ≤ ∞`, given in `EReal`, the state
space is the open interval `J = (l, r)` of real numbers.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, the state space J)][mijatovic2010martingale]. -/
def stateSpace (l r : EReal) : Set ℝ :=
  {x | l < x ∧ (x : EReal) < r}

/-- **Local integrability on the state space.** A function `f : ℝ → ℝ` is in `L¹_loc(J)` if it is
integrable on every compact interval `[a, b]` with `l < a` and `b < r`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, the class L¹_loc(J) after (6))][mijatovic2010martingale]. -/
def LocIntOnState (l r : EReal) (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, l < a → (b : EReal) < r → IntegrableOn f (Set.Icc a b)

/-- **Engelbert–Schmidt conditions.** Borel functions `μ, σ : ℝ → ℝ` satisfy the
Engelbert–Schmidt conditions on `J = (l, r)` if `σ(x) ≠ 0` for every `x ∈ J` and
`1/σ²` and `μ/σ²` are in `L¹_loc(J)`. The values of `μ` and `σ` outside `J` play no role.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, the setting of (4) and conditions (5) and (6))][mijatovic2010martingale]. -/
def IsEngelbertSchmidt (l r : EReal) (μ σ : ℝ → ℝ) : Prop :=
  Measurable μ ∧ Measurable σ ∧ (∀ x ∈ stateSpace l r, σ x ≠ 0) ∧
    LocIntOnState l r (fun x => 1 / σ x ^ 2) ∧ LocIntOnState l r (fun x => μ x / σ x ^ 2)

/-- **Density of the scale function.** For a reference point `c` and `x`,
`ρ(x) = exp (-∫_c^x 2μ/σ²)`: the library's `scaleDensityFrom` for the drift `μ` and the variance
coefficient `σ²`. The interval integral is the true integral for `c, x ∈ J` under the
Engelbert–Schmidt conditions; its value elsewhere is not used.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, equation (16))][mijatovic2010martingale]. -/
noncomputable abbrev scaleDensity (μ σ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  MathlibExt.Probability.Diffusion.scaleDensityFrom μ (fun y => σ y ^ 2) c x

/-- **Density of the auxiliary scale function.** For a reference point `c` and `x`,
`ρ̃(x) = ρ(x) exp (-∫_c^x 2b/σ)`. The interval integral is the true integral for `c, x ∈ J` under
the Engelbert–Schmidt conditions with Borel `b` and `b²/σ² ∈ L¹_loc(J)` (so `b/σ ∈ L¹_loc(J)`).
Its value elsewhere is not used.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, equation (17))][mijatovic2010martingale]. -/
noncomputable def scaleDensityTilde (μ σ b : ℝ → ℝ) (c x : ℝ) : ℝ :=
  scaleDensity μ σ c x * Real.exp (-∫ y in c..x, 2 * b y / σ y)

/-- **Scale function.** For a reference point `c` and `x`, `s(x) = ∫_c^x ρ`. For `c, x ∈ J` under
the Engelbert–Schmidt conditions, `ρ` is continuous and positive on `J`, so the integral is the
true integral.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, equation (18))][mijatovic2010martingale]. -/
noncomputable def scale (μ σ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ∫ y in c..x, scaleDensity μ σ c y

/-- **Auxiliary scale function.** For a reference point `c` and `x`, `s̃(x) = ∫_c^x ρ̃`, the scale
function of the auxiliary diffusion. For `c, x ∈ J` under the Engelbert–Schmidt conditions and
Borel `b` with `b²/σ² ∈ L¹_loc(J)`, the integral is the true integral.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, equation (19))][mijatovic2010martingale]. -/
noncomputable def scaleTilde (μ σ b : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ∫ y in c..x, scaleDensityTilde μ σ b c y

/-- **Scale function at the right endpoint.** For `l < r` and `c ∈ J`, under the
Engelbert–Schmidt conditions the scale is increasing, so `s(r) = sup_{x ∈ J} s(x) ∈ (-∞, ∞]`
is the monotone limit `lim_{x↑r} s(x)`. The supremum is taken in `EReal`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, the extension of s to the closure of J)][mijatovic2010martingale]. -/
noncomputable def scaleAtRight (l r : EReal) (μ σ : ℝ → ℝ) (c : ℝ) : EReal :=
  ⨆ x ∈ stateSpace l r, (scale μ σ c x : EReal)

/-- **Scale function at the left endpoint.** For `l < r` and `c ∈ J`, under the
Engelbert–Schmidt conditions `s(l) = inf_{x ∈ J} s(x) ∈ [-∞, ∞)` is the monotone limit
`lim_{x↓l} s(x)`. The infimum is taken in `EReal`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, the extension of s to the closure of J)][mijatovic2010martingale]. -/
noncomputable def scaleAtLeft (l r : EReal) (μ σ : ℝ → ℝ) (c : ℝ) : EReal :=
  ⨅ x ∈ stateSpace l r, (scale μ σ c x : EReal)

/-- **Auxiliary scale function at the right endpoint.** For `l < r` and `c ∈ J`, under the
Engelbert–Schmidt conditions with Borel `b` and `b²/σ² ∈ L¹_loc(J)`, the supremum
`s̃(r) = sup_{x ∈ J} s̃(x)` in `EReal` is the monotone limit `lim_{x↑r} s̃(x)`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, the extension of s̃ to the closure of J)][mijatovic2010martingale]. -/
noncomputable def scaleTildeAtRight (l r : EReal) (μ σ b : ℝ → ℝ) (c : ℝ) : EReal :=
  ⨆ x ∈ stateSpace l r, (scaleTilde μ σ b c x : EReal)

/-- **Auxiliary scale function at the left endpoint.** For `l < r` and `c ∈ J`, under the
Engelbert–Schmidt conditions with Borel `b` and `b²/σ² ∈ L¹_loc(J)`, the infimum
`s̃(l) = inf_{x ∈ J} s̃(x)` in `EReal` is the monotone limit `lim_{x↓l} s̃(x)`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, the extension of s̃ to the closure of J)][mijatovic2010martingale]. -/
noncomputable def scaleTildeAtLeft (l r : EReal) (μ σ b : ℝ → ℝ) (c : ℝ) : EReal :=
  ⨅ x ∈ stateSpace l r, (scaleTilde μ σ b c x : EReal)

/-- **Good right endpoint.** The endpoint `r` is good if `s(r) < ∞` and
`(s(r) - s) b² / (ρ σ²)` is integrable on `(x, r)` for some `x ∈ J`. Integrability is required as
a `Prop`, and `s(r)` is used as a real number only when it is finite (it is at least `s(x) > -∞`).

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, condition (24) and the class L¹_loc(r−))][mijatovic2010martingale]. -/
def IsGoodRight (l r : EReal) (μ σ b : ℝ → ℝ) (c : ℝ) : Prop :=
  scaleAtRight l r μ σ c < ⊤ ∧ ∃ x ∈ stateSpace l r,
    IntegrableOn (fun y => ((scaleAtRight l r μ σ c).toReal - scale μ σ c y) * b y ^ 2 /
      (scaleDensity μ σ c y * σ y ^ 2)) {y | x < y ∧ (y : EReal) < r}

/-- **Good left endpoint.** The endpoint `l` is good if `s(l) > -∞` and
`(s - s(l)) b² / (ρ σ²)` is integrable on `(l, x)` for some `x ∈ J`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, condition (26) and the class L¹_loc(l+))][mijatovic2010martingale]. -/
def IsGoodLeft (l r : EReal) (μ σ b : ℝ → ℝ) (c : ℝ) : Prop :=
  ⊥ < scaleAtLeft l r μ σ c ∧ ∃ x ∈ stateSpace l r,
    IntegrableOn (fun y => (scale μ σ c y - (scaleAtLeft l r μ σ c).toReal) * b y ^ 2 /
      (scaleDensity μ σ c y * σ y ^ 2)) {y | l < y ∧ y < x}

/-- **Bad right endpoint.** The endpoint `r` is bad if it is not good.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, after condition (26))][mijatovic2010martingale]. -/
def IsBadRight (l r : EReal) (μ σ b : ℝ → ℝ) (c : ℝ) : Prop :=
  ¬ IsGoodRight l r μ σ b c

/-- **Bad left endpoint.** The endpoint `l` is bad if it is not good.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, after condition (26))][mijatovic2010martingale]. -/
def IsBadLeft (l r : EReal) (μ σ b : ℝ → ℝ) (c : ℝ) : Prop :=
  ¬ IsGoodLeft l r μ σ b c

/-! ### The stochastic part -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The integrand `H` stopped at the random time `τ`: equal to `H u` for `u ≤ τ` and to `0`
afterwards.

Source: derived here, for the localization in `IsItoIntegralBefore`. -/
noncomputable def stoppedIntegrand (H : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun u ω => if (u : WithTop ℝ≥0) ≤ τ ω then H u ω else 0

/-- **Itô integral before a random time.** `M` is the Itô integral `∫_0^t H dW` for `t < ζ` if
there are stopping times `τ_n`, almost surely nondecreasing, with `τ_n → ζ` and `τ_n < ζ` (unless
`ζ = 0`), such that for every `n` and `t` the stopped integrand `H 1_{u ≤ τ_n}` is Itô-approximable
on `[0, t]` and `M (t ∧ τ_n)` is almost surely its Itô integral `ProbabilityTheory.itoIntegral` at
time `t`. Nothing is required of `M` after `ζ`, nor at `ζ` when `ζ > 0`; when `ζ = 0` the condition
constrains `M_0`.

Mathlib's `ProbabilityTheory.Locally` localizes with stopping times that tend to `∞`, which is not
possible before a finite exit time, so the localization here stops strictly before `ζ`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, condition (9) and integration before exit)][mijatovic2010martingale]; the localization
is derived here. -/
def IsItoIntegralBefore (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W H : ℝ≥0 → Ω → ℝ)
    (ζ : Ω → WithTop ℝ≥0) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ ω ∂P, Monotone (fun n => τ n ω) ∧ Tendsto (fun n => τ n ω) atTop (𝓝 (ζ ω)) ∧
      ∀ n, τ n ω < ζ ω ∨ ζ ω = 0) ∧
    ∀ (n : ℕ) (t : ℝ≥0), IsItoApproximable P F (stoppedIntegrand H (τ n)) t ∧
      (fun ω => M (min t ((τ n ω).untopD t)) ω) =ᵐ[P]
        itoIntegral P F W (stoppedIntegrand H (τ n)) t

/-- **Exit time.** For a path `t ↦ Y t ω` in `EReal`, the exit time from `J = (l, r)` is the
infimum of times outside `J`, or `∞` if there are none: Mathlib's hitting time of the complement
of `J` after time `0`. For a continuous path this infimum is attained whenever finite.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, definition of the exit time from the state interval)][mijatovic2010martingale]. -/
noncomputable abbrev exitTime (l r : EReal) (Y : ℝ≥0 → Ω → EReal) : Ω → WithTop ℝ≥0 :=
  hittingAfter Y (Set.Ioo l r)ᶜ 0

/-- **Diffusion that possibly exits its state space.** On a filtered probability space with a
Brownian motion `W`, an `EReal`-valued process `Y` is a solution of
`dY_t = μ(Y_t) dt + σ(Y_t) dW_t`, `Y_0 = x₀`, on `J = (l, r)`, absorbed after its exit time `ζ`,
if: `W` is a real Brownian motion under `P`, adapted to `F`, whose increments `W t - W s`
(`s ≤ t`) are independent of `F s` (the hypotheses under which `ProbabilityTheory.itoIntegral` is
studied); `Y` is adapted and has continuous paths in `EReal`, `Y_0 = x₀`; after `ζ` the path stays
at `Y_ζ`, which for an interior start `x₀ ∈ J` and finite exit is an endpoint of `J`.
For `t < ζ`, almost surely, `μ(Y)` and `σ²(Y)` are integrable on `[0, t]` and
`Y_t = x₀ + ∫_0^t μ(Y_u) du + ∫_0^t σ(Y_u) dW_u`, with an Itô integral before `ζ`.

The values of `Y` are taken in `EReal` so that `Y` can be absorbed at an infinite endpoint; for
`t < ζ`, `Y_t ∈ J` is real. Uniqueness in law of the solution under the Engelbert–Schmidt
conditions is a theorem of the source's references, not part of the definition: any solution is
allowed.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, SDE (4), the exit time ζ and the absorption convention)][mijatovic2010martingale]. -/
structure IsDiffusionSolution (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (l r : EReal) (μ σ : ℝ → ℝ) (x₀ : ℝ) (Y : ℝ≥0 → Ω → EReal) : Prop where
  brownian : IsBrownianReal W P
  brownian_adapted : Adapted F W
  brownian_indep : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P
  adapted : ∀ t, Measurable[F t] (Y t)
  continuous : ∀ ω, Continuous fun t => Y t ω
  start : ∀ ω, Y 0 ω = x₀
  absorbed : ∀ ω (s : ℝ≥0), exitTime l r Y ω = s → ∀ t, s ≤ t → Y t ω = Y s ω
  drift_integrable : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < exitTime l r Y ω →
    IntervalIntegrable (fun u : ℝ => μ (Y u.toNNReal ω).toReal) volume 0 t
  diffusion_sq_integrable : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < exitTime l r Y ω →
    IntervalIntegrable (fun u : ℝ => σ (Y u.toNNReal ω).toReal ^ 2) volume 0 t
  equation : ∃ M : ℝ≥0 → Ω → ℝ,
    IsItoIntegralBefore P F W (fun u ω => σ (Y u ω).toReal) (exitTime l r Y) M ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < exitTime l r Y ω →
      Y t ω = ((x₀ + ∫ u in (0 : ℝ)..t, μ (Y u.toNNReal ω).toReal) + M t ω : ℝ)

/-- **Auxiliary diffusion.** `Ỹ` is a solution, on its own filtered probability space with
Brownian motion `W̃`, of `dỸ_t = (μ + bσ)(Ỹ_t) dt + σ(Ỹ_t) dW̃_t`, `Ỹ_0 = x₀`, with the same
exit and absorption conventions.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, SDE (15))][mijatovic2010martingale]. -/
def IsAuxiliaryDiffusion (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (l r : EReal) (μ σ b : ℝ → ℝ) (x₀ : ℝ) (Y : ℝ≥0 → Ω → EReal) : Prop :=
  IsDiffusionSolution P F W l r (fun x => μ x + b x * σ x) σ x₀ Y

/-- **Exit at the right endpoint.** `Y` exits `J` at `r` if, with positive probability, `ζ` is
finite and `Y_t → r` as `t ↑ ζ`. The exit time is required to be positive, since `t ↑ 0` is
impossible in `ℝ≥0`; for continuous paths this matters only for `x₀ ∉ J`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, exit through the right boundary)][mijatovic2010martingale]. -/
def ExitsAtRight (P : Measure Ω) (l r : EReal) (Y : ℝ≥0 → Ω → EReal) : Prop :=
  0 < P {ω | ∃ s : ℝ≥0, 0 < s ∧ exitTime l r Y ω = s ∧ Tendsto (fun t => Y t ω) (𝓝[<] s) (𝓝 r)}

/-- **Exit at the left endpoint.** `Y` exits `J` at `l` if, with positive probability, `ζ` is
finite and `Y_t → l` as `t ↑ ζ`. The exit time is required to be positive, as for
`ExitsAtRight`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, exit through the left boundary)][mijatovic2010martingale]. -/
def ExitsAtLeft (P : Measure Ω) (l r : EReal) (Y : ℝ≥0 → Ω → EReal) : Prop :=
  0 < P {ω | ∃ s : ℝ≥0, 0 < s ∧ exitTime l r Y ω = s ∧ Tendsto (fun t => Y t ω) (𝓝[<] s) (𝓝 l)}

/-- The integral `∫_0^t b²(Y_u) du ∈ [0, ∞]` along the path of `ω`.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, the integrals of b²(Y) in (7) and (9))][mijatovic2010martingale]; taking it in [0, ∞] is the
reading here. -/
noncomputable def sqIntegral (b : ℝ → ℝ) (Y : ℝ≥0 → Ω → EReal) (ω : Ω) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (b (Y u.toNNReal ω).toReal ^ 2)

/-- **Stochastic exponential of `∫ b(Y) dW`.** `Z` is the stochastic exponential
`Z_t = exp (∫_0^{t∧ζ} b(Y_u) dW_u - ½ ∫_0^{t∧ζ} b²(Y_u) du)` if `Z` is progressively measurable
(the source's `Z` is continuous and adapted) and there is an Itô
integral `L` of `b(Y)` before the exit time `ζ` of `Y`, with continuous paths on `[0, ζ)`, such
that almost surely:

* for `t < ζ`, `∫_0^t b²(Y) du < ∞` and `Z_t = exp (L_t - ½ ∫_0^t b²(Y) du)`;
* for `t ≥ ζ` with `ζ` finite: if `∫_0^ζ b²(Y) du = ∞` then `Z_t = 0`, and otherwise `L_u` has a
  limit `L_ζ` as `u ↑ ζ` and `Z_t = exp (L_ζ - ½ ∫_0^ζ b²(Y) du)`.

For a continuous path starting inside `J`, the exit time is positive, so this left limit,
when it exists at a finite exit, is unique. At `ζ = 0` the left filter is empty.

The integrals of `b²(Y)` are taken in `[0, ∞]`. That the integral before `ζ` is finite and that
the limit `L_ζ` exists when `∫_0^ζ b²(Y) du < ∞` are almost sure facts of the source; they are
part of this definition.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, (7), the convention after it, and (9))][mijatovic2010martingale]. -/
def IsStochasticExponential (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (l r : EReal) (b : ℝ → ℝ) (Y : ℝ≥0 → Ω → EReal) (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive F Z ∧ ∃ L : ℝ≥0 → Ω → ℝ,
    IsItoIntegralBefore P F W (fun u ω => b (Y u ω).toReal) (exitTime l r Y) L ∧
    (∀ ω, ContinuousOn (fun u => L u ω) {u | (u : WithTop ℝ≥0) < exitTime l r Y ω}) ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ((t : WithTop ℝ≥0) < exitTime l r Y ω →
        sqIntegral b Y ω t < ⊤ ∧ Z t ω = Real.exp (L t ω - (sqIntegral b Y ω t).toReal / 2)) ∧
      ∀ s : ℝ≥0, exitTime l r Y ω = s → s ≤ t →
        (sqIntegral b Y ω s = ⊤ → Z t ω = 0) ∧
        (sqIntegral b Y ω s < ⊤ → ∃ Lζ : ℝ, Tendsto (fun u => L u ω) (𝓝[<] s) (𝓝 Lζ) ∧
          Z t ω = Real.exp (Lζ - (sqIntegral b Y ω s).toReal / 2))

end Domains.Economics.Finance.DiffusionStochasticExponential
