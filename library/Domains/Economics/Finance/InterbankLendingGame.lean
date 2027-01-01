/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.FiniteProbability

/-!
# The interbank lending game and the systemic event

Index the `N` banks by `i` and model the logarithm `Xⁱ` of each reserve by the dynamics
`dXⁱ_t = [a (X̄_t - Xⁱ_t) + αⁱ_t] dt + σ (ρ dW⁰_t + √(1 - ρ²) dWⁱ_t)`, where `X̄` is the
empirical mean, `W⁰` is a common noise, `W¹, …, Wᴺ` are independent of it and of each other, the
initial values are i.i.d. with mean zero, and `αⁱ` is bank `i`'s rate of borrowing from a central
bank. Bank `i` minimizes `E[∫_0^T fᵢ(X_t, αⁱ_t) dt + gᵢ(X_T)]` with
`fᵢ(x, α) = α²/2 - q α (x̄ - xⁱ) + (ε/2) (x̄ - xⁱ)²` and `gᵢ(x) = (c/2) (x̄ - xⁱ)²`. Nash equilibria
are taken among open-loop controls or among closed-loop controls in Markovian feedback form. For a
default level `D < 0`, bank `i` defaults by time `T` if `Xⁱ` reaches `D` on `[0, T]`, and the
systemic event is that the empirical mean `X̄` reaches `D` on `[0, T]`.

## Conventions

* Banks are indexed by `Fin N`, from `0`. States and controls live on the horizon `[0, T]`: the
  state equation is required at times `t ≤ T` only.
* The diffusion coefficient is constant, so the noise term of the state equation is the
  increment `σ (ρ (W⁰_t - W⁰_0) + √(1 - ρ²) (Wⁱ_t - Wⁱ_0))`; no stochastic integral is needed.
* The Brownian motions are spelled out for the filtration `F`, in the form the repository's Itô
  integral uses: each is a Brownian motion under `P`, adapted, jointly measurable, with increments
  independent of the past. Their mutual independence is stated as the martingale property of the
  product of any two of them, which by Lévy's characterization makes `(W⁰, W¹, …, Wᴺ)` a standard
  Brownian motion in `ℝ^{N+1}`.
* Under `q² ≤ ε` the running cost is nonnegative, as
  `fᵢ(x, α) = (α - q (x̄ - xⁱ))²/2 + ((ε - q²)/2) (x̄ - xⁱ)²`, and so is the terminal cost. The
  expected cost is therefore taken as a lower Lebesgue integral in `[0, ∞]`, so that an infinite
  cost is `∞` and never read as `0`.
* A Nash equilibrium requires that the state equation has a solution for the equilibrium profile,
  and compares costs on every solution of the state equation meeting the stated integrability
  requirements, both for the equilibrium profile and for each unilateral deviation.

## Main definitions

* `LendingGameParameters`, `bankRunningCost`, `bankTerminalCost`: the model's data and costs; the
  empirical mean is `MathlibExt.Probability.FiniteProbability.sampleMean`.
* `IsNoise`, `IsStateProcess`, `bankExpectedCost`: the noise, the state equation and the expected
  cost.
* `openLoopInformation`, `IsOpenLoopAdmissible`, `IsOpenLoopNashEquilibrium`: open-loop
  equilibria.
* `markovFeedbackControl`, `IsClosedLoopNashEquilibrium`: closed-loop equilibria in Markovian
  feedback form.
* `defaultEvent`, `systemicEvent`: defaults and the systemic event.

## References

* [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§1, (1.1)–(1.6),
  §2.3, (2.5), §3, (3.1)–(3.4), §3.1 and §3.2, pp. 912–920)][carmona2015mean]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteProbability
open scoped NNReal ENNReal

namespace Domains.Economics.Finance.InterbankLendingGame

/-- **Parameters of the interbank lending game.** The rate of interbank lending and borrowing
`a ≥ 0`, the volatility `σ > 0`, the correlation `ρ ∈ [-1, 1]` with the common noise, the cost
parameters `q > 0`, `ε > 0` and `c > 0` with `q² ≤ ε`, the horizon `T` and the default level
`D < 0`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§1,
(1.1)–(1.6), pp. 912–913, and §3, (3.1)–(3.4), pp. 917–918)][carmona2015mean]. -/
structure LendingGameParameters where
  /-- The rate `a` of interbank lending and borrowing. -/
  a : ℝ
  /-- The volatility `σ`. -/
  σ : ℝ
  /-- The correlation `ρ` with the common noise. -/
  ρ : ℝ
  /-- The incentive `q` to borrow below the average and lend above it. -/
  q : ℝ
  /-- The running penalty `ε` on departures from the average. -/
  ε : ℝ
  /-- The terminal penalty `c` on departures from the average. -/
  c : ℝ
  /-- The horizon `T`. -/
  T : ℝ≥0
  /-- The default level `D`. -/
  D : ℝ
  a_nonneg : 0 ≤ a
  σ_pos : 0 < σ
  neg_one_le_ρ : -1 ≤ ρ
  ρ_le_one : ρ ≤ 1
  q_pos : 0 < q
  ε_pos : 0 < ε
  c_pos : 0 < c
  q_sq_le : q ^ 2 ≤ ε
  D_neg : D < 0

variable {N : ℕ}

/-- **Running cost.** For bank `i`, `fᵢ(x, α) = α²/2 - q α (x̄ - xⁱ) + (ε/2) (x̄ - xⁱ)²`, where
`x̄ = (1/N) ∑_j xʲ` is the empirical mean, the sample mean `sampleMean x`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§1, (1.2) and
(1.4), p. 912)][carmona2015mean]. -/
noncomputable def bankRunningCost (p : LendingGameParameters) (i : Fin N) (x : Fin N → ℝ) (α : ℝ) :
    ℝ :=
  α ^ 2 / 2 - p.q * α * (sampleMean x - x i) + p.ε / 2 * (sampleMean x - x i) ^ 2

/-- **Terminal cost.** For bank `i`, `gᵢ(x) = (c/2) (x̄ - xⁱ)²`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§1, (1.5),
p. 912)][carmona2015mean]. -/
noncomputable def bankTerminalCost (p : LendingGameParameters) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  p.c / 2 * (sampleMean x - x i) ^ 2

/-- **Noise and initial values.** On a probability space `(Ω, P)` with filtration `F`: the common
noise `W⁰` and the idiosyncratic noises `W¹, …, Wᴺ` are Brownian motions under `P`, adapted to `F`,
jointly measurable, with increments `B_t - B_s` independent of `F_s`; the product of any two
distinct ones is an `F`-martingale, so that together they are independent standard Brownian
motions; and the initial values `ξ¹, …, ξᴺ` are `F_0`-measurable, independent, identically
distributed and integrable with mean zero. Being `F_0`-measurable, they are independent of the
Brownian motions.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§1, p. 912,
and §3, p. 918)][carmona2015mean]. Independence of the Brownian motions follows by Lévy’s
characterization from the stated covariations. Independence of the initial values from the
Brownian motions follows from `F_0`-measurability and Lévy’s characterization. -/
def IsNoise {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (W₀ : ℝ≥0 → Ω → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ) (ξ : Fin N → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ B ∈ Set.range (Option.elim · W₀ W), IsBrownianReal B P ∧ Adapted F B ∧
      (Measurable fun p : ℝ≥0 × Ω ↦ B p.1 p.2) ∧
      ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P) ∧
    (∀ i : Fin N, Martingale (fun t ω ↦ W₀ t ω * W i t ω) F P) ∧
    (∀ i j : Fin N, i ≠ j → Martingale (fun t ω ↦ W i t ω * W j t ω) F P) ∧
    (∀ i, Measurable[F 0] (ξ i)) ∧ iIndepFun ξ P ∧ (∀ i j, IdentDistrib (ξ i) (ξ j) P P) ∧
    ∀ i, Integrable (ξ i) P ∧ ∫ ω, ξ i ω ∂P = 0

/-- **State equation.** For a profile `α` of control processes, a process `X` of log-monetary
reserves solves the state equation if it is `F`-adapted with continuous paths, almost surely each
`αⁱ` is integrable on `[0, T]`, and for every `t ≤ T`, almost surely, for every bank `i`,
`Xⁱ_t = ξⁱ + ∫_0^t (a (X̄_u - Xⁱ_u) + αⁱ_u) du + σ (ρ (W⁰_t - W⁰_0) + √(1 - ρ²) (Wⁱ_t - Wⁱ_0))`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§1,
(1.1)–(1.2), p. 912, and §3, (3.1), p. 917)][carmona2015mean], in integral form. The
integrability of the controls makes the drift integral a genuine Lebesgue integral. -/
def IsStateProcess (p : LendingGameParameters) {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (W₀ : ℝ≥0 → Ω → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ) (ξ : Fin N → Ω → ℝ)
    (α : Fin N → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → Fin N → ℝ) : Prop :=
  Adapted F X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
    (∀ᵐ ω ∂P, ∀ i, IntervalIntegrable (fun u : ℝ ↦ α i u.toNNReal ω) volume 0 p.T) ∧
    ∀ t ≤ p.T, ∀ᵐ ω ∂P, ∀ i, X t ω i = ξ i ω +
      (∫ u in (0 : ℝ)..t, (p.a * (sampleMean (X u.toNNReal ω) - X u.toNNReal ω i) +
        α i u.toNNReal ω)) +
      p.σ * (p.ρ * (W₀ t ω - W₀ 0 ω) + Real.sqrt (1 - p.ρ ^ 2) * (W i t ω - W i 0 ω))

/-- **Expected cost.** For bank `i`, a state process `X` and its control process `αⁱ`,
`Jⁱ = E[∫_0^T fᵢ(X_t, αⁱ_t) dt + gᵢ(X_T)]`, as a lower Lebesgue integral in `[0, ∞]`. Both costs
are nonnegative under `q² ≤ ε`, so nothing is lost.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§1, (1.3),
p. 912, and §3, (3.2), p. 918)][carmona2015mean]. Here the terminal loss `gᵢ(X_T)` is
evaluated on the entire state, as in its definition. -/
noncomputable def bankExpectedCost (p : LendingGameParameters) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (i : Fin N) (X : ℝ≥0 → Ω → Fin N → ℝ) (αᵢ : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ((∫⁻ u in Set.Ioc (0 : ℝ) p.T,
      ENNReal.ofReal (bankRunningCost p i (X u.toNNReal ω) (αᵢ u.toNNReal ω))) +
    ENNReal.ofReal (bankTerminalCost p i (X p.T ω))) ∂P

/-- **Information of open-loop controls.** At time `t`, the σ-algebra generated by the initial
values and by the Brownian motions up to time `t`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§3.1,
p. 918)][carmona2015mean], the processes to which open-loop strategies are adapted. -/
@[instance_reducible]
def openLoopInformation {Ω : Type*} (W₀ : ℝ≥0 → Ω → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ)
    (ξ : Fin N → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω i ↦ ξ i ω) inferInstance ⊔
    ⨆ s ≤ t, (MeasurableSpace.comap (W₀ s) inferInstance ⊔
      ⨆ j, MeasurableSpace.comap (W j s) inferInstance)

/-- **Admissible open-loop control.** A control process `α` of one bank is admissible in open loop
if it is jointly measurable, `α_t` is measurable for the information of the initial values and the
Brownian motions up to time `t`, and `E[∫_0^T |α_t| dt] < ∞`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§3.1,
p. 918)][carmona2015mean], which asks for adapted processes with an integrability property
for example `E[∫_0^T |αⁱ_t| dt] < ∞`; that property is the one taken here. -/
def IsOpenLoopAdmissible (p : LendingGameParameters) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W₀ : ℝ≥0 → Ω → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ) (ξ : Fin N → Ω → ℝ) (α : ℝ≥0 → Ω → ℝ) :
    Prop :=
  (Measurable fun q : ℝ≥0 × Ω ↦ α q.1 q.2) ∧
    (∀ t, Measurable[openLoopInformation W₀ W ξ t] (α t)) ∧
    ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) p.T, ‖α u.toNNReal ω‖ₑ) ∂P < ∞

/-- **Open-loop Nash equilibrium.** Assume `IsNoise P F W₀ W ξ`.
A profile `α̂` of admissible open-loop controls is a Nash
equilibrium if the state equation has a solution for `α̂`, and on every solution `X̂` for `α̂`, for
every bank `i` and every admissible open-loop control `β` of bank `i`, the state equation for the
profile with `α̂ⁱ` replaced by `β` has a solution, and every such solution `X'` gives
`Jⁱ(X̂, α̂ⁱ) ≤ Jⁱ(X', β)`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§3 and §3.1,
pp. 917–918)][carmona2015mean]. Under the usual conditions every admissible deviation has a
solution; the existence requirement makes this explicit, so that no admissible deviation escapes
the comparison. -/
def IsOpenLoopNashEquilibrium (p : LendingGameParameters) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W₀ : ℝ≥0 → Ω → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ)
    (ξ : Fin N → Ω → ℝ) (α : Fin N → ℝ≥0 → Ω → ℝ) : Prop :=
  IsNoise P F W₀ W ξ ∧ (∀ i, IsOpenLoopAdmissible p P W₀ W ξ (α i)) ∧
    (∃ X, IsStateProcess p P F W₀ W ξ α X) ∧
    ∀ X, IsStateProcess p P F W₀ W ξ α X → ∀ i β, IsOpenLoopAdmissible p P W₀ W ξ β →
      (∃ X', IsStateProcess p P F W₀ W ξ (Function.update α i β) X') ∧
      ∀ X', IsStateProcess p P F W₀ W ξ (Function.update α i β) X' →
        bankExpectedCost p P i X (α i) ≤ bankExpectedCost p P i X' β

/-- **Control process of feedback functions.** For deterministic functions `φⁱ(t, x)` of time and
state and a state process `X`, the controls `αⁱ_t = φⁱ(t, X_t)`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§3.2,
p. 920)][carmona2015mean], strategies in feedback form. -/
def markovFeedbackControl {Ω : Type*} (φ : Fin N → ℝ≥0 → (Fin N → ℝ) → ℝ)
    (X : ℝ≥0 → Ω → Fin N → ℝ) : Fin N → ℝ≥0 → Ω → ℝ :=
  fun i t ω ↦ φ i t (X t ω)

/-- **Closed-loop Nash equilibrium in Markovian feedback form.** Assume `IsNoise P F W₀ W ξ`.
A profile `φ̂` of Borel functions
`φ̂ⁱ(t, x)` is a Nash equilibrium in closed loop if the state equation `X = ξ + ∫ (a (X̄ - X) +
φ̂(u, X_u)) du + noise` has a solution whose controls satisfy `E[∫_0^T |αⁱ_t| dt] < ∞`, and on
every such solution `X̂`, for every bank `i` and every Borel function `ψ(t, x)`, every solution `X'`
of the state equation with `φ̂ⁱ` replaced by `ψ` whose control for bank `i` satisfies the same
integrability gives `Jⁱ(X̂, φ̂ⁱ(·, X̂)) ≤ Jⁱ(X', ψ(·, X'))`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§3.2,
p. 920)][carmona2015mean]. The source leaves the admissible feedback functions unspecified; here a
deviation counts when its state equation has a solution whose control for bank `i` is
integrable. -/
def IsClosedLoopNashEquilibrium (p : LendingGameParameters) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W₀ : ℝ≥0 → Ω → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ)
    (ξ : Fin N → Ω → ℝ) (φ : Fin N → ℝ≥0 → (Fin N → ℝ) → ℝ) : Prop :=
  let integrable : (ℝ≥0 → Ω → ℝ) → Prop := fun β ↦
    ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) p.T, ‖β u.toNNReal ω‖ₑ) ∂P < ∞
  IsNoise P F W₀ W ξ ∧ (∀ i, Measurable (Function.uncurry (φ i))) ∧
    (∃ X, IsStateProcess p P F W₀ W ξ (markovFeedbackControl φ X) X ∧
      ∀ i, integrable (markovFeedbackControl φ X i)) ∧
    ∀ X, IsStateProcess p P F W₀ W ξ (markovFeedbackControl φ X) X →
      (∀ i, integrable (markovFeedbackControl φ X i)) →
      ∀ i (ψ : ℝ≥0 → (Fin N → ℝ) → ℝ), Measurable (Function.uncurry ψ) →
        ∀ X', IsStateProcess p P F W₀ W ξ (markovFeedbackControl (Function.update φ i ψ) X') X' →
          integrable (markovFeedbackControl (Function.update φ i ψ) X' i) →
          bankExpectedCost p P i X (markovFeedbackControl φ X i) ≤
            bankExpectedCost p P i X' (markovFeedbackControl (Function.update φ i ψ) X' i)

/-- **Default by time `T`.** Bank `i` defaults by time `T` on the paths where its log-monetary
reserve reaches the default level `D` at some time in `[0, T]`, that is `min_{0≤t≤T} Xⁱ_t ≤ D` for
continuous paths. A defaulted bank stays in the system until `T`.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§1,
p. 913)][carmona2015mean]. The minimum is written as reaching `D` at some time in `[0, T]`; the
two agree for continuous paths. -/
def defaultEvent (p : LendingGameParameters) {Ω : Type*} (X : ℝ≥0 → Ω → Fin N → ℝ) (i : Fin N) :
    Set Ω :=
  {ω | ∃ t ≤ p.T, X t ω i ≤ p.D}

/-- **Systemic event.** The paths where the empirical mean `X̄` of the log-monetary reserves reaches
the default level `D` at some time in `[0, T]`, that is `min_{0≤t≤T} X̄_t ≤ D` for continuous
paths.

Source: [R. Carmona, J.-P. Fouque and L.-H. Sun, *Mean field games and systemic risk* (§2.3, (2.5),
p. 916)][carmona2015mean]. The minimum is written as reaching `D` at some time in `[0, T]`; the
two agree for continuous paths. -/
def systemicEvent (p : LendingGameParameters) {Ω : Type*} (X : ℝ≥0 → Ω → Fin N → ℝ) : Set Ω :=
  {ω | ∃ t ≤ p.T, sampleMean (X t ω) ≤ p.D}

end Domains.Economics.Finance.InterbankLendingGame
