/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Nonadherent bolus dosing

A one-compartment model with periodic bolus doses, independent Bernoulli adherence on the integer
times, finite-memory and consecutive-miss dosing protocols, and the large-time pullback amplitude
and relative exposure (`nonadherent_bolus_dosing`).
-/

@[expose] public section

namespace WantedExt.Biology.NonadherentBolusDosingWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- An adherence record: `ξ n = true` when the dose scheduled at integer time `n` is taken and
`false` when it is missed. -/
abbrev Adherence := ℤ → Bool

/-- A state of the finite-memory history chain with memory `m`: the outcomes at `m + 1`
consecutive dosing times, oldest first. -/
abbrev MemoryState (m : ℕ) := Fin (m + 1) → Bool

/-- Independent Bernoulli adherence: the product over all integer times of the Bernoulli measure
giving mass `p` to `true` (dose taken) and `1 - p` to `false` (dose missed). -/
noncomputable def adherenceLaw (p : unitInterval) : Measure Adherence :=
  Measure.infinitePi (fun _ : ℤ => bernoulliMeasure true false p)

instance (p : unitInterval) : IsProbabilityMeasure (adherenceLaw p) := by
  unfold adherenceLaw
  infer_instance

/-- The finite-memory history at time `n`: index `j` holds the outcome at time `n - m + j`. -/
def memoryHistory (m : ℕ) (ξ : Adherence) (n : ℤ) : MemoryState m :=
  fun j => ξ (n - (m : ℤ) + (j.val : ℤ))

/-- The number of taken doses recorded in the memory state `x`. -/
def successes (m : ℕ) (x : MemoryState m) : ℕ :=
  ∑ j : Fin (m + 1), if x j then 1 else 0

/-- The mass $p^{s}(1-p)^{m+1-s}$ of the memory state `x`, where $s$ is the number of taken doses
in `x`, defined for every real `p`. In the model range $0 < p < 1$ it is the stationary mass of `x`
for the finite-memory history chain. -/
noncomputable def memoryMass (p : ℝ) (m : ℕ) (x : MemoryState m) : ℝ :=
  p ^ successes m x * (1 - p) ^ (m + 1 - successes m x)

/-- The transition weight of the finite-memory history chain from `x` to `y`, defined for every
real `p`: when the last `m` entries of `x` are the first `m` entries of `y`, it is `p` if the newest
entry of `y` is `true` and `1 - p` if it is `false`; otherwise it is `0`. In the model range
$0 < p < 1$ it is the chain's transition probability from `x` to `y`. -/
noncomputable def memoryTransition (p : ℝ) (m : ℕ)
    (x y : MemoryState m) : ℝ := by
  classical
  exact if ∀ j : Fin m, x j.succ = y j.castSucc then
    if y (Fin.last m) then p else 1 - p
  else 0

/-- Distance to the most recent success at or before `n`; `none` means there is none. -/
noncomputable def lastSuccess (ξ : Adherence) (n : ℤ) : Option ℕ := by
  classical
  exact if h : ∃ k : ℕ, ξ (n - (k : ℤ)) = true then some (Nat.find h) else none

/-- A successful dose records preceding misses; a missed dose records the negative
current run length. Without an earlier success use `0` at a success and `-1` at a miss.
This convention applies also in the deterministic worst-case supremum. -/
noncomputable def missHistory (ξ : Adherence) (n : ℤ) : ℤ :=
  if ξ n then ((lastSuccess ξ (n - 1)).getD 0 : ℤ)
  else -((lastSuccess ξ n).getD 1 : ℤ)

/-- The mass $p^2(1-p)^k$ for $k \ge 0$ and $p(1-p)^{|k|}$ for $k < 0$, defined for every real `p`.
In the model range $0 < p < 1$ it is the stationary mass of the consecutive-miss history chain at
`k`. -/
noncomputable def missMass (p : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then p ^ 2 * (1 - p) ^ k.toNat
  else p * (1 - p) ^ k.natAbs

/-- The update of the consecutive-miss history from state `k`: a taken dose leads to `-k` when
`k < 0` and to `0` otherwise; a missed dose leads to `k - 1` when `k < 0` and to `-1` otherwise.
On every record with a success at or before every time,
`missHistory ξ (n + 1) = missStep (missHistory ξ n) (ξ (n + 1))`. -/
def missStep (k : ℤ) (taken : Bool) : ℤ :=
  if taken then if k < 0 then -k else 0
  else if k < 0 then k - 1 else -1

/-- The transition weight of the consecutive-miss history chain from `x` to `y`, defined for every
real `p`: weight `p` at `missStep x true` (dose taken) plus weight `1 - p` at `missStep x false`
(dose missed). In the model range $0 < p < 1$ it is the chain's transition probability from `x` to
`y`. -/
noncomputable def missTransition (p : ℝ) (x y : ℤ) : ℝ :=
  (if y = missStep x true then p else 0) +
    (if y = missStep x false then 1 - p else 0)

/-- Stationary masses, stochastic rows, stationarity, and the Markov factorization
of every consecutive finite cylinder, starting at any integer time. -/
def historyChain (S : Type*) [MeasurableSpace S] (μ : Measure Adherence)
    (X : Adherence → ℤ → S) (π : S → ℝ) (P : S → S → ℝ) : Prop :=
  (∀ n : ℤ, Measurable (fun ξ => X ξ n)) ∧
  (∀ x, 0 ≤ π x) ∧ Summable π ∧ (∑' x, π x) = 1 ∧
  (∀ x y, 0 ≤ P x y) ∧
  (∀ x, Summable (P x) ∧ (∑' y, P x y) = 1) ∧
  (∀ y, Summable (fun x => π x * P x y) ∧ (∑' x, π x * P x y) = π y) ∧
  (∀ n x, μ {ξ | X ξ n = x} = ENNReal.ofReal (π x)) ∧
  (∀ (n : ℤ) (r : ℕ) (h : ℕ → S),
    μ {ξ | ∀ j ≤ r + 1, X ξ (n + (j : ℤ)) = h j} =
      μ {ξ | ∀ j ≤ r, X ξ (n + (j : ℤ)) = h j} *
        ENNReal.ofReal (P (h r) (h (r + 1))))

/-- A dosing protocol: a finite-memory protocol `memory m f` applies `f` to the memory state with
memory `m`, and a consecutive-miss protocol `misses f` applies `f` to the consecutive-miss
history. -/
inductive Protocol where
  /-- The finite-memory protocol with memory `m` and dose multipliers `f`. -/
  | memory (m : ℕ) (f : MemoryState m → ℝ)
  /-- The consecutive-miss protocol with dose multipliers `f`. -/
  | misses (f : ℤ → ℝ)

/-- Admissibility: a finite-memory protocol has nonnegative multipliers, and a consecutive-miss
protocol satisfies `0 ≤ f k ≤ B₀ * |k| + B₁` for some constants `B₀, B₁ > 0`. -/
def admissible : Protocol → Prop
  | .memory _ f => ∀ x, 0 ≤ f x
  | .misses f => ∃ B₀ B₁ : ℝ, 0 < B₀ ∧ 0 < B₁ ∧
      ∀ k : ℤ, 0 ≤ f k ∧ f k ≤ B₀ * |(k : ℝ)| + B₁

/-- The dose multiplier of protocol `q` at time `n` under the adherence record `ξ`: its function
applied to the memory history or to the consecutive-miss history at time `n`. -/
noncomputable def dose : Protocol → Adherence → ℤ → ℝ
  | .memory m f, ξ, n => f (memoryHistory m ξ n)
  | .misses f, ξ, n => f (missHistory ξ n)

/-- The single-dose protocol: multiplier `1` at a taken dose and `0` at a missed one. -/
def single : Protocol := .memory 0 (fun x => if x 0 then 1 else 0)

/-- The boost protocol with parameter `b`: at a taken dose, multiplier `1` if the previous dose
was taken and `1 + b` if it was missed; `0` at a missed dose. -/
noncomputable def boost (b : ℝ) : Protocol :=
  .memory 1 (fun x => if x 1 then if x 0 then 1 else 1 + b else 0)

/-- The triple-dose protocol: at a taken dose, multiplier `1` if the previous dose was taken, `2`
if it was missed and the one before was taken, and `3` if both were missed; `0` at a missed
dose. -/
def triple : Protocol :=
  .memory 2 (fun x => if x 2 then if x 1 then 1 else if x 0 then 2 else 3 else 0)

/-- The all-dose protocol: multiplier `k + 1` at consecutive-miss state `k ≥ 0` and `0` at states
`k < 0`. -/
def allDose : Protocol := .misses (fun k => if 0 ≤ k then (k : ℝ) + 1 else 0)

/-- The pullback amplitude of protocol `q` under the adherence record `ξ`, with per-interval
survival fraction $\alpha$: the real series
$\sum_{n \in \mathbb N} \alpha^n \operatorname{dose}(q, \xi, -n)$, the doses at times
$0, -1, -2, \dots$ weighted by $\alpha^n$. As a `tsum` it is $0$ when the series is not summable;
`nonadherent_bolus_dosing` states almost-sure summability for admissible protocols, and
`extendedExposure` keeps divergent sums. -/
noncomputable def amplitude (α : ℝ) (q : Protocol) (ξ : Adherence) : ℝ :=
  ∑' n : ℕ, α ^ n * dose q ξ (-(n : ℤ))

/-- The perfect-adherence amplitude $\sum_{n \in \mathbb N} \alpha^n$, with value `0` when the
series is not summable. -/
noncomputable def perfectAmplitude (α : ℝ) : ℝ := ∑' n : ℕ, α ^ n

/-- The concentration $\alpha^{t/\tau} \frac{DF}{V} a$ at time `t` after a dose, for amplitude
`a`. -/
noncomputable def concentration (α D F V τ a t : ℝ) : ℝ :=
  α ^ (t / τ) * (D * F / V) * a

/-- For per-interval survival fraction $\alpha$, dose size $D$, bioavailability $F$ and distribution
volume $V$, the concentration just after dose `N`:
$c_0 \alpha^N + \frac{DF}{V} \sum_{j=0}^{N} \alpha^{N-j} \operatorname{dose}(q, \xi, j)$, where the
deterministic `c₀` is the concentration immediately before the dose at time zero and
$\operatorname{dose}(q, \xi, j)$ is the amount protocol `q` gives at time `j` under the adherence
record `ξ`; the sum includes both doses zero and `N`. -/
noncomputable def postBolus (α D F V c₀ : ℝ) (q : Protocol)
    (N : ℕ) (ξ : Adherence) : ℝ :=
  c₀ * α ^ N + D * F / V *
    ∑ j ∈ Finset.range (N + 1), α ^ (N - j) * dose q ξ (j : ℤ)

/-- The concentration at time `t` after dose `N`: $\alpha^{t/\tau}$ times
`postBolus α D F V c₀ q N ξ`. -/
noncomputable def forwardConcentration (α D F V τ c₀ : ℝ) (q : Protocol)
    (N : ℕ) (t : ℝ) (ξ : Adherence) : ℝ :=
  α ^ (t / τ) * postBolus α D F V c₀ q N ξ

/-- The exposure over one dosing interval: the integral of `concentration α D F V τ a` over
$[0, \tau]$. -/
noncomputable def intervalExposure (α D F V τ a : ℝ) : ℝ :=
  ∫ t in (0)..τ, concentration α D F V τ a t

/-- The relative exposure $(1 - \alpha) \operatorname{amplitude}(\alpha, q, \xi)$. -/
noncomputable def relativeExposure (α : ℝ) (q : Protocol) (ξ : Adherence) : ℝ :=
  (1 - α) * amplitude α q ξ

/-- The mean relative exposure: the integral of `relativeExposure α q` against `μ`. -/
noncomputable def meanExposure (μ : Measure Adherence) (α : ℝ) (q : Protocol) : ℝ :=
  ∫ ξ, relativeExposure α q ξ ∂μ

/-- The relative root-mean-square deviation: the square root of the integral of
$(\operatorname{relativeExposure}(\alpha, q, \xi) - 1)^2$ against `μ`. -/
noncomputable def rmsDeviation (μ : Measure Adherence) (α : ℝ) (q : Protocol) : ℝ :=
  Real.sqrt (∫ ξ, (relativeExposure α q ξ - 1) ^ 2 ∂μ)

/-- For protocol `q` and per-interval survival fraction $\alpha$, the coefficient of variation of
the relative exposure $\operatorname{relativeExposure}(\alpha, q)$ under the adherence law `μ`:
$\sqrt{\operatorname{variance}(\operatorname{relativeExposure}(\alpha, q), \mu)}$ divided by
$\operatorname{meanExposure}(\mu, \alpha, q)$, with Mathlib's `variance` and
$\operatorname{meanExposure}(\mu, \alpha, q)$ equal to
$\int \operatorname{relativeExposure}(\alpha, q, \xi)\, d\mu(\xi)$. It is read as a coefficient of
variation only when that mean is positive. -/
noncomputable def coefficientVariation (μ : Measure Adherence) (α : ℝ)
    (q : Protocol) : ℝ :=
  Real.sqrt (variance (relativeExposure α q) μ) / meanExposure μ α q

/-- For protocol `q`, adherence record `ξ` and per-interval survival fraction $\alpha$, the relative
exposure as a series in $[0, \infty]$: the sum over $n \in \mathbb N$ of
$\operatorname{ENNReal.ofReal}((1 - \alpha) \alpha^n \operatorname{dose}(q, \xi, -n))$, each term
taken through `ENNReal.ofReal` (negative terms count as $0$); a divergent series has value $\infty$,
so divergent exposures are retained. -/
noncomputable def extendedExposure (α : ℝ) (q : Protocol) (ξ : Adherence) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((1 - α) * α ^ n * dose q ξ (-(n : ℤ)))

/-- The worst-case relative exposure: the supremum of `extendedExposure α q ξ` over all adherence
records `ξ`. -/
noncomputable def worstExposure (α : ℝ) (q : Protocol) : ℝ≥0∞ :=
  ⨆ ξ : Adherence, extendedExposure α q ξ

/-- The large-time properties of protocol `q` under the adherence law `μ`, with parameters `α`, `D`,
`F`, `V`, `kₑ`, `τ` and `c₀`: every dose $\operatorname{dose}(q, \cdot, n)$ is measurable; for
`μ`-almost every adherence record $\xi$, $\sum_n \alpha^n \operatorname{dose}(q, \xi, -n)$ is
summable; $\operatorname{amplitude}(\alpha, q)$ is almost everywhere measurable and almost surely
nonnegative, and $|\operatorname{amplitude}(\alpha, q)|^r$ is integrable for every real $r > 0$; for
every `t` with $0 \le t < \tau$,
$\operatorname{forwardConcentration}(\alpha, D, F, V, \tau, c_0, q, N, t)$ converges in distribution
as $N \to \infty$ to
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi), t)$,
and for every real $r > 0$ the `r`-th powers of the absolute values of all of them are integrable
and the integrals for the forward concentrations converge to that of the limit (convergence of
moments of laws, not $L^r$ convergence of the forward process); for every `ξ`,
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi))$ is
interval integrable on $[0, \tau]$,
$\operatorname{intervalExposure}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi))$
equals $\frac{DF}{V k_e} \operatorname{relativeExposure}(\alpha, q, \xi)$, and
$\operatorname{relativeExposure}(\alpha, q, \xi)$ equals $\operatorname{amplitude}(\alpha, q, \xi)$
divided by $\operatorname{perfectAmplitude}(\alpha)$,
$\operatorname{intervalExposure}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi))$
divided by
$\operatorname{intervalExposure}(\alpha, D, F, V, \tau, \operatorname{perfectAmplitude}(\alpha))$
and, for $0 \le t < \tau$,
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi), t)$
divided by
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{perfectAmplitude}(\alpha), t)$;
almost surely $\operatorname{extendedExposure}(\alpha, q, \xi)$ equals
$\operatorname{ENNReal.ofReal}(\operatorname{relativeExposure}(\alpha, q, \xi))$; and
$\operatorname{relativeExposure}(\alpha, q)$, $(\operatorname{relativeExposure}(\alpha, q) - 1)^2$
and $\operatorname{relativeExposure}(\alpha, q)^2$ are integrable. -/
def protocolLimit (μ : Measure Adherence) [IsProbabilityMeasure μ]
    (α D F V kₑ τ c₀ : ℝ) (q : Protocol) : Prop :=
  (∀ n : ℤ, Measurable (fun ξ => dose q ξ n)) ∧
  (∀ᵐ ξ ∂μ, Summable (fun n : ℕ => α ^ n * dose q ξ (-(n : ℤ)))) ∧
  AEMeasurable (amplitude α q) μ ∧
  (∀ᵐ ξ ∂μ, 0 ≤ amplitude α q ξ) ∧
  (∀ r : ℝ, 0 < r → Integrable (fun ξ => |amplitude α q ξ| ^ r) μ) ∧
  (∀ t ∈ Set.Ico 0 τ,
    TendstoInDistribution (fun N => forwardConcentration α D F V τ c₀ q N t)
      atTop (fun ξ => concentration α D F V τ (amplitude α q ξ) t)
      (fun _ => μ) μ ∧
    ∀ r : ℝ, 0 < r →
      (∀ N, Integrable (fun ξ => |forwardConcentration α D F V τ c₀ q N t ξ| ^ r) μ) ∧
      Integrable (fun ξ => |concentration α D F V τ (amplitude α q ξ) t| ^ r) μ ∧
      Tendsto (fun N => ∫ ξ, |forwardConcentration α D F V τ c₀ q N t ξ| ^ r ∂μ)
        atTop (𝓝 (∫ ξ, |concentration α D F V τ (amplitude α q ξ) t| ^ r ∂μ))) ∧
  (∀ ξ, IntervalIntegrable (concentration α D F V τ (amplitude α q ξ)) volume 0 τ ∧
    intervalExposure α D F V τ (amplitude α q ξ) =
      D * F / (V * kₑ) * relativeExposure α q ξ) ∧
  (∀ ξ, amplitude α q ξ / perfectAmplitude α = relativeExposure α q ξ ∧
    intervalExposure α D F V τ (amplitude α q ξ) /
      intervalExposure α D F V τ (perfectAmplitude α) = relativeExposure α q ξ ∧
    ∀ t ∈ Set.Ico 0 τ,
      concentration α D F V τ (amplitude α q ξ) t /
        concentration α D F V τ (perfectAmplitude α) t = relativeExposure α q ξ) ∧
  (∀ᵐ ξ ∂μ, extendedExposure α q ξ = ENNReal.ofReal (relativeExposure α q ξ)) ∧
  Integrable (relativeExposure α q) μ ∧
  Integrable (fun ξ => (relativeExposure α q ξ - 1) ^ 2) μ ∧
  Integrable (fun ξ => (relativeExposure α q ξ) ^ 2) μ


/-! ### Elementary facts about the elimination model -/

private lemma rpow_div_eq_exp {kₑ τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Real.exp (-kₑ * τ) ^ (t / τ) = Real.exp (-kₑ * t) := by
  rw [← Real.exp_mul]
  congr 1
  field_simp

private lemma continuous_concentration {kₑ τ : ℝ} (hτ : 0 < τ) (D F V a : ℝ) :
    Continuous (concentration (Real.exp (-kₑ * τ)) D F V τ a) := by
  have : concentration (Real.exp (-kₑ * τ)) D F V τ a =
      fun t => Real.exp (-kₑ * t) * (D * F / V) * a := by
    funext t
    simp only [concentration, rpow_div_eq_exp hτ]
  rw [this]
  fun_prop

private lemma integral_exp_neg {kₑ : ℝ} (hk : 0 < kₑ) (τ : ℝ) :
    ∫ t in (0)..τ, Real.exp (-kₑ * t) = (1 - Real.exp (-kₑ * τ)) / kₑ := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := τ) Real.exp
    (show -kₑ ≠ 0 by linarith)
  simp only [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

private lemma intervalExposure_eq {kₑ τ : ℝ} (hk : 0 < kₑ) (hτ : 0 < τ) (D F V a : ℝ) :
    intervalExposure (Real.exp (-kₑ * τ)) D F V τ a =
      D * F / (V * kₑ) * ((1 - Real.exp (-kₑ * τ)) * a) := by
  have : concentration (Real.exp (-kₑ * τ)) D F V τ a =
      fun t => Real.exp (-kₑ * t) * (D * F / V) * a := by
    funext t
    simp only [concentration, rpow_div_eq_exp hτ]
  rw [intervalExposure, this, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_exp_neg hk]
  ring

/-! ### The product law of the adherence record -/

-- The history chains are handled through the product structure of `adherenceLaw`: finite
-- cylinders have product probabilities, an event of the past is independent of the next outcome,
-- and both histories satisfy a one-step recursion (for the consecutive-miss history, almost
-- surely), which gives the Markov factorization (`historyChain_of`).

section Product

variable (p : unitInterval)

private lemma coe_toNNReal_eq (x : unitInterval) :
    ((unitInterval.toNNReal x : NNReal) : ℝ≥0∞) = ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

open Classical in
private lemma bern_apply (s : Set Bool) :
    bernoulliMeasure true false p s = ENNReal.ofReal
      ((if true ∈ s then (p : ℝ) else 0) + (if false ∈ s then 1 - (p : ℝ) else 0)) := by
  classical
  rw [bernoulliMeasure_apply p (Set.toFinite s).measurableSet]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [ht, hf, coe_toNNReal_eq, unitInterval.coe_symm_eq]

private lemma bern_singleton (b : Bool) :
    bernoulliMeasure true false p {b} = ENNReal.ofReal (if b then (p : ℝ) else 1 - p) := by
  rw [bern_apply]
  cases b <;> simp

private lemma measure_cylinder {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι → ℤ)
    (he : Function.Injective e) (c : ι → Bool) :
    adherenceLaw p {ξ | ∀ j, ξ (e j) = c j} =
      ∏ j, bernoulliMeasure true false p {c j} := by
  classical
  have hset : {ξ : Adherence | ∀ j, ξ (e j) = c j} =
      Set.pi ↑(Finset.univ.image e) (fun i => {c (Function.invFun e i)}) := by
    ext ξ
    simp [Set.mem_pi, Function.leftInverse_invFun he _]
  rw [hset, adherenceLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Finset.prod_image (fun x _ y _ h => he h)]
  simp [Function.leftInverse_invFun he _]

/-- The σ-algebra generated by the adherence outcomes at times before `k`. -/
@[instance_reducible] private def pastSigma (k : ℤ) : MeasurableSpace Adherence :=
  ⨆ i ∈ {i : ℤ | i < k}, MeasurableSpace.comap (fun ξ : Adherence => ξ i) inferInstance

private lemma pastSigma_mono {k k' : ℤ} (h : k ≤ k') : pastSigma k ≤ pastSigma k' :=
  biSup_mono fun _ hi => lt_of_lt_of_le hi h

private lemma pastSigma_le (k : ℤ) : pastSigma k ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

private lemma measurable_coord_past {k i : ℤ} (hi : i < k) :
    Measurable[pastSigma k] (fun ξ : Adherence => ξ i) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ {i : ℤ | i < k}) =>
    MeasurableSpace.comap (fun ξ : Adherence => ξ i) inferInstance) i hi)

private lemma measurable_pi_past {k : ℤ} {ι : Type*} (e : ι → ℤ) (he : ∀ i, e i < k) :
    Measurable[pastSigma k] fun ξ : Adherence => fun i => ξ (e i) := by
  let : MeasurableSpace Adherence := pastSigma k
  exact measurable_pi_iff.mpr fun i => measurable_coord_past (he i)

private lemma past_indep (k : ℤ) {A : Set Adherence} (hA : MeasurableSet[pastSigma k] A)
    (B : Set Bool) :
    adherenceLaw p (A ∩ (fun ξ : Adherence => ξ k) ⁻¹' B) =
      adherenceLaw p A * bernoulliMeasure true false p B := by
  have hind : iIndepFun (fun i (ξ : Adherence) => ξ i) (adherenceLaw p) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => bernoulliMeasure true false p)
      (X := fun _ b => b) (fun _ => measurable_id)
  have hind' := (iIndepFun_iff_iIndep _ _ _).mp hind
  have hI := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hind'
    (S := {i : ℤ | i < k}) (T := {k}) (Set.disjoint_singleton_right.mpr (lt_irrefl k))
  rw [Indep_iff] at hI
  have hB : MeasurableSet[⨆ i ∈ ({k} : Set ℤ),
      MeasurableSpace.comap (fun ξ : Adherence => ξ i) inferInstance]
      ((fun ξ : Adherence => ξ k) ⁻¹' B) :=
    le_iSup₂ (f := fun i (_ : i ∈ ({k} : Set ℤ)) =>
      MeasurableSpace.comap (fun ξ : Adherence => ξ i) inferInstance) k rfl _
      ⟨B, (Set.toFinite B).measurableSet, rfl⟩
  rw [hI A _ hA hB]
  congr 1
  rw [← Measure.map_apply (measurable_pi_apply k) (Set.toFinite B).measurableSet, adherenceLaw,
    Measure.infinitePi_map_eval]

/-- The transition probabilities of a history chain driven by the next outcome through `step`. -/
private lemma bern_step {S : Type*} [DecidableEq S] (step : Bool → S) (y : S) :
    bernoulliMeasure true false p {b | step b = y} = ENNReal.ofReal
      ((if y = step true then (p : ℝ) else 0) + (if y = step false then 1 - (p : ℝ) else 0)) := by
  rw [bern_apply]
  congr 1
  simp only [Set.mem_ofPred_eq]
  by_cases h1 : y = step true <;> by_cases h2 : y = step false
  · simp [← h1, ← h2]
  · simp [← h1, h2, Ne.symm h2]
  · simp [h1, Ne.symm h1, ← h2]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma summable_tsum_of_ofReal {ι : Type*} {f : ι → ℝ} {c : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hc : 0 ≤ c) (h : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal c) :
    Summable f ∧ ∑' i, f i = c := by
  have h' : ∑' i, ENNReal.ofReal (f i) ≠ ∞ := by
    rw [h]
    exact ENNReal.ofReal_ne_top
  have hs : Summable f :=
    (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h')).congr
      fun i => Real.coe_toNNReal _ (hf i)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf) hc).mp h

private lemma markov_factor {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (X : Adherence → ℤ → S) (step : S → Bool → S)
    (hX : ∀ k, Measurable[pastSigma (k + 1)] fun ξ => X ξ k)
    (hstep : ∀ k, ∀ᵐ ξ ∂adherenceLaw p, X ξ (k + 1) = step (X ξ k) (ξ (k + 1)))
    (n : ℤ) (r : ℕ) (h : ℕ → S) :
    adherenceLaw p {ξ | ∀ j ≤ r + 1, X ξ (n + (j : ℤ)) = h j} =
      adherenceLaw p {ξ | ∀ j ≤ r, X ξ (n + (j : ℤ)) = h j} *
        bernoulliMeasure true false p {b | step (h r) b = h (r + 1)} := by
  set A := {ξ : Adherence | ∀ j ≤ r, X ξ (n + (j : ℤ)) = h j} with hA
  have hAm : MeasurableSet[pastSigma (n + r + 1)] A := by
    have : A = ⋂ j, ⋂ (_ : j ≤ r), (fun ξ => X ξ (n + j)) ⁻¹' {h j} := by
      ext
      simp [A]
    rw [this]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
    exact (hX (n + j)).mono (pastSigma_mono (by omega)) le_rfl (measurableSet_singleton _)
  have e : ∀ ξ' : Adherence, X ξ' (n + ((r + 1 : ℕ) : ℤ)) = X ξ' (n + r + 1) := fun ξ' => by
    rw [Nat.cast_succ, ← add_assoc]
  have hset : {ξ | ∀ j ≤ r + 1, X ξ (n + (j : ℤ)) = h j} =ᵐ[adherenceLaw p]
      A ∩ (fun ξ : Adherence => ξ (n + r + 1)) ⁻¹' {b | step (h r) b = h (r + 1)} := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hstep (n + r)] with ξ hξ
    constructor
    · intro H
      refine ⟨fun j hj => H j (by omega), ?_⟩
      change step (h r) (ξ (n + r + 1)) = h (r + 1)
      rw [← H r (by omega), ← hξ, ← e, H (r + 1) le_rfl]
    · rintro ⟨HA, hb⟩ j hj
      rcases Nat.lt_or_ge j (r + 1) with hj' | hj'
      · exact HA j (by omega)
      · obtain rfl : j = r + 1 := by omega
        rw [e, hξ, HA r le_rfl]
        exact hb
  rw [measure_congr hset, past_indep p _ hAm]

private lemma historyChain_of {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] [DecidableEq S] (X : Adherence → ℤ → S) (π : S → ℝ) (step : S → Bool → S)
    (P : S → S → ℝ)
    (hX : ∀ k, Measurable[pastSigma (k + 1)] fun ξ => X ξ k)
    (hstep : ∀ k, ∀ᵐ ξ ∂adherenceLaw p, X ξ (k + 1) = step (X ξ k) (ξ (k + 1)))
    (hP : ∀ x y, P x y =
      (if y = step x true then (p : ℝ) else 0) + (if y = step x false then 1 - (p : ℝ) else 0))
    (hπ0 : ∀ x, 0 ≤ π x)
    (hmarg : ∀ n x, adherenceLaw p {ξ | X ξ n = x} = ENNReal.ofReal (π x)) :
    historyChain S (adherenceLaw p) X π P := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hXm : ∀ n, Measurable fun ξ => X ξ n := fun n => (hX n).mono (pastSigma_le _) le_rfl
  have hP0 : ∀ x y, 0 ≤ P x y := fun x y => by
    rw [hP]
    split_ifs <;> linarith
  have hPstep : ∀ x y, bernoulliMeasure true false p {b | step x b = y} =
      ENNReal.ofReal (P x y) := fun x y => by rw [bern_step, hP]
  have hfac := markov_factor p X step hX hstep
  -- the measure of `{X n = x, X (n + 1) = y}`
  have hpair : ∀ n x y, adherenceLaw p {ξ | X ξ n = x ∧ X ξ (n + 1) = y} =
      ENNReal.ofReal (π x * P x y) := fun n x y => by
    have h := hfac n 0 (fun j => if j = 0 then x else y)
    have e1 : {ξ : Adherence | ∀ j : ℕ, j ≤ 0 + 1 → X ξ (n + (j : ℤ)) = if j = 0 then x else y} =
        {ξ | X ξ n = x ∧ X ξ (n + 1) = y} := by
      ext ξ
      constructor
      · intro H
        exact ⟨by simpa using H 0 (by omega), by simpa using H 1 le_rfl⟩
      · rintro ⟨h0, h1⟩ j hj
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simpa
    have e0 : {ξ : Adherence | ∀ j : ℕ, j ≤ 0 → X ξ (n + (j : ℤ)) = if j = 0 then x else y} =
        {ξ | X ξ n = x} := by
      ext ξ
      constructor
      · intro H
        simpa using H 0 le_rfl
      · intro H j hj
        obtain rfl : j = 0 := by omega
        simpa using H
    have e2 : {b | step (if (0 : ℕ) = 0 then x else y) b = if (0 : ℕ) + 1 = 0 then x else y} =
        {b | step x b = y} := by
      simp
    beta_reduce at h
    rw [e1, e0, e2, hmarg, hPstep] at h
    rw [h, ENNReal.ofReal_mul (hπ0 x)]
  -- countable additivity over the value of `X n`
  have hsum : ∀ n (E : Set Adherence), MeasurableSet E →
      ∑' x, adherenceLaw p ({ξ | X ξ n = x} ∩ E) = adherenceLaw p E := fun n E hE => by
    rw [← measure_iUnion]
    · congr 1
      ext ξ
      simp
    · intro x x' hxx'
      exact Set.disjoint_left.mpr fun ξ h h' => hxx' (h.1.symm.trans h'.1)
    · exact fun x => (hXm n (measurableSet_singleton x)).inter hE
  have hπ := summable_tsum_of_ofReal hπ0 zero_le_one (by
    have := hsum 0 Set.univ MeasurableSet.univ
    simp only [Set.inter_univ, measure_univ, hmarg] at this
    rw [this, ENNReal.ofReal_one])
  refine ⟨hXm, hπ0, hπ.1, hπ.2, hP0, fun x => ?_, fun y => ?_, hmarg, fun n r h => ?_⟩
  · have hs : HasSum (P x) ((p : ℝ) + (1 - p)) := by
      have := (hasSum_ite_eq (step x true) (p : ℝ)).add (hasSum_ite_eq (step x false) (1 - (p : ℝ)))
      convert this using 1
      funext y
      rw [hP]
    exact ⟨hs.summable, by rw [hs.tsum_eq]; ring⟩
  · refine summable_tsum_of_ofReal (fun x => mul_nonneg (hπ0 x) (hP0 x y)) (hπ0 y) ?_
    have := hsum 0 {ξ | X ξ (0 + 1) = y} (hXm _ (measurableSet_singleton y))
    simp only [← Set.ofPred_and, hpair] at this
    rw [hmarg] at this
    exact this
  · rw [hfac n r h, hPstep]

end Product

/-! ### The finite-memory history chain -/

private lemma memoryMass_eq_prod (p : ℝ) (m : ℕ) (x : MemoryState m) :
    memoryMass p m x = ∏ j, if x j then p else 1 - p := by
  classical
  have hs : successes m x = (Finset.univ.filter fun j => x j = true).card := by
    simp [successes, Finset.sum_boole]
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + 1)))) (fun j => x j = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  rw [memoryMass, Finset.prod_ite, Finset.prod_const, Finset.prod_const, hs]
  congr 2
  omega

private lemma memoryHistory_succ (m : ℕ) (ξ : Adherence) (k : ℤ) :
    memoryHistory m ξ (k + 1) =
      Fin.snoc (α := fun _ => Bool) (fun j : Fin m => memoryHistory m ξ k j.succ) (ξ (k + 1)) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [memoryHistory, Fin.snoc_last, Fin.val_last]
    congr 1
    ring
  · simp only [memoryHistory, Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_succ]
    congr 1
    push_cast
    ring

private lemma snoc_eq_iff {m : ℕ} (u : Fin m → Bool) (b : Bool) (y : MemoryState m) :
    Fin.snoc (α := fun _ => Bool) u b = y ↔ (∀ j, u j = y j.castSucc) ∧ b = y (Fin.last m) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h, rfl⟩
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [h]

private lemma memoryTransition_eq (p : ℝ) (m : ℕ) (x y : MemoryState m) :
    memoryTransition p m x y =
      (if y = Fin.snoc (α := fun _ => Bool) (fun j : Fin m => x j.succ) true then p else 0) +
        (if y = Fin.snoc (α := fun _ => Bool) (fun j : Fin m => x j.succ) false then 1 - p
          else 0) := by
  simp only [memoryTransition, eq_comm (a := y), snoc_eq_iff]
  by_cases h : ∀ j : Fin m, x j.succ = y j.castSucc <;>
    cases hy : y (Fin.last m) <;> simp [h]

private lemma memory_historyChain (p : unitInterval) (m : ℕ) :
    historyChain (MemoryState m) (adherenceLaw p) (memoryHistory m) (memoryMass p m)
      (memoryTransition p m) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  refine historyChain_of p (memoryHistory m) (memoryMass p m)
    (fun x b => Fin.snoc (α := fun _ => Bool) (fun j : Fin m => x j.succ) b)
    (memoryTransition p m) (fun k => ?_)
    (fun k => Eventually.of_forall fun ξ => memoryHistory_succ m ξ k)
    (memoryTransition_eq p m) (fun x => ?_) (fun n x => ?_)
  · exact measurable_pi_past (fun j : Fin (m + 1) => k - m + j) fun j => by have := j.isLt; omega
  · exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  · have hset : {ξ : Adherence | memoryHistory m ξ n = x} =
        {ξ | ∀ j : Fin (m + 1), ξ (n - m + j) = x j} := by
      ext ξ
      simp [memoryHistory, funext_iff]
    rw [hset, measure_cylinder p (fun j : Fin (m + 1) => n - m + j)
      (fun a b h => Fin.ext (by simpa using h)) x, memoryMass_eq_prod]
    simp_rw [bern_singleton]
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => by split_ifs <;> linarith)]


/-! ### The consecutive-miss history chain -/

private lemma lastSuccess_eq_some_iff {ξ : Adherence} {n : ℤ} {j : ℕ} :
    lastSuccess ξ n = some j ↔ ξ (n - j) = true ∧ ∀ i < j, ξ (n - i) = false := by
  classical
  unfold lastSuccess
  split_ifs with h
  · rw [Option.some_inj, Nat.find_eq_iff]
    simp only [Bool.not_eq_true]
  · simp only [false_iff, not_and]
    intro hj _
    exact h ⟨j, hj⟩

private lemma lastSuccess_eq_none_iff {ξ : Adherence} {n : ℤ} :
    lastSuccess ξ n = none ↔ ∀ i : ℕ, ξ (n - i) = false := by
  classical
  unfold lastSuccess
  split_ifs with h
  · simp only [false_iff, not_forall, Bool.not_eq_false]
    exact h
  · simp only [true_iff]
    intro i
    simpa using fun hi => h ⟨i, hi⟩

private lemma measurableSet_lastSuccess {m : MeasurableSpace Adherence} {n : ℤ}
    (hc : ∀ i ≤ n, Measurable[m] fun ξ : Adherence => ξ i) (o : Option ℕ) :
    MeasurableSet[m] {ξ | lastSuccess ξ n = o} := by
  have hcoord : ∀ (i : ℕ) (b : Bool), MeasurableSet[m] {ξ : Adherence | ξ (n - i) = b} :=
    fun i b => hc (n - i) (by omega) (measurableSet_singleton b)
  cases o with
  | none =>
    simp_rw [lastSuccess_eq_none_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => hcoord i false
  | some j =>
    simp_rw [lastSuccess_eq_some_iff, Set.ofPred_and, Set.ofPred_forall]
    exact (hcoord j true).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hcoord i false)

private lemma measurable_missHistory {m : MeasurableSpace Adherence} {n : ℤ}
    (hc : ∀ i ≤ n, Measurable[m] fun ξ : Adherence => ξ i) :
    Measurable[m] fun ξ => missHistory ξ n := by
  refine measurable_to_countable' fun x => ?_
  have hc' : ∀ i ≤ n - 1, Measurable[m] fun ξ : Adherence => ξ i := fun i hi => hc i (by omega)
  have : (fun ξ => missHistory ξ n) ⁻¹' {x} =
      ⋃ (b : Bool) (o₁ : Option ℕ) (o₂ : Option ℕ)
        (_ : (if b then ((o₁.getD 0 : ℕ) : ℤ) else -((o₂.getD 1 : ℕ) : ℤ)) = x),
        {ξ | ξ n = b} ∩ {ξ | lastSuccess ξ (n - 1) = o₁} ∩ {ξ | lastSuccess ξ n = o₂} := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      exact ⟨_, _, _, h, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨b, o₁, o₂, h, ⟨rfl, rfl⟩, rfl⟩
      exact h
  rw [this]
  exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun o₁ => MeasurableSet.iUnion fun o₂ =>
    MeasurableSet.iUnion fun _ => ((hc n le_rfl (measurableSet_singleton b)).inter
      (measurableSet_lastSuccess hc' o₁)).inter (measurableSet_lastSuccess hc o₂)

private lemma measurable_missHistory_full (n : ℤ) : Measurable fun ξ => missHistory ξ n :=
  measurable_missHistory fun i _ => measurable_pi_apply i

private lemma ae_success (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∀ᵐ ξ ∂adherenceLaw p, ∀ n : ℤ, ∃ k : ℕ, ξ (n - k) = true := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  simp only [not_exists, Bool.not_eq_true]
  have hbound : ∀ K : ℕ, adherenceLaw p {ξ : Adherence | ∀ k : ℕ, ξ (n - k) = false} ≤
      ENNReal.ofReal (1 - p) ^ (K + 1) := fun K => by
    calc adherenceLaw p {ξ : Adherence | ∀ k : ℕ, ξ (n - k) = false}
        ≤ adherenceLaw p {ξ | ∀ j : Fin (K + 1), ξ (n - (j : ℕ)) = (fun _ => false) j} :=
          measure_mono fun ξ h j => h j
      _ = ENNReal.ofReal (1 - p) ^ (K + 1) := by
          rw [measure_cylinder p (fun j : Fin (K + 1) => n - (j : ℕ))
            (fun a b h => Fin.ext (by simpa using h))]
          simp [coe_toNNReal_eq, unitInterval.coe_symm_eq]
  have hlim : Tendsto (fun K : ℕ => ENNReal.ofReal (1 - p) ^ (K + 1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.ofReal_lt_one.mpr (by linarith))).comp (tendsto_add_atTop_nat 1)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim hbound)

private lemma lastSuccess_isSome {ξ : Adherence} (hG : ∀ n : ℤ, ∃ k : ℕ, ξ (n - k) = true)
    (n : ℤ) : ∃ d, lastSuccess ξ n = some d := by
  cases h : lastSuccess ξ n with
  | none =>
    obtain ⟨k, hk⟩ := hG n
    rw [lastSuccess_eq_none_iff] at h
    simp [h k] at hk
  | some d => exact ⟨d, rfl⟩

private lemma lastSuccess_of_true {ξ : Adherence} {n : ℤ} (h : ξ n = true) :
    lastSuccess ξ n = some 0 :=
  lastSuccess_eq_some_iff.mpr ⟨by simpa using h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

private lemma lastSuccess_of_false {ξ : Adherence} {n : ℤ} {d : ℕ} (h : ξ n = false)
    (hd : lastSuccess ξ (n - 1) = some d) : lastSuccess ξ n = some (d + 1) := by
  rw [lastSuccess_eq_some_iff] at hd ⊢
  refine ⟨by rw [← hd.1]; congr 1; push_cast; ring, fun i hi => ?_⟩
  rcases i with _ | i
  · simpa using h
  · rw [← hd.2 i (by omega)]
    congr 1
    push_cast
    ring

private lemma missHistory_succ {ξ : Adherence} (hG : ∀ n : ℤ, ∃ k : ℕ, ξ (n - k) = true)
    (k : ℤ) : missHistory ξ (k + 1) = missStep (missHistory ξ k) (ξ (k + 1)) := by
  obtain ⟨d, hd⟩ := lastSuccess_isSome hG (k - 1)
  have hk1 : k + 1 - 1 = k := by ring
  cases h1 : ξ (k + 1) <;> cases h0 : ξ k
  · have hk : lastSuccess ξ k = some (d + 1) := lastSuccess_of_false h0 hd
    have hk' : lastSuccess ξ (k + 1) = some (d + 1 + 1) :=
      lastSuccess_of_false h1 (by rw [hk1]; exact hk)
    simp only [missHistory, missStep, h0, h1, hk, hk', Option.getD_some]
    push_cast
    split_ifs <;> omega
  · have hk : lastSuccess ξ k = some 0 := lastSuccess_of_true h0
    have hk' : lastSuccess ξ (k + 1) = some (0 + 1) :=
      lastSuccess_of_false h1 (by rw [hk1]; exact hk)
    simp only [missHistory, missStep, h0, h1, hk', hd, Option.getD_some]
    push_cast
    split_ifs <;> omega
  · have hk : lastSuccess ξ k = some (d + 1) := lastSuccess_of_false h0 hd
    simp only [missHistory, missStep, h0, h1, hk1, hk, Option.getD_some]
    push_cast
    split_ifs <;> omega
  · have hk : lastSuccess ξ k = some 0 := lastSuccess_of_true h0
    simp only [missHistory, missStep, h0, h1, hk1, hk, hd, Option.getD_some]
    push_cast
    split_ifs <;> omega

private lemma lastSuccess_measure (p : unitInterval) (n : ℤ) (k : ℕ) :
    adherenceLaw p {ξ | lastSuccess ξ n = some k} =
      ENNReal.ofReal ((1 - p) ^ k * p) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hset : {ξ : Adherence | lastSuccess ξ n = some k} =
      {ξ | ∀ j : Fin (k + 1), ξ (n - (j : ℕ)) = decide ((j : ℕ) = k)} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, lastSuccess_eq_some_iff]
    constructor
    · rintro ⟨hk, hlt⟩ j
      rcases Nat.lt_or_ge (j : ℕ) k with hj | hj
      · simpa [hj.ne] using hlt j hj
      · have : (j : ℕ) = k := by have := j.isLt; omega
        simpa [this] using hk
    · intro H
      refine ⟨by simpa using H (Fin.last k), fun i hi => ?_⟩
      simpa [hi.ne] using H ⟨i, by omega⟩
  rw [hset, measure_cylinder p (fun j : Fin (k + 1) => n - (j : ℕ))
    (fun a b h => Fin.ext (by simpa using h))]
  simp_rw [bern_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => by split_ifs <;> linarith),
    Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, decide_true, ite_true]
  rw [Finset.prod_congr rfl (fun x _ => ite_eq_right (by simpa using x.isLt.ne)), Finset.prod_const,
    Finset.card_univ,
    Fintype.card_fin]

/-- On records with a success at or before every time, the consecutive-miss history at time `n`
takes a value `k ≥ 0` exactly when the dose at `n` is taken and the previous success is `k + 1`
steps back, and a value `-k` with `k ≥ 1` exactly when the last success is `k` steps back. -/
private lemma missHistory_eq_iff {ξ : Adherence} (hG : ∀ n : ℤ, ∃ k : ℕ, ξ (n - k) = true)
    (n : ℤ) (x : ℤ) :
    missHistory ξ n = x ↔
      if 0 ≤ x then ξ n = true ∧ lastSuccess ξ (n - 1) = some x.toNat
      else lastSuccess ξ n = some x.natAbs := by
  obtain ⟨d, hd⟩ := lastSuccess_isSome hG (n - 1)
  cases h0 : ξ n
  · have hk : lastSuccess ξ n = some (d + 1) := lastSuccess_of_false h0 hd
    have hm : missHistory ξ n = -((d + 1 : ℕ) : ℤ) := by simp [missHistory, h0, hk]
    rw [hm, hk]
    split_ifs with hx
    · simp only [false_and, iff_false]
      omega
    · rw [Option.some_inj]
      omega
  · have hk : lastSuccess ξ n = some 0 := lastSuccess_of_true h0
    have hm : missHistory ξ n = (d : ℤ) := by simp [missHistory, h0, hd]
    rw [hm, hk, hd]
    split_ifs with hx
    · simp only [true_and, Option.some_inj]
      omega
    · rw [Option.some_inj]
      omega

private lemma missHistory_measure (p : unitInterval) (hp : 0 < (p : ℝ)) (n x : ℤ) :
    adherenceLaw p {ξ | missHistory ξ n = x} = ENNReal.ofReal (missMass p x) := by
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hG := ae_success p hp
  by_cases hx : 0 ≤ x
  · have hset : {ξ : Adherence | missHistory ξ n = x} =ᵐ[adherenceLaw p]
        {ξ | lastSuccess ξ (n - 1) = some x.toNat} ∩ (fun ξ : Adherence => ξ n) ⁻¹' {true} := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [hG] with ξ hξ
      change missHistory ξ n = x ↔ lastSuccess ξ (n - 1) = some x.toNat ∧ ξ n = true
      rw [missHistory_eq_iff hξ, ite_eq_left hx]
      exact and_comm
    have hm : MeasurableSet[pastSigma n] {ξ : Adherence | lastSuccess ξ (n - 1) = some x.toNat} :=
      measurableSet_lastSuccess (fun i hi => measurable_coord_past (by omega)) _
    rw [measure_congr hset, past_indep p n hm, lastSuccess_measure, bern_singleton, missMass,
      ite_eq_left hx, ite_eq_left rfl, ← ENNReal.ofReal_mul (by
        exact mul_nonneg (pow_nonneg (by linarith) _) p.2.1)]
    congr 1
    ring
  · have hset : {ξ : Adherence | missHistory ξ n = x} =ᵐ[adherenceLaw p]
        {ξ | lastSuccess ξ n = some x.natAbs} := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [hG] with ξ hξ
      rw [missHistory_eq_iff hξ, ite_eq_right hx]
    rw [measure_congr hset, lastSuccess_measure, missMass, ite_eq_right hx]
    congr 1
    ring

private lemma miss_historyChain (p : unitInterval) (hp : 0 < (p : ℝ)) :
    historyChain ℤ (adherenceLaw p) missHistory (missMass p) (missTransition p) := by
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  refine historyChain_of p missHistory (missMass p) missStep (missTransition p)
    (fun k => measurable_missHistory fun i hi => measurable_coord_past (by omega))
    (fun k => (ae_success p hp).mono fun ξ hξ => missHistory_succ hξ k)
    (fun x y => rfl) (fun x => ?_) (missHistory_measure p hp)
  unfold missMass
  split_ifs
  · exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (by linarith) _)
  · exact mul_nonneg p.2.1 (pow_nonneg (by linarith) _)


/-! ### Shift invariance and large-time limits -/

-- The large-time statements use the shift invariance of `adherenceLaw`. Shifting the record by
-- `N` turns the forward concentration at time `t` after dose `N` into
-- `α ^ (t / τ) * (c₀ * α ^ N + D * F / V * S N)`, where `S N` is the partial sum of the pullback
-- series over `n ≤ N`; so the forward concentration has the law of this variable, which converges
-- almost surely to the limiting concentration. Moments are controlled by Minkowski's inequality
-- and the geometric tails of the stationary law.

/-- The shift of an adherence record by `N` dosing times, as a measurable equivalence. -/
private def shiftEquiv (N : ℤ) : Adherence ≃ᵐ Adherence where
  toFun ξ i := ξ (i + N)
  invFun ξ i := ξ (i - N)
  left_inv ξ := by
    funext i
    simp
  right_inv ξ := by
    funext i
    simp
  measurable_toFun := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private lemma shiftEquiv_apply (N : ℤ) (ξ : Adherence) (i : ℤ) : shiftEquiv N ξ i = ξ (i + N) :=
  rfl

private lemma measurePreserving_shift (p : unitInterval) (N : ℤ) :
    MeasurePreserving (shiftEquiv N) (adherenceLaw p) (adherenceLaw p) where
  measurable := (shiftEquiv N).measurable
  map_eq := Measure.map_infinitePi_infinitePi_of_inj (f := fun i : ℤ => i + N)
    (P := fun _ : ℤ => bernoulliMeasure true false p) (add_left_injective N)

private lemma lastSuccess_shift (N : ℤ) (ξ : Adherence) (k : ℤ) :
    lastSuccess (shiftEquiv N ξ) k = lastSuccess ξ (k + N) := by
  have h : ∀ i : ℕ, shiftEquiv N ξ (k - i) = ξ (k + N - i) := fun i => by
    rw [shiftEquiv_apply]
    congr 1
    ring
  cases h1 : lastSuccess ξ (k + N) with
  | none =>
    rw [lastSuccess_eq_none_iff] at h1 ⊢
    intro i
    rw [h]
    exact h1 i
  | some d =>
    rw [lastSuccess_eq_some_iff] at h1 ⊢
    simp only [h]
    exact h1

private lemma dose_shift (q : Protocol) (N : ℤ) (ξ : Adherence) (n : ℤ) :
    dose q (shiftEquiv N ξ) n = dose q ξ (n + N) := by
  cases q with
  | memory m f =>
    simp only [dose]
    congr 1
    funext j
    simp only [memoryHistory, shiftEquiv_apply]
    congr 1
    ring
  | misses f =>
    simp only [dose, missHistory, lastSuccess_shift, shiftEquiv_apply,
      show n - 1 + N = n + N - 1 by ring]

private lemma measurable_dose (q : Protocol) (n : ℤ) : Measurable fun ξ => dose q ξ n := by
  cases q with
  | memory m f =>
    exact (measurable_of_countable f).comp
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  | misses f => exact (measurable_of_countable f).comp (measurable_missHistory_full n)

private lemma integrable_rpow_of_memLp {μ : Measure Adherence} [IsProbabilityMeasure μ]
    {f : Adherence → ℝ} (hf : ∀ K : ℕ, 1 ≤ K → MemLp f K μ) (r : ℝ) (hr : 0 < r) :
    Integrable (fun ξ => |f ξ| ^ r) μ := by
  have hK : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  have h := (hf _ hK).mono_exponent (p := ENNReal.ofReal r) (by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil r))
  have := h.integrable_norm_rpow (by simpa using hr) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using this

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∑' i, ENNReal.ofReal (f i) ≠ ∞) : Summable f :=
  (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h)).congr
    fun i => Real.coe_toNNReal _ (hf i)

/-- The large-time properties of a protocol with nonnegative doses whose dose at time `0` has
finite moments of every order. -/
private lemma protocolLimit_of (p : unitInterval) {α D F V kₑ τ c₀ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hDFV : 0 < D * F / V) (hDFVk : 0 < D * F / (V * kₑ)) (hc₀ : 0 ≤ c₀)
    (hconc : ∀ a, Continuous (concentration α D F V τ a))
    (hexp : ∀ a, intervalExposure α D F V τ a = D * F / (V * kₑ) * ((1 - α) * a))
    (q : Protocol) (hnn : ∀ ξ n, 0 ≤ dose q ξ n)
    (hmom : ∀ K : ℕ, 1 ≤ K → MemLp (fun ξ => dose q ξ 0) K (adherenceLaw p)) :
    protocolLimit (adherenceLaw p) α D F V kₑ τ c₀ q := by
  have hmeas := measurable_dose q
  have hperf : perfectAmplitude α = (1 - α)⁻¹ := tsum_geometric_of_lt_one hα0.le hα1
  have hgeom := summable_geometric_of_lt_one hα0.le hα1
  -- the pullback terms
  have hgm : ∀ n : ℕ, Measurable fun ξ => α ^ n * dose q ξ (-(n : ℤ)) :=
    fun n => (hmeas _).const_mul _
  have hg0 : ∀ (n : ℕ) ξ, 0 ≤ α ^ n * dose q ξ (-(n : ℤ)) :=
    fun n ξ => mul_nonneg (pow_nonneg hα0.le _) (hnn _ _)
  have hdose : ∀ k : ℤ, (fun ξ => dose q ξ k) = (fun ξ => dose q ξ 0) ∘ shiftEquiv k := by
    intro k
    funext ξ
    simp [dose_shift]
  have hlint : ∀ k : ℤ, ∫⁻ ξ, ENNReal.ofReal (dose q ξ k) ∂adherenceLaw p =
      ∫⁻ ξ, ENNReal.ofReal (dose q ξ 0) ∂adherenceLaw p := fun k => by
    have := (measurePreserving_shift p k).lintegral_comp (hmeas 0).ennreal_ofReal
    simpa [dose_shift] using this
  have hI : ∫⁻ ξ, ENNReal.ofReal (dose q ξ 0) ∂adherenceLaw p ≠ ∞ := by
    have h1 := hmom 1 le_rfl
    rw [Nat.cast_one, memLp_one_iff_integrable] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun ξ => hnn ξ 0)]
    exact ENNReal.ofReal_ne_top
  -- almost sure summability of the pullback series
  have hsum_lint : ∫⁻ ξ, ∑' n : ℕ, ENNReal.ofReal (α ^ n * dose q ξ (-(n : ℤ)))
      ∂adherenceLaw p ≠ ∞ := by
    rw [lintegral_tsum fun n => (hgm n).ennreal_ofReal.aemeasurable]
    have : ∀ n : ℕ, ∫⁻ ξ, ENNReal.ofReal (α ^ n * dose q ξ (-(n : ℤ))) ∂adherenceLaw p =
        ENNReal.ofReal (α ^ n) * ∫⁻ ξ, ENNReal.ofReal (dose q ξ 0) ∂adherenceLaw p := by
      intro n
      simp only [ENNReal.ofReal_mul (pow_nonneg hα0.le n)]
      rw [lintegral_const_mul _ (hmeas _).ennreal_ofReal, hlint]
    simp_rw [this]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hI
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hα0.le n) hgeom]
    exact ENNReal.ofReal_ne_top
  have hsummable : ∀ᵐ ξ ∂adherenceLaw p,
      Summable fun n : ℕ => α ^ n * dose q ξ (-(n : ℤ)) := by
    have hmT : Measurable fun ξ => ∑' n : ℕ, ENNReal.ofReal (α ^ n * dose q ξ (-(n : ℤ))) := by
      simp_rw [ENNReal.tsum_eq_iSup_nat]
      exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => (hgm n).ennreal_ofReal
    have := ae_lt_top' hmT.aemeasurable hsum_lint
    filter_upwards [this] with ξ hξ
    exact summable_of_tsum_ofReal_ne_top (hg0 · ξ) hξ.ne
  -- the amplitude as an almost sure limit of partial sums
  have hS : ∀ N, Measurable fun ξ => ∑ n ∈ Finset.range N, α ^ n * dose q ξ (-(n : ℤ)) :=
    fun N => Finset.measurable_sum _ fun n _ => hgm n
  have hconv : ∀ᵐ ξ ∂adherenceLaw p, Tendsto
      (fun N => ∑ n ∈ Finset.range N, α ^ n * dose q ξ (-(n : ℤ))) atTop
      (𝓝 (amplitude α q ξ)) := by
    filter_upwards [hsummable] with ξ hξ
    exact hξ.hasSum.tendsto_sum_nat
  have hAm : AEMeasurable (amplitude α q) (adherenceLaw p) :=
    aemeasurable_of_tendsto_metrizable_ae' (fun N => (hS N).aemeasurable) hconv
  have hA0 : ∀ ξ, 0 ≤ amplitude α q ξ := fun ξ => tsum_nonneg fun n => hg0 n ξ
  -- moments of the amplitude, by Minkowski's inequality
  have hAmem : ∀ K : ℕ, 1 ≤ K → MemLp (amplitude α q) K (adherenceLaw p) := by
    intro K hK
    have hK' : (1 : ℝ≥0∞) ≤ K := by exact_mod_cast hK
    have hE : eLpNorm (fun ξ => dose q ξ 0) K (adherenceLaw p) < ∞ :=
      (hmom K hK).eLpNorm_lt_top
    have hbound : ∀ N, eLpNorm (fun ξ => ∑ n ∈ Finset.range N, α ^ n * dose q ξ (-(n : ℤ)))
        K (adherenceLaw p) ≤
        ENNReal.ofReal (1 - α)⁻¹ * eLpNorm (fun ξ => dose q ξ 0) K (adherenceLaw p) := by
      intro N
      calc eLpNorm (fun ξ => ∑ n ∈ Finset.range N, α ^ n * dose q ξ (-(n : ℤ)))
            K (adherenceLaw p)
          = eLpNorm (∑ n ∈ Finset.range N, fun ξ => α ^ n * dose q ξ (-(n : ℤ)))
              K (adherenceLaw p) := by
            congr 1
            funext ξ
            simp [Finset.sum_apply]
        _ ≤ ∑ n ∈ Finset.range N,
              eLpNorm (fun ξ => α ^ n * dose q ξ (-(n : ℤ))) K (adherenceLaw p) :=
            eLpNorm_sum_le hK'
        _ = ∑ n ∈ Finset.range N, ENNReal.ofReal (α ^ n) *
              eLpNorm (fun ξ => dose q ξ 0) K (adherenceLaw p) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            have : (fun ξ => α ^ n * dose q ξ (-(n : ℤ))) =
                (α ^ n) • ((fun ξ => dose q ξ 0) ∘ shiftEquiv (-(n : ℤ))) := by
              funext ξ
              simp [dose_shift]
            rw [this, eLpNorm_const_smul, eLpNorm_comp_measurePreserving
              (hmeas 0).aestronglyMeasurable (measurePreserving_shift p _),
              Real.eNorm_eq_ofReal (pow_nonneg hα0.le n)]
        _ ≤ ∑' n, ENNReal.ofReal (α ^ n) * eLpNorm (fun ξ => dose q ξ 0) K (adherenceLaw p) :=
            sum_le_tsum _
        _ = ENNReal.ofReal (1 - α)⁻¹ * eLpNorm (fun ξ => dose q ξ 0) K (adherenceLaw p) := by
            rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
              (fun n => pow_nonneg hα0.le n) hgeom, tsum_geometric_of_lt_one hα0.le hα1]
    refine (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hK')).2 ?_
    calc eLpNorm (amplitude α q) K (adherenceLaw p)
        ≤ atTop.liminf fun N => eLpNorm
            (fun ξ => ∑ n ∈ Finset.range N, α ^ n * dose q ξ (-(n : ℤ))) K (adherenceLaw p) :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm (fun N => (hS N).aestronglyMeasurable) _
            hAm.aestronglyMeasurable hconv
      _ ≤ ENNReal.ofReal (1 - α)⁻¹ * eLpNorm (fun ξ => dose q ξ 0) K (adherenceLaw p) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hbound)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  -- the forward concentration in law: partial sums of the pullback series
  let P : ℕ → Adherence → ℝ := fun N η =>
    c₀ * α ^ N + D * F / V * ∑ n ∈ Finset.range (N + 1), α ^ n * dose q η (-(n : ℤ))
  have hpost : ∀ N ξ, postBolus α D F V c₀ q N ξ = P N (shiftEquiv N ξ) := by
    intro N ξ
    simp only [postBolus, P, dose_shift]
    congr 2
    have := Finset.sum_range_reflect (fun n => α ^ n * dose q ξ (-(n : ℤ) + N)) (N + 1)
    rw [← this]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show N + 1 - 1 - j = N - j by omega]
    congr 2
    push_cast [Nat.cast_sub hj']
    ring
  have hPm : ∀ N, Measurable (P N) := fun N =>
    measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun n _ => hgm n))
  have hPconv : ∀ᵐ η ∂adherenceLaw p,
      Tendsto (fun N => P N η) atTop (𝓝 (D * F / V * amplitude α q η)) := by
    filter_upwards [hsummable] with η hη
    have h1 : Tendsto (fun N : ℕ => c₀ * α ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).const_mul c₀
    have h2 := (hη.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (D * F / V)
    simpa [P, amplitude] using h1.add h2
  have hPbound : ∀ᵐ η ∂adherenceLaw p, ∀ N, 0 ≤ P N η ∧
      P N η ≤ c₀ + D * F / V * amplitude α q η := by
    filter_upwards [hsummable] with η hη N
    have hs0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), α ^ n * dose q η (-(n : ℤ)) :=
      Finset.sum_nonneg fun n _ => hg0 n η
    have hs1 : ∑ n ∈ Finset.range (N + 1), α ^ n * dose q η (-(n : ℤ)) ≤ amplitude α q η :=
      hη.sum_le_tsum _ fun n _ => hg0 n η
    have ha : c₀ * α ^ N ≤ c₀ := mul_le_of_le_one_right hc₀ (pow_le_one₀ hα0.le hα1.le)
    refine ⟨add_nonneg (mul_nonneg hc₀ (pow_nonneg hα0.le N)) (mul_nonneg hDFV.le hs0), ?_⟩
    exact add_le_add ha (mul_le_mul_of_nonneg_left hs1 hDFV.le)
  have hfwd : ∀ N t, (fun ξ => forwardConcentration α D F V τ c₀ q N t ξ) =
      (fun η => α ^ (t / τ) * P N η) ∘ shiftEquiv N := by
    intro N t
    funext ξ
    simp [forwardConcentration, hpost]
  -- a dominating variable with all moments
  have hDmem : ∀ (t : ℝ), ∀ K : ℕ, 1 ≤ K → MemLp
      (fun η => α ^ (t / τ) * (c₀ + D * F / V * amplitude α q η)) K (adherenceLaw p) :=
    fun t K hK => ((memLp_const c₀).add ((hAmem K hK).const_mul _)).const_mul _
  have hCmem : ∀ (t : ℝ), ∀ K : ℕ, 1 ≤ K → MemLp
      (fun ξ => concentration α D F V τ (amplitude α q ξ) t) K (adherenceLaw p) :=
    fun t K hK => (hAmem K hK).const_mul (α ^ (t / τ) * (D * F / V))
  refine ⟨fun n => hmeas n, hsummable, hAm, Eventually.of_forall hA0,
    integrable_rpow_of_memLp hAmem, fun t ht => ⟨?_, fun r hr => ?_⟩, fun ξ => ⟨?_, ?_⟩,
    fun ξ => ⟨?_, ?_, fun t ht => ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- convergence in distribution
    have hY : TendstoInDistribution (fun N η => α ^ (t / τ) * P N η) atTop
        (fun ξ => concentration α D F V τ (amplitude α q ξ) t) (fun _ => adherenceLaw p)
        (adherenceLaw p) := by
      refine tendstoInDistribution_of_ae_tendsto (fun N => ((hPm N).const_mul _).aemeasurable)
        (hAm.const_mul (α ^ (t / τ) * (D * F / V))) ?_
      filter_upwards [hPconv] with η hη
      have := hη.const_mul (α ^ (t / τ))
      simpa [concentration, mul_assoc] using this
    have hmaps : ∀ N, (adherenceLaw p).map (fun ξ => forwardConcentration α D F V τ c₀ q N t ξ) =
        (adherenceLaw p).map (fun η => α ^ (t / τ) * P N η) := by
      intro N
      rw [hfwd, ← Measure.map_map ((hPm N).const_mul _) (shiftEquiv N).measurable,
        (measurePreserving_shift p N).map_eq]
    refine ⟨fun N => ?_, hY.aemeasurable_limit, ?_⟩
    · have h := (((hPm N).const_mul (α ^ (t / τ))).comp
        (shiftEquiv N).measurable).aemeasurable (μ := adherenceLaw p)
      rw [← hfwd N t] at h
      exact h
    · have hmaps' : ∀ N, (adherenceLaw p).map (forwardConcentration α D F V τ c₀ q N t) =
          (adherenceLaw p).map (fun η => α ^ (t / τ) * P N η) := hmaps
      simp only [hmaps']
      exact hY.tendsto
  · -- moments
    have hdom : ∀ᵐ η ∂adherenceLaw p, ∀ N, ‖|α ^ (t / τ) * P N η| ^ r‖ ≤
        |α ^ (t / τ) * (c₀ + D * F / V * amplitude α q η)| ^ r := by
      filter_upwards [hPbound] with η hη N
      have hpos : 0 ≤ α ^ (t / τ) := Real.rpow_nonneg hα0.le _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hr.le
      rw [abs_of_nonneg (mul_nonneg hpos (hη N).1),
        abs_of_nonneg (mul_nonneg hpos ((hη N).1.trans (hη N).2))]
      exact mul_le_mul_of_nonneg_left (hη N).2 hpos
    have hYm : ∀ N, Measurable fun η => |α ^ (t / τ) * P N η| ^ r := fun N =>
      (continuous_abs.measurable.comp ((hPm N).const_mul _)).pow_const r
    have hYint : ∀ N, Integrable (fun η => |α ^ (t / τ) * P N η| ^ r) (adherenceLaw p) :=
      fun N => (integrable_rpow_of_memLp (hDmem t) r hr).mono' (hYm N).aestronglyMeasurable
        (by filter_upwards [hdom] with η h using h N)
    have hint_eq : ∀ N, ∫ ξ, |forwardConcentration α D F V τ c₀ q N t ξ| ^ r ∂adherenceLaw p =
        ∫ η, |α ^ (t / τ) * P N η| ^ r ∂adherenceLaw p := by
      intro N
      have := (measurePreserving_shift p N).integral_comp'
        (fun η => |α ^ (t / τ) * P N η| ^ r)
      rw [← this]
      congr 1
      funext ξ
      rw [show forwardConcentration α D F V τ c₀ q N t ξ =
        ((fun η => α ^ (t / τ) * P N η) ∘ shiftEquiv N) ξ from congrFun (hfwd N t) ξ]
      rfl
    refine ⟨fun N => ?_, integrable_rpow_of_memLp (hCmem t) r hr, ?_⟩
    · have h := (measurePreserving_shift p N).integrable_comp (hYm N).aestronglyMeasurable
      have hf : (fun ξ => |forwardConcentration α D F V τ c₀ q N t ξ| ^ r) =
          (fun η => |α ^ (t / τ) * P N η| ^ r) ∘ shiftEquiv N := by
        funext ξ
        rw [show forwardConcentration α D F V τ c₀ q N t ξ =
          ((fun η => α ^ (t / τ) * P N η) ∘ shiftEquiv N) ξ from congrFun (hfwd N t) ξ]
        rfl
      rw [hf]
      exact h.mpr (hYint N)
    · simp_rw [hint_eq]
      refine tendsto_integral_of_dominated_convergence _ (fun N => (hYm N).aestronglyMeasurable)
        (integrable_rpow_of_memLp (hDmem t) r hr) (fun N => by
          filter_upwards [hdom] with η h using h N) ?_
      filter_upwards [hPconv] with η hη
      have hc : Continuous fun x : ℝ => |x| ^ r := continuous_abs.rpow_const fun _ => Or.inr hr.le
      have := (hc.tendsto _).comp (hη.const_mul (α ^ (t / τ)))
      simpa [concentration, Function.comp_def, mul_assoc] using this
  · exact (hconc _).intervalIntegrable _ _
  · rw [hexp]
    rfl
  · rw [relativeExposure, hperf]
    field_simp
  · have h1 : (1 : ℝ) - α ≠ 0 := by linarith
    rw [hexp, hexp, hperf, relativeExposure, mul_inv_cancel₀ h1, mul_one,
      mul_div_cancel_left₀ _ hDFVk.ne']
  · rw [relativeExposure, hperf]
    simp only [concentration]
    rw [mul_div_mul_left _ _ (mul_pos (Real.rpow_pos_of_pos hα0 _) hDFV).ne', div_inv_eq_mul,
      mul_comm]
  · filter_upwards [hsummable] with ξ hξ
    rw [extendedExposure, relativeExposure, amplitude, ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by linarith) (hg0 n ξ))
        (hξ.mul_left _)]
    simp_rw [mul_assoc]
  · have h := (hAmem 1 le_rfl).const_mul (1 - α)
    rw [Nat.cast_one, memLp_one_iff_integrable] at h
    exact h
  · have h := ((hAmem 2 (by norm_num)).const_mul (1 - α)).sub (memLp_const 1)
    rw [Nat.cast_ofNat] at h
    exact h.integrable_sq
  · have h := (hAmem 2 (by norm_num)).const_mul (1 - α)
    rw [Nat.cast_ofNat] at h
    exact h.integrable_sq

private lemma memLp_memory (p : unitInterval) {m : ℕ} {f : MemoryState m → ℝ}
    (hf : ∀ x, 0 ≤ f x) (K : ℕ) :
    MemLp (fun ξ => dose (.memory m f) ξ 0) K (adherenceLaw p) :=
  MemLp.of_bound (measurable_dose _ 0).aestronglyMeasurable (∑ x, f x)
    (Eventually.of_forall fun ξ => by
      change ‖f (memoryHistory m ξ 0)‖ ≤ _
      rw [Real.norm_of_nonneg (hf _)]
      exact Finset.single_le_sum (fun x _ => hf x) (Finset.mem_univ _))

private lemma memLp_misses (p : unitInterval) (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {f : ℤ → ℝ} {B₀ B₁ : ℝ} (hB₀ : 0 < B₀) (hB₁ : 0 < B₁)
    (hf : ∀ k : ℤ, 0 ≤ f k ∧ f k ≤ B₀ * |(k : ℝ)| + B₁) (K : ℕ) (hK : 1 ≤ K) :
    MemLp (fun ξ => dose (.misses f) ξ 0) K (adherenceLaw p) := by
  have hXm := measurable_missHistory_full 0
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  rw [memLp_iff_eLpNorm_of_ne_zero hK0,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hK0 (ENNReal.natCast_ne_top K)
      (measurable_dose _ 0).aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast, dose]
  rw [← lintegral_map (f := fun x : ℤ => ‖f x‖ₑ ^ K) (measurable_of_countable _) hXm,
    lintegral_countable']
  simp_rw [Measure.map_apply hXm (measurableSet_singleton _)]
  have hmass : ∀ x : ℤ, adherenceLaw p ((fun ξ => missHistory ξ 0) ⁻¹' {x}) =
      ENNReal.ofReal (missMass p x) := fun x => missHistory_measure p hp 0 x
  simp_rw [hmass]
  have hq0 : 0 < 1 - (p : ℝ) := by linarith
  set c := B₀ + B₁
  have hc : 0 < c := by positivity
  have hterm : ∀ x : ℤ, ‖f x‖ₑ ^ K * ENNReal.ofReal (missMass p x) ≤
      ENNReal.ofReal (c ^ K * ((x.natAbs : ℝ) + 1) ^ K * (1 - p) ^ x.natAbs) := by
    intro x
    have hab : |(x : ℝ)| = (x.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h1 : f x ^ K ≤ c ^ K * ((x.natAbs : ℝ) + 1) ^ K := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (hf x).1 ?_ K
      have := (hf x).2
      rw [hab] at this
      have h0 : (0 : ℝ) ≤ x.natAbs := Nat.cast_nonneg _
      nlinarith
    have h2 : missMass p x ≤ (1 - p) ^ x.natAbs := by
      have hpp : (p : ℝ) ^ 2 ≤ 1 := by nlinarith
      unfold missMass
      split_ifs with hx
      · rw [show x.toNat = x.natAbs by omega]
        exact mul_le_of_le_one_left (pow_nonneg hq0.le _) hpp
      · exact mul_le_of_le_one_left (pow_nonneg hq0.le _) p.2.2
    have hm0 : 0 ≤ missMass p x := by
      unfold missMass
      split_ifs
      · exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg hq0.le _)
      · exact mul_nonneg p.2.1 (pow_nonneg hq0.le _)
    rw [Real.eNorm_eq_ofReal (hf x).1, ← ENNReal.ofReal_pow (hf x).1,
      ← ENNReal.ofReal_mul (pow_nonneg (hf x).1 _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul h1 h2 hm0 (by positivity))
  have hgeo : Summable fun n : ℕ => ((n : ℝ) + 1) ^ K * (1 - (p : ℝ)) ^ n := by
    have hq1 : ‖1 - (p : ℝ)‖ < 1 := by
      rw [Real.norm_of_nonneg hq0.le]
      linarith
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ K * (1 - (p : ℝ)) ^ n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one K hq1)
    refine (h1.mul_left (1 - (p : ℝ))⁻¹).congr fun n => ?_
    push_cast
    rw [pow_succ]
    field_simp
  have hsum : Summable fun x : ℤ => c ^ K * ((x.natAbs : ℝ) + 1) ^ K * (1 - (p : ℝ)) ^ x.natAbs :=
    Summable.of_nat_of_neg ((hgeo.mul_left (c ^ K)).congr fun n => by simp [mul_assoc])
      ((hgeo.mul_left (c ^ K)).congr fun n => by simp [mul_assoc])
  calc ∑' x : ℤ, ‖f x‖ₑ ^ K * ENNReal.ofReal (missMass p x)
      ≤ ∑' x : ℤ, ENNReal.ofReal (c ^ K * ((x.natAbs : ℝ) + 1) ^ K * (1 - p) ^ x.natAbs) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' x : ℤ, c ^ K * ((x.natAbs : ℝ) + 1) ^ K * (1 - p) ^ x.natAbs) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

set_option linter.unusedVariables false in
/-- A one-compartment first-order elimination model with periodic scheduled bolus doses and
independent Bernoulli adherence defines finite-memory and consecutive-miss dosing protocols, their
large-time random pullback concentration, and dimensionless exposure statistics relative to perfect
adherence.

**One-compartment elimination and perfect adherence.** Fix dose size $D > 0$, bioavailability
$F \in (0, 1]$, distribution volume $V > 0$, elimination rate $k_e > 0$, and dosing interval
$\tau > 0$. The bound $F \le 1$ (hypothesis `hF₁`) is kept because the page's model assumes
$F \le 1$ ($F \in (0, 1]$); the proof does not use it. Define the per-interval survival fraction

$$
\alpha = e^{-k_e \tau} \in (0, 1).
$$

The impulsive one-compartment model is represented by exponential washout between scheduled boluses
and concentration jumps of $DF f_n/V$ at times $n\tau$. Fix a finite deterministic concentration
$c_0 \ge 0$ immediately before the bolus at time zero. Writing $c_N^+$ for concentration
immediately after dose $N$, the model satisfies

$$
c_0^+ = c_0 + \frac{DF}{V}f_0,\qquad
c_{N+1}^+ = \alpha c_N^+ + \frac{DF}{V}f_{N+1},
$$

and

$$
c(N\tau+t)=\alpha^{t/\tau}c_N^+,\qquad
\frac{d}{dt}c(N\tau+t)=-k_e c(N\tau+t),\qquad 0\le t<\tau.
$$

A perfectly adherent patient ($f_n \equiv 1$) approaches the periodic limit

$$
C^{\mathrm{perf}}(t) = \alpha^{t/\tau} \frac{DF}{V} A^{\mathrm{perf}}, \qquad
A^{\mathrm{perf}} = \sum_{n=0}^\infty \alpha^n = \frac{1}{1 - \alpha}, \qquad
t \in [0, \tau),
$$

with single-interval exposure

$$
\mathrm{AUC}^{\mathrm{perf}} = \int_0^\tau C^{\mathrm{perf}}(t)\,dt = \frac{DF}{V k_e}.
$$

**Adherence process and Markov history chains.** Fix adherence probability $p \in (0, 1)$, and let
$\{\xi_n\}_{n \in \mathbb{Z}}$ be i.i.d. $\mathrm{Bernoulli}(p)$ random variables ($\xi_n = 1$
with probability $p$ if the $n$th dose is taken; $\xi_n = 0$ with probability $1 - p$ if
missed). Their law is the product of Bernoulli measures on $\{0,1\}^{\mathbb Z}$. Two stationary
Markov history chains are used:

1. _Finite-memory history chain (__$m \ge 0$__)._ Set
$X_n = (\xi_{n-m}, \dots, \xi_n) \in \{0, 1\}^{m+1}$ and index states as
$x = (x_{-m}, \dots, x_0) \in \{0, 1\}^{m+1}$. The transition matrix
$P \in \mathbb{R}^{2^{m+1} \times 2^{m+1}}$ has entries $P(x, y) = p$ if $y_0 = 1$, $1 - p$
if $y_0 = 0$, whenever $(x_{-m+1}, \dots, x_0) = (y_{-m}, \dots, y_{-1})$, and $0$ otherwise.
Its stationary distribution is

$$
\pi(x) = p^{s(x)}(1 - p)^{m + 1 - s(x)}, \qquad s(x) = \sum_{j=-m}^0 x_j.
$$

A finite-memory **dosing protocol** is a map $f : \{0, 1\}^{m+1} \to [0, \infty)$, with dose
multiplier $f_n = f(X_n)$.

2. _Consecutive-miss history chain on_ _$\mathbb{Z}$__._ Define $X_n \in \mathbb{Z}$ by
$X_n = 0$ if $\xi_n = \xi_{n-1} = 1$, $X_n = k \ge 1$ if $\xi_n = 1$,
$\xi_{n-1} = \dots = \xi_{n-k} = 0$, $\xi_{n-k-1} = 1$, and $X_n = -k \le -1$ if
$\xi_n = \dots = \xi_{n-k+1} = 0$, $\xi_{n-k} = 1$. If there is no preceding success, set
$X_n=0$ at a successful dose and $X_n=-1$ at a missed dose. Almost surely every integer time has
a success at or before it. The same conventions apply to deterministic sequences in the worst-case
supremum.

Its stationary law on $\mathbb{Z}$ is $\pi(k) = p^2(1 - p)^k$ for $k \ge 0$ and
$\pi(-k) = p(1 - p)^k$ for $k \ge 1$. A linearly bounded protocol is
$f : \mathbb{Z} \to [0, \infty)$ satisfying $0 \le f(k) \le B_0 |k| + B_1$ for constants
$B_0, B_1 > 0$.

**Canonical protocols.** Each protocol sets $f_n = 0$ whenever $\xi_n = 0$, and when
$\xi_n = 1$ specifies:

- _single dose_ ($m = 0$): $f_n^{\mathrm{single}} = 1$;
- _boost_ ($m = 1$, parameter $b \ge 0$): $f_n^{\mathrm{boost}} = 1$ if $\xi_{n-1} = 1$, and
$1 + b$ if $\xi_{n-1} = 0$ (specializing to _single_ at $b = 0$, _double_ at $b = 1$,
_fractional_ at $b = \alpha$, and _$1.5$__-dose_ at $b = 1/2$);
- _triple dose_ ($m = 2$): $f_n^{\mathrm{triple}} = 1$ if $\xi_{n-1} = 1$, $2$ if
$\xi_{n-1} = 0, \xi_{n-2} = 1$, and $3$ if $\xi_{n-1} = \xi_{n-2} = 0$;
- _all dose_ (consecutive-miss chain): $f^{\mathrm{all}}(k) = k + 1$ for $k \ge 0$ and $0$ for
$k < 0$.

These canonical protocols satisfy their respective nonnegativity and boundedness conditions.

**Large-time concentration and relative exposure.** For any finite-memory or linearly bounded
protocol, the random pullback series

$$
A = \sum_{n=0}^\infty \alpha^n f(X_{-n})
$$

converges almost surely. Its real-valued definition is assigned zero on nonsummable sequences. Doses
are measurable, $A$ is almost-everywhere measurable and nonnegative, and every positive absolute
moment of $A$ is finite.

With the deterministic initialization and post-bolus convention above, the finite-horizon
concentration is

$$
c(N\tau+t)
=
\alpha^{t/\tau}
\left(
c_0\alpha^N+\frac{DF}{V}\sum_{j=0}^{N}\alpha^{N-j}f(X_j)
\right).
$$

It converges in distribution as $N\to\infty$ to $C(t) = \alpha^{t/\tau} \frac{DF}{V} A$ for
$t \in [0, \tau)$. For every real $r>0$, both finite-horizon and limiting absolute moments are
finite, and

$$
\mathbb E\!\left[|c(N\tau+t)|^r\right]
\longrightarrow
\mathbb E\!\left[|C(t)|^r\right].
$$

This is convergence of moments of the laws, not convergence in $L^r$ on the original
forward-process coupling. The limiting concentration is interval integrable, with interval exposure
$\mathrm{AUC} = \int_0^\tau C(t)\,dt$ satisfying

$$
\mathrm{AUC}=\frac{DF}{Vk_e}(1-\alpha)A.
$$

The **relative exposure** random variable is

$$
Z = \frac{\mathrm{AUC}}{\mathrm{AUC}^{\mathrm{perf}}} = \frac{C(t)}{C^{\mathrm{perf}}(t)}
= \frac{A}{A^{\mathrm{perf}}} = (1 - \alpha) A,
$$

independent of $t \in [0, \tau)$ and of $D, F, V$, with the protocol and $\alpha$ fixed. Its
mean and second moment, and the second moment of $Z-1$, are finite.

The extended sum
$Z_{\mathrm{ext}}(\xi) = \sum_{n \ge 0} (1-\alpha)\alpha^n f(X_{-n}(\xi)) \in [0, \infty]$
(`extendedExposure`) equals $Z$ almost surely. The mean, relative root-mean-square deviation,
coefficient of variation and worst-case relative exposure are the separate definitions
`meanExposure`, `rmsDeviation`, `coefficientVariation` and `worstExposure`; this declaration states
none of their values.

Sources: Elijah D. Counterman and Sean D. Lawley, "What should patients do if they
miss a dose of medication? A theoretical approach", Journal of Pharmacokinetics
and Pharmacodynamics 48 (2021), 873–892, https://doi.org/10.1007/s10928-021-09777-6;
arXiv:2102.05442, https://doi.org/10.48550/arXiv.2102.05442, Section 2.1,
Eqs. (3), (7)–(20); Section 3, Eq. (24); Section 3.5, Eqs. (32)–(33);
Appendix A.1–A.2, Eqs. (34)–(47), (59)–(62), and A.4, Eq. (69). -/
@[nolint unusedArguments]
public theorem nonadherent_bolus_dosing
    (D F V kₑ τ c₀ : ℝ) (p : unitInterval)
    (hD : 0 < D) (hF : 0 < F) (hF₁ : F ≤ 1) (hV : 0 < V)
    (hkₑ : 0 < kₑ) (hτ : 0 < τ) (hc₀ : 0 ≤ c₀)
    (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    let α := Real.exp (-kₑ * τ)
    let μ := adherenceLaw p
    0 < α ∧ α < 1 ∧
    HasSum (fun n : ℕ => α ^ n) (1 / (1 - α)) ∧
    perfectAmplitude α = 1 / (1 - α) ∧
    (∀ t ∈ Set.Ico 0 τ,
      concentration α D F V τ (perfectAmplitude α) t =
        α ^ (t / τ) * (D * F / V) / (1 - α) ∧
      Tendsto (fun N => forwardConcentration α D F V τ c₀ single N t (fun _ => true))
        atTop (𝓝 (concentration α D F V τ (perfectAmplitude α) t))) ∧
    IntervalIntegrable (concentration α D F V τ (perfectAmplitude α)) volume 0 τ ∧
    intervalExposure α D F V τ (perfectAmplitude α) = D * F / (V * kₑ) ∧
    iIndepFun (fun n : ℤ => fun ξ : Adherence => ξ n) μ ∧
    (∀ n : ℤ, HasLaw (fun ξ : Adherence => ξ n) (bernoulliMeasure true false p) μ) ∧
    (∀ m : ℕ, historyChain (MemoryState m) μ (memoryHistory m)
      (memoryMass (p : ℝ) m) (memoryTransition (p : ℝ) m)) ∧
    historyChain ℤ μ missHistory (missMass (p : ℝ)) (missTransition (p : ℝ)) ∧
    (∀ᵐ ξ ∂μ, ∀ n : ℤ, ∃ k : ℕ, ξ (n - (k : ℤ)) = true) ∧
    admissible single ∧ admissible triple ∧ admissible allDose ∧
    (∀ b : ℝ, 0 ≤ b → admissible (boost b)) ∧
    (∀ ξ n, dose (boost 0) ξ n = dose single ξ n) ∧
    (∀ b : ℝ, ∀ ξ n, dose (boost b) ξ n =
      if ξ n then if ξ (n - 1) then 1 else 1 + b else 0) ∧
    (∀ ξ n, dose triple ξ n =
      if ξ n then if ξ (n - 1) then 1 else if ξ (n - 2) then 2 else 3 else 0) ∧
    (∀ ξ n, dose allDose ξ n =
      if 0 ≤ missHistory ξ n then (missHistory ξ n : ℝ) + 1 else 0) ∧
    (∀ q : Protocol, ∀ ξ,
      postBolus α D F V c₀ q 0 ξ = c₀ + D * F / V * dose q ξ 0 ∧
      (∀ N, postBolus α D F V c₀ q (N + 1) ξ =
        α * postBolus α D F V c₀ q N ξ + D * F / V * dose q ξ (N + 1 : ℤ)) ∧
      ∀ N t, HasDerivAt (fun s => forwardConcentration α D F V τ c₀ q N s ξ)
        (-kₑ * forwardConcentration α D F V τ c₀ q N t ξ) t) ∧
    (∀ q : Protocol, admissible q → protocolLimit μ α D F V kₑ τ c₀ q) := by
  intro α μ
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hkₑ hτ])
  have hrpow : ∀ t, α ^ (t / τ) = Real.exp (-kₑ * t) := rpow_div_eq_exp hτ
  have hconc : ∀ a, Continuous (concentration α D F V τ a) :=
    fun a => continuous_concentration hτ D F V a
  have hexp : ∀ a, intervalExposure α D F V τ a = D * F / (V * kₑ) * ((1 - α) * a) :=
    fun a => intervalExposure_eq hkₑ hτ D F V a
  have hgeom := hasSum_geometric_of_lt_one hα0.le hα1
  have hperf : perfectAmplitude α = 1 / (1 - α) := by
    rw [perfectAmplitude, tsum_geometric_of_lt_one hα0.le hα1, one_div]
  have hDFV : 0 < D * F / V := by positivity
  have hDFVk : 0 < D * F / (V * kₑ) := by positivity
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  have hdose1 : ∀ j : ℤ, dose single (fun _ => true) j = 1 := fun j => by
    simp [dose, single, memoryHistory]
  refine ⟨hα0, hα1, by rw [one_div]; exact hgeom, hperf, fun t ht => ⟨?_, ?_⟩,
    (hconc _).intervalIntegrable _ _, ?_,
    iIndepFun_infinitePi (P := fun _ : ℤ => bernoulliMeasure true false p) (X := fun _ b => b)
      (fun _ => measurable_id),
    fun n => (measurePreserving_eval_infinitePi (fun _ : ℤ => bernoulliMeasure true false p)
      n).hasLaw,
    fun m => memory_historyChain p m, miss_historyChain p hp, ae_success p hp, ?_, ?_, ?_,
    fun b hb => ?_, fun ξ n => ?_, fun b ξ n => ?_, fun ξ n => ?_, fun ξ n => rfl,
    fun q ξ => ⟨?_, fun N => ?_, fun N s => ?_⟩, fun q hq => ?_⟩
  · rw [concentration, hperf]
    ring
  · have hpost1 : ∀ N, postBolus α D F V c₀ single N (fun _ => true) =
        c₀ * α ^ N + D * F / V * ∑ i ∈ Finset.range (N + 1), α ^ i := by
      intro N
      simp only [postBolus, hdose1, mul_one]
      have := Finset.sum_range_reflect (fun i => α ^ i) (N + 1)
      simp only [Nat.add_sub_cancel] at this
      rw [this]
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).const_mul c₀
    have h2 := (hgeom.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (D * F / V)
    have h3 := (h1.add h2).const_mul (α ^ (t / τ))
    have e : concentration α D F V τ (perfectAmplitude α) t =
        α ^ (t / τ) * (c₀ * 0 + D * F / V * (1 - α)⁻¹) := by
      rw [concentration, hperf]
      ring
    rw [e]
    refine h3.congr fun N => ?_
    simp [forwardConcentration, hpost1]
  · rw [hexp, hperf]
    field_simp
  · simp only [single, admissible]
    intro x
    split_ifs <;> norm_num
  · simp only [triple, admissible]
    intro x
    split_ifs <;> norm_num
  · simp only [allDose, admissible]
    refine ⟨1, 1, one_pos, one_pos, fun k => ?_⟩
    by_cases hk : 0 ≤ k
    · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [ite_eq_left hk]
      exact ⟨by linarith, by linarith [le_abs_self (k : ℝ)]⟩
    · rw [ite_eq_right hk]
      exact ⟨le_rfl, by positivity⟩
  · simp only [boost, admissible]
    intro x
    split_ifs <;> linarith
  · simp [dose, boost, single, memoryHistory]
  · simp [dose, boost, memoryHistory]
  · simp [dose, triple, memoryHistory, show n - 2 + 1 = n - 1 by ring]
  · simp [postBolus]
  · have hs : ∑ j ∈ Finset.range (N + 1), α ^ (N + 1 - j) * dose q ξ j =
        α * ∑ j ∈ Finset.range (N + 1), α ^ (N - j) * dose q ξ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show N + 1 - j = N - j + 1 by have := Finset.mem_range.mp hj; omega, pow_succ]
      ring
    rw [postBolus, postBolus, Finset.sum_range_succ, hs, Nat.sub_self, pow_zero, one_mul]
    push_cast
    ring
  · have hf : (fun s => forwardConcentration α D F V τ c₀ q N s ξ) =
        fun s => Real.exp (-kₑ * s) * postBolus α D F V c₀ q N ξ := by
      funext s
      rw [forwardConcentration, hrpow]
    rw [hf, forwardConcentration, hrpow]
    have := ((hasDerivAt_id' s).const_mul (-kₑ)).exp.mul_const (postBolus α D F V c₀ q N ξ)
    convert this using 1
    ring
  · cases q with
    | memory m f =>
      have hq' : ∀ x, 0 ≤ f x := hq
      exact protocolLimit_of p hα0 hα1 hDFV hDFVk hc₀ hconc hexp _ (fun ξ n => hq' _)
        (fun K _ => memLp_memory p hq' K)
    | misses f =>
      obtain ⟨B₀, B₁, hB₀, hB₁, hf⟩ := hq
      exact protocolLimit_of p hα0 hα1 hDFV hDFVk hc₀ hconc hexp _ (fun ξ n => (hf _).1)
        (memLp_misses p hp hp₁ hB₀ hB₁ hf)

end WantedExt.Biology.NonadherentBolusDosingWanted
