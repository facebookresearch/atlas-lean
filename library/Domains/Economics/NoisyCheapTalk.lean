/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noisy cheap talk

The noise model of Blume, Board and Kawamura in the uniform–quadratic case: a sender with a
type uniform on `[0, 1]` and bias `b` sends a message in `[0, 1]`, which reaches the receiver
with probability `1 - ε` and is otherwise replaced by an independent uniform draw; for `ε = 0`
it is the Crawford–Sobel model.

## Main definitions

* `unif`: the uniform distribution on `[0, 1]`.
* `law ε σ`: the joint distribution of the type and the received message, for `0 ≤ ε ≤ 1` and a
  Markov kernel `σ`.
* `payoffR`, `payoffS`: the receiver's and the sender's ex ante expected payoffs.
* `IsEquilibrium`: sender optimality almost surely for each type, and a conditional-mean condition
  for the receiver.

## Main results

* `noisyTalk_paretoSuperior`: for positive bias, the sender's expected payoff is the receiver's
  minus $b^2$ in every equilibrium at noise levels $0 \leq \varepsilon < 1$. If $0 < b < 1/2$
  and $b \ne 1/(2N^2)$ for every integer $N > 1$, every sufficiently small positive noise level
  admits an equilibrium strictly better for both players than every noiseless equilibrium.
* `cs_payoff`: for positive bias, every equilibrium without noise gives the receiver the payoff
  `-1/(12K²) - b²(K² - 1)/3` for some `K ≥ 1` with `2bK(K - 1) < 1`.

## Implementation notes

* The sender's behavior strategy is a Markov kernel, measurable in the type. Bayes' rule is the
  identity `∫ (θ - ρ m) = 0` over the event that the received message lies in a measurable set,
  so that strategies with atoms, such as the front-loading one, are covered; actions in `[0, 1]`
  stand for beliefs about the types. The sender's optimality holds for almost every message of
  her strategy.
* The Crawford–Sobel side is derived here, without disintegrating the joint distribution. Almost
  every type sends a message whose action is closest to `θ + b`; Bayes' rule on the event that the
  action lies within `2b` below another available action shows that event to be null, so the
  actions induced with positive probability are finitely many and at least $2b$ apart. They cut
  `[0, 1]` into cells with midpoint actions and lengths growing by `4b`, hence the payoff formula
  `cs_payoff`.
* The noise side is the source's `N`-step front-loading profile for
  `1/(2N²) < b < 1/(2(N - 1)²)` (`sender`, `receiver`): it is an equilibrium (`Valid`) and its
  receiver payoff is `noiseValue`. Its noise level is `epsOf b N θ₁`, the source's (12), and the
  intermediate value theorem gives a boundary `θ₁` for each small `ε`.
* Not stated here: the other results of the source, among them the interval structure of the
  equilibria of the general noise model (Propositions 1–8), the optimal noise level, the
  correlated noise of Section 5.1, the common-interest results of Section 5.2, and Example 1.

## References

* A. Blume, O. J. Board and K. Kawamura, "Noisy talk", *Theoretical Economics* 2(4) (2007),
  395–440.
* V. P. Crawford and J. Sobel, "Strategic information transmission", *Econometrica* 50(6)
  (1982), 1431–1451 (not read).
-/

@[expose] public section

namespace Domains.Economics.NoisyCheapTalk

open MeasureTheory ProbabilityTheory Set Topology

/-- **The uniform distribution on $[0, 1]$.** It is the prior distribution of the sender's type.

Source: the noise model of A. Blume, O. J. Board and K. Kawamura, “Noisy talk”, *Theoretical
Economics* 2(4) (2007), 395–440. -/
noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif, Real.volume_Icc]⟩

/-- **The joint distribution of the type and the received message, for $0 \le \varepsilon \le 1$ and
a Markov kernel $\sigma$.** The type $\theta$ is uniform on $[0, 1]$ and the sender's behavior
strategy $\sigma$ gives the law of the message sent by each type. With probability $1 - \varepsilon$
the receiver gets the message that was sent, and with probability $\varepsilon$ an independent
uniform draw from $[0, 1]$. For every real $\varepsilon$ and every kernel $\sigma$ the value is the
measure $\max(1 - \varepsilon, 0)$ times the composition-product of the uniform law on $[0, 1]$ and
$\sigma$, plus $\max(\varepsilon, 0)$ times the product of two uniform laws on $[0, 1]$; when
$\sigma$ is a Markov kernel, the composition-product is the joint law of the type and the message
sent.

Source: the noise model of A. Blume, O. J. Board and K. Kawamura, “Noisy talk”, *Theoretical
Economics* 2(4) (2007), 395–440. -/
noncomputable def law (ε : ℝ) (σ : Kernel ℝ ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 - ε) • (unif ⊗ₘ σ) + ENNReal.ofReal ε • unif.prod unif

/-- **The receiver's ex ante expected payoff, for $0 \le \varepsilon \le 1$ and a Markov kernel
$\sigma$.** It is $\mathbb{E}[-(\theta - \rho(m))^2]$, where $\theta$ is the type, $m$ the received
message and $\rho(m)$ the action taken after it. For every real $\varepsilon$ and every kernel
$\sigma$ the value is the Bochner integral of $-(\theta - \rho(m))^2$ over the pairs $(\theta, m)$
with respect to the measure of the pairs of a type and a received message, which is a joint
probability distribution when $0 \le \varepsilon \le 1$ and $\sigma$ is a Markov kernel. The integral
is $0$ when the integrand is not integrable.

Source: the noise model of A. Blume, O. J. Board and K. Kawamura, “Noisy talk”, *Theoretical
Economics* 2(4) (2007), 395–440. -/
noncomputable def payoffR (ε : ℝ) (σ : Kernel ℝ ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ p, -(p.1 - ρ p.2) ^ 2 ∂law ε σ

/-- **The sender's ex ante expected payoff, for $0 \le \varepsilon \le 1$ and a Markov kernel
$\sigma$.** It is $\mathbb{E}[-(\theta + b - \rho(m))^2]$, where $\theta$ is the type, $b$ the bias,
$m$ the received message and $\rho(m)$ the action taken after it. For every real $\varepsilon$ and
every kernel $\sigma$ the value is the Bochner integral of $-(\theta + b - \rho(m))^2$ over the
pairs $(\theta, m)$ with respect to the measure of the pairs of a type and a received message, which
is a joint probability distribution when $0 \le \varepsilon \le 1$ and $\sigma$ is a Markov kernel.
The integral is $0$ when the integrand is not integrable.

Source: the noise model of A. Blume, O. J. Board and K. Kawamura, “Noisy talk”, *Theoretical
Economics* 2(4) (2007), 395–440. -/
noncomputable def payoffS (b ε : ℝ) (σ : Kernel ℝ ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ p, -(p.1 + b - ρ p.2) ^ 2 ∂law ε σ

/-- **Equilibria of the uniform–quadratic noise model.** For a bias $b$ and an error probability
$\varepsilon$, let $\sigma$ be a behavior strategy of the sender, that is, a Markov kernel sending
each type to a distribution of messages in $[0, 1]$, and $\rho$ a measurable pure strategy of the
receiver with actions in $[0, 1]$. They form an equilibrium when:

1. for every type $\theta \in [0, 1]$, almost every message $m$ that the type sends maximizes
   $-(\theta + b - \rho(m'))^2$ over the messages $m' \in [0, 1]$;
2. $\rho(m)$ is the receiver's posterior mean of the type after receiving $m$: the integral of
   $\theta - \rho(m)$ over the event that the received message lies in $B$ is $0$ for every
   measurable $B$.

Source: the noise model of A. Blume, O. J. Board and K. Kawamura, “Noisy talk”, *Theoretical
Economics* 2(4) (2007), 395–440. -/
structure IsEquilibrium (b ε : ℝ) (σ : Kernel ℝ ℝ) (ρ : ℝ → ℝ) : Prop where
  isMarkovKernel : IsMarkovKernel σ
  messages : ∀ θ, σ θ (Icc 0 1)ᶜ = 0
  measurable : Measurable ρ
  mem_Icc : ∀ m ∈ Icc (0 : ℝ) 1, ρ m ∈ Icc (0 : ℝ) 1
  sender : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ m ∂σ θ, ∀ m' ∈ Icc (0 : ℝ) 1,
    -(θ + b - ρ m') ^ 2 ≤ -(θ + b - ρ m) ^ 2
  bayes : ∀ B : Set ℝ, MeasurableSet B →
    ∫ p in Prod.snd ⁻¹' B, (p.1 - ρ p.2) ∂law ε σ = 0

/-! ### The joint distribution -/

section Law

variable {ε : ℝ} {σ : Kernel ℝ ℝ}

private theorem law_zero (σ : Kernel ℝ ℝ) : law 0 σ = unif ⊗ₘ σ := by
  simp [law]

private theorem isProbabilityMeasure_law (hε : ε ∈ Icc (0 : ℝ) 1) [IsMarkovKernel σ] :
    IsProbabilityMeasure (law ε σ) := by
  constructor
  rw [law, add_apply, smul_apply, smul_apply, Measure.compProd_apply_univ, ← Set.univ_prod_univ,
    Measure.prod_prod]
  simp only [measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hε.2]) hε.1]
  simp

private theorem ae_unif_mem : ∀ᵐ θ ∂unif, θ ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private theorem ae_compProd_mem (hσ : ∀ θ, σ θ (Icc 0 1)ᶜ = 0) :
    ∀ᵐ p ∂(unif ⊗ₘ σ), p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  refine Measure.ae_compProd_of_ae_ae (measurableSet_Icc.prod measurableSet_Icc) ?_
  filter_upwards [ae_unif_mem] with θ hθ
  have : ∀ᵐ m ∂σ θ, m ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    simpa [Set.compl_def] using hσ θ
  filter_upwards [this] with m hm
  exact ⟨hθ, hm⟩

private theorem ae_prod_mem : ∀ᵐ p ∂unif.prod unif, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [ae_unif_mem] with θ hθ
  filter_upwards [ae_unif_mem] with m hm
  exact ⟨hθ, hm⟩

-- The type and the received message lie in `[0, 1]` almost surely.
private theorem ae_law_mem (hσ : ∀ θ, σ θ (Icc 0 1)ᶜ = 0) :
    ∀ᵐ p ∂law ε σ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [law, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (ae_compProd_mem hσ) _, Measure.ae_smul_measure ae_prod_mem _⟩

-- A measurable function bounded on `[0, 1]²` is integrable for the joint distribution.
private theorem integrable_law (hε : ε ∈ Icc (0 : ℝ) 1) [IsMarkovKernel σ]
    (hσ : ∀ θ, σ θ (Icc 0 1)ᶜ = 0) {f : ℝ × ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |f p| ≤ C) : Integrable f (law ε σ) := by
  have := isProbabilityMeasure_law (σ := σ) hε
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_law_mem (ε := ε) hσ] with p hp
  exact (Real.norm_eq_abs _).le.trans (hC p hp)

end Law

/-! ### The sender's and the receiver's payoffs -/

-- In every equilibrium, `E[U^S] = E[U^R] - b²`.
private theorem payoffS_eq {b ε : ℝ} {σ : Kernel ℝ ℝ} {ρ : ℝ → ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (h : IsEquilibrium b ε σ ρ) : payoffS b ε σ ρ = payoffR ε σ ρ - b ^ 2 := by
  have := h.isMarkovKernel
  have := isProbabilityMeasure_law (σ := σ) hε
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 - ρ p.2 :=
    measurable_fst.sub (h.measurable.comp measurable_snd)
  have hbound : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |p.1 - ρ p.2| ≤ 1 := by
    intro p hp
    have h1 := h.mem_Icc p.2 hp.2
    rw [abs_le]
    constructor <;> linarith [hp.1.1, hp.1.2, h1.1, h1.2]
  have hi : Integrable (fun p : ℝ × ℝ => p.1 - ρ p.2) (law ε σ) :=
    integrable_law hε h.messages hmeas 1 hbound
  have hi2 : Integrable (fun p : ℝ × ℝ => -(p.1 - ρ p.2) ^ 2) (law ε σ) := by
    refine integrable_law hε h.messages (hmeas.pow_const 2).neg 1 fun p hp => ?_
    have := hbound p hp
    rw [abs_neg, abs_pow]
    nlinarith [abs_nonneg (p.1 - ρ p.2)]
  have h0 : ∫ p, (p.1 - ρ p.2) ∂law ε σ = 0 := by
    simpa using h.bayes univ MeasurableSet.univ
  unfold payoffS payoffR
  calc ∫ p, -(p.1 + b - ρ p.2) ^ 2 ∂law ε σ
      = ∫ p, ((-(p.1 - ρ p.2) ^ 2 + (-(2 * b)) * (p.1 - ρ p.2)) + -b ^ 2) ∂law ε σ := by
        congr 1
        funext p
        ring
    _ = (∫ p, -(p.1 - ρ p.2) ^ 2 ∂law ε σ + (-(2 * b)) * ∫ p, (p.1 - ρ p.2) ∂law ε σ) +
          -b ^ 2 := by
        rw [integral_add (f := fun p : ℝ × ℝ => -(p.1 - ρ p.2) ^ 2 + (-(2 * b)) * (p.1 - ρ p.2))
          (g := fun _ : ℝ × ℝ => -b ^ 2) (hi2.add (hi.const_mul _)) (integrable_const _),
          integral_add (f := fun p : ℝ × ℝ => -(p.1 - ρ p.2) ^ 2)
          (g := fun p : ℝ × ℝ => (-(2 * b)) * (p.1 - ρ p.2)) hi2 (hi.const_mul _),
          integral_const_mul,
          integral_const]
        simp
    _ = ∫ p, -(p.1 - ρ p.2) ^ 2 ∂law ε σ - b ^ 2 := by
        rw [h0]
        ring

/-! ### The Crawford–Sobel model -/

section CS

variable {b : ℝ} {σ : Kernel ℝ ℝ} {ρ : ℝ → ℝ}

-- The types are uniform under the joint distribution.
private theorem measure_fst_preimage [IsMarkovKernel σ] {T : Set ℝ} (hT : MeasurableSet T) :
    (unif ⊗ₘ σ) (Prod.fst ⁻¹' T) = unif T := by
  rw [← Measure.fst_apply hT, Measure.fst_compProd]

private theorem setIntegral_fst [IsMarkovKernel σ] {T : Set ℝ} (hT : MeasurableSet T)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ p in Prod.fst ⁻¹' T, g p.1 ∂(unif ⊗ₘ σ) = ∫ θ in T, g θ ∂unif := by
  rw [← integral_indicator (measurable_fst hT), ← integral_indicator hT]
  have e : (Prod.fst ⁻¹' T).indicator (fun p : ℝ × ℝ => g p.1) = fun p => T.indicator g p.1 := by
    funext p
    by_cases hp : p.1 ∈ T <;> simp [hp]
  rw [e]
  calc ∫ p, T.indicator g p.1 ∂(unif ⊗ₘ σ)
      = ∫ y, T.indicator g y ∂((unif ⊗ₘ σ).map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable (hg.indicator hT).aestronglyMeasurable).symm
    _ = ∫ y, T.indicator g y ∂unif := by rw [← Measure.fst, Measure.fst_compProd]

private theorem setIntegral_unif_Ioo {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (g : ℝ → ℝ) : ∫ θ in Ioo l u, g θ ∂unif = ∫ θ in l..u, g θ := by
  rw [intervalIntegral.integral_of_le hlu,
    integral_Ioc_eq_integral_Ioo (μ := (volume : Measure ℝ)) (f := g), unif,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc hl hu))]

-- Almost every type sends a message whose action is closest to `θ + b` among the actions of the
-- messages in `[0, 1]`.
private theorem ae_closest (h : IsEquilibrium b 0 σ ρ) :
    ∀ᵐ p ∂(unif ⊗ₘ σ), p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      ∀ m' ∈ Icc (0 : ℝ) 1, |p.1 + b - ρ p.2| ≤ |p.1 + b - ρ m'| := by
  have := h.isMarkovKernel
  set A := ρ '' Icc (0 : ℝ) 1 with hA
  have hAne : A.Nonempty := ⟨ρ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      |p.1 + b - ρ p.2| ≤ Metric.infDist (p.1 + b) A} := by
    have e : {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
        |p.1 + b - ρ p.2| ≤ Metric.infDist (p.1 + b) A} = Prod.fst ⁻¹' Icc (0 : ℝ) 1 ∩
        (Prod.snd ⁻¹' Icc (0 : ℝ) 1 ∩ {p | |p.1 + b - ρ p.2| ≤ Metric.infDist (p.1 + b) A}) := rfl
    rw [e]
    refine (measurable_fst (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))).inter
      ((measurable_snd (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))).inter ?_)
    exact measurableSet_le
      (continuous_abs.measurable.comp
        ((measurable_fst.add_const b).sub (h.measurable.comp measurable_snd)))
      ((Metric.continuous_infDist_pt A).measurable.comp (measurable_fst.add_const b))
  have hae : ∀ᵐ p ∂(unif ⊗ₘ σ), p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      |p.1 + b - ρ p.2| ≤ Metric.infDist (p.1 + b) A := by
    refine Measure.ae_compProd_of_ae_ae hmeas ?_
    filter_upwards [ae_unif_mem] with θ hθ
    have hm : ∀ᵐ m ∂σ θ, m ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      simpa [Set.compl_def] using h.messages θ
    filter_upwards [hm, h.sender θ hθ] with m hm hs
    refine ⟨hθ, hm, le_of_not_gt fun hlt => ?_⟩
    obtain ⟨y, ⟨m', hm', rfl⟩, hy⟩ := (Metric.infDist_lt_iff hAne).1 hlt
    have h1 := hs m' hm'
    rw [Real.dist_eq] at hy
    have h2 := sq_lt_sq.2 hy
    linarith
  filter_upwards [hae] with p hp
  refine ⟨hp.1, hp.2.1, fun m' hm' => hp.2.2.trans ?_⟩
  rw [← Real.dist_eq]
  exact Metric.infDist_le_dist_of_mem ⟨m', hm', rfl⟩

-- A closest action `α` to `x` with an available action `a'` with `α < a' < α + 2b` lies above
-- `x - b`.
private theorem lt_of_closest {x α a' : ℝ} (h : |x - α| ≤ |x - a'|) (h1 : α < a')
    (h2 : a' < α + 2 * b) : x - b < α := by
  have hsq := sq_le_sq.2 h
  have key : 2 * x ≤ α + a' := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hc)]
  linarith

-- The receiver's action is the posterior mean of the type on every event about the action.
private theorem setIntegral_action (h : IsEquilibrium b 0 σ ρ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    ∫ p in {p : ℝ × ℝ | ρ p.2 ∈ S}, (p.1 - ρ p.2) ∂(unif ⊗ₘ σ) = 0 := by
  have := h.bayes (ρ ⁻¹' S) (h.measurable hS)
  rwa [law_zero] at this

private theorem integrable_cs (h : IsEquilibrium b 0 σ ρ) :
    Integrable (fun p : ℝ × ℝ => ρ p.2 - p.1) (unif ⊗ₘ σ) := by
  have := h.isMarkovKernel
  rw [← law_zero]
  refine integrable_law ⟨le_rfl, zero_le_one⟩ h.messages
    ((h.measurable.comp measurable_snd).sub measurable_fst) 1 fun p hp => ?_
  have h1 := h.mem_Icc p.2 hp.2
  rw [abs_le]
  constructor <;> linarith [hp.1.1, hp.1.2, h1.1, h1.2]

-- Almost surely, no action available to the sender lies strictly between the induced action and
-- the induced action plus `2b`.
private theorem ae_not_gap (h : IsEquilibrium b 0 σ ρ) :
    ∀ᵐ p ∂(unif ⊗ₘ σ), ¬ ∃ m' ∈ Icc (0 : ℝ) 1, ρ p.2 < ρ m' ∧ ρ m' < ρ p.2 + 2 * b := by
  set S : Set ℝ := ⋃ m' ∈ Icc (0 : ℝ) 1, Ioo (ρ m' - 2 * b) (ρ m') with hS
  have hSo : IsOpen S := isOpen_biUnion fun _ _ => isOpen_Ioo
  have hset : ∀ p : ℝ × ℝ, (∃ m' ∈ Icc (0 : ℝ) 1, ρ p.2 < ρ m' ∧ ρ m' < ρ p.2 + 2 * b) ↔
      ρ p.2 ∈ S := by
    intro p
    simp only [hS, mem_iUnion, mem_Ioo, exists_prop]
    constructor
    · rintro ⟨m', hm', h1, h2⟩
      exact ⟨m', hm', by linarith, h1⟩
    · rintro ⟨m', hm', h1, h2⟩
      exact ⟨m', hm', h2, by linarith⟩
  simp_rw [hset]
  set s := {p : ℝ × ℝ | ρ p.2 ∈ S} with hs_def
  have hsm : MeasurableSet s := (h.measurable.comp measurable_snd) hSo.measurableSet
  have hpos : ∀ᵐ p ∂(unif ⊗ₘ σ), p ∈ s → 0 < ρ p.2 - p.1 := by
    filter_upwards [ae_closest h] with p hp hps
    obtain ⟨m', hm', h1, h2⟩ := (hset p).2 hps
    have := lt_of_closest (hp.2.2 m' hm') h1 h2
    linarith
  have hint : ∫ p in s, (ρ p.2 - p.1) ∂(unif ⊗ₘ σ) = 0 := by
    have h0 := setIntegral_action h hSo.measurableSet
    have e : (fun p : ℝ × ℝ => ρ p.2 - p.1) = fun p => -(p.1 - ρ p.2) := by
      funext p
      ring
    rw [e, integral_neg, h0, neg_zero]
  have hnn : 0 ≤ᵐ[(unif ⊗ₘ σ).restrict s] fun p : ℝ × ℝ => ρ p.2 - p.1 :=
    (ae_restrict_iff' hsm).2 (hpos.mono fun p hp hps => (hp hps).le)
  have hsupp : (unif ⊗ₘ σ) ((Function.support fun p : ℝ × ℝ => ρ p.2 - p.1) ∩ s) = 0 := by
    have := setIntegral_pos_iff_support_of_nonneg_ae hnn (integrable_cs h).integrableOn
    rw [hint, lt_self_iff_false, false_iff, not_lt, nonpos_iff_eq_zero] at this
    exact this
  rw [ae_iff]
  simp only [not_not]
  refine le_antisymm ?_ zero_le
  calc (unif ⊗ₘ σ) {p | ρ p.2 ∈ S}
      ≤ (unif ⊗ₘ σ) ((Function.support fun p : ℝ × ℝ => ρ p.2 - p.1) ∩ s ∪
          {p | ¬ (p ∈ s → 0 < ρ p.2 - p.1)}) := by
        refine measure_mono fun p hp => ?_
        by_cases hq : 0 < ρ p.2 - p.1
        · exact Or.inl ⟨hq.ne', hp⟩
        · exact Or.inr fun hh => hq (hh hp)
    _ ≤ (unif ⊗ₘ σ) ((Function.support fun p : ℝ × ℝ => ρ p.2 - p.1) ∩ s) +
          (unif ⊗ₘ σ) {p | ¬ (p ∈ s → 0 < ρ p.2 - p.1)} := measure_union_le _ _
    _ = 0 := by
        rw [hsupp, zero_add]
        exact ae_iff.1 hpos

-- The actions induced with positive probability are finitely many.
private theorem finite_induced (hb : 0 < b) (h : IsEquilibrium b 0 σ ρ) :
    {a | a ∈ ρ '' Icc (0 : ℝ) 1 ∧ ¬ ∃ m' ∈ Icc (0 : ℝ) 1, a < ρ m' ∧ ρ m' < a + 2 * b}.Finite := by
  set D := {a | a ∈ ρ '' Icc (0 : ℝ) 1 ∧ ¬ ∃ m' ∈ Icc (0 : ℝ) 1, a < ρ m' ∧ ρ m' < a + 2 * b}
  have hb2 : 0 < 2 * b := by linarith
  have hsub : ∀ a ∈ D, a ∈ Icc (0 : ℝ) 1 := by
    rintro a ⟨⟨m, hm, rfl⟩, -⟩
    exact h.mem_Icc m hm
  have hinj : Set.InjOn (fun a : ℝ => ⌊a / (2 * b)⌋₊) D := by
    intro a ha a' ha' heq
    simp only at heq
    have h0 := (hsub a ha).1
    have h0' := (hsub a' ha').1
    have hq1 : a / (2 * b) < a' / (2 * b) + 1 := by
      have := Nat.lt_floor_add_one (a / (2 * b))
      rw [heq] at this
      linarith [Nat.floor_le (div_nonneg h0' hb2.le)]
    have hq2 : a' / (2 * b) < a / (2 * b) + 1 := by
      have := Nat.lt_floor_add_one (a' / (2 * b))
      rw [← heq] at this
      linarith [Nat.floor_le (div_nonneg h0 hb2.le)]
    have h1 : a < a' + 2 * b := by
      have := (div_lt_iff₀ hb2).1 hq1
      rwa [add_mul, div_mul_cancel₀ _ hb2.ne', one_mul] at this
    have h2 : a' < a + 2 * b := by
      have := (div_lt_iff₀ hb2).1 hq2
      rwa [add_mul, div_mul_cancel₀ _ hb2.ne', one_mul] at this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨⟨m', hm', hρ⟩, -⟩ := ha'
      exact ha.2 ⟨m', hm', hρ ▸ hlt, hρ ▸ h2⟩
    · obtain ⟨⟨m, hm, hρ⟩, -⟩ := ha
      exact ha'.2 ⟨m, hm, hρ ▸ hgt, hρ ▸ h1⟩
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.finite_Iic ⌊1 / (2 * b)⌋₊).subset ?_
  rintro _ ⟨a, ha, rfl⟩
  exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hsub a ha).2 hb2.le)

/-! ### Partitions -/

-- A closest point `α` to `y` beats `β < α` only from the midpoint on.
private theorem mid_le_of_closest {y α β : ℝ} (h : |y - α| ≤ |y - β|) (hβ : β < α) :
    (α + β) / 2 ≤ y := by
  have hsq := sq_le_sq.2 h
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hβ) (sub_pos.2 hc)]

private theorem le_mid_of_closest {y α β : ℝ} (h : |y - α| ≤ |y - β|) (hβ : α < β) :
    y ≤ (α + β) / 2 := by
  have hsq := sq_le_sq.2 h
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hβ) (sub_pos.2 hc)]

private theorem le_of_lt_succ {x : ℕ → ℝ} {K : ℕ} (hx : ∀ k < K, x k < x (k + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ K) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hx j (by omega)).le

private theorem sum_cube (K : ℕ) (l c : ℝ) :
    ∑ j ∈ Finset.range K, (l + c * j) ^ 3 =
      K * l ^ 3 + 3 * l ^ 2 * c * (K * (K - 1) / 2) +
        3 * l * c ^ 2 * ((K - 1) * K * (2 * K - 1) / 6) + c ^ 3 * (K * (K - 1) / 2) ^ 2 := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

-- A partition of `[0, 1]` into `K` intervals whose lengths grow by `4b` has receiver payoff
-- `-1/(12K²) - b²(K² - 1)/3`.
private theorem partition_payoff {b : ℝ} {K : ℕ} (hK : 1 ≤ K) {x : ℕ → ℝ} (h0 : x 0 = 0)
    (hK1 : x K = 1) (hstep : ∀ k < K, x (k + 1) - x k = x 1 + 4 * b * k) :
    -(∑ j ∈ Finset.range K, (x (j + 1) - x j) ^ 3) / 12 =
      -1 / (12 * K ^ 2) - b ^ 2 * (K ^ 2 - 1) / 3 ∧ (K : ℝ) * x 1 + 2 * b * K * (K - 1) = 1 := by
  have hx : ∀ k ≤ K, x k = k * x 1 + 2 * b * k * (k - 1) := by
    intro k hk
    induction k with
    | zero => simp [h0]
    | succ n ih =>
      have := hstep n (by omega)
      rw [ih (by omega)] at this
      push_cast
      linarith
  have hrel : (K : ℝ) * x 1 + 2 * b * K * (K - 1) = 1 := by
    have := hx K le_rfl
    rw [hK1] at this
    linarith
  refine ⟨?_, hrel⟩
  have hsum : ∑ j ∈ Finset.range K, (x (j + 1) - x j) ^ 3 =
      ∑ j ∈ Finset.range K, (x 1 + 4 * b * j) ^ 3 :=
    Finset.sum_congr rfl fun j hj => by rw [hstep j (Finset.mem_range.1 hj)]
  rw [hsum, sum_cube]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hx1 : x 1 = (1 - 2 * b * K * (K - 1)) / K := by
    field_simp
    linarith
  rw [hx1]
  field_simp
  ring

private theorem integral_sq_mid (l u : ℝ) :
    ∫ θ in l..u, -(θ - (l + u) / 2) ^ 2 = -(u - l) ^ 3 / 12 := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right (fun θ => θ ^ 2),
    integral_pow]
  ring

/-- **For positive bias, every equilibrium of the Crawford–Sobel model gives the receiver
$-1/(12K^2) - b^2(K^2 - 1)/3$ for an integer $K \ge 1$ with $2bK(K - 1) < 1$.**
For a bias $b > 0$ and every equilibrium $(\sigma, \rho)$ without noise ($\varepsilon = 0$), there
is an integer $K \ge 1$ with $2bK(K - 1) < 1$ such that the receiver's payoff is
$-1/(12K^2) - b^2(K^2 - 1)/3$.

Source: in substance, the partition equilibria and this payoff are in V. P. Crawford and J. Sobel,
*Strategic information transmission*, Econometrica 50 (1982). -/
theorem cs_payoff (hb : 0 < b) (h : IsEquilibrium b 0 σ ρ) :
    ∃ K : ℕ, 1 ≤ K ∧ 2 * b * K * (K - 1) < 1 ∧
      payoffR 0 σ ρ = -1 / (12 * K ^ 2) - b ^ 2 * (K ^ 2 - 1) / 3 := by
  classical
  have := h.isMarkovKernel
  set P := unif ⊗ₘ σ with hP
  set D := {a | a ∈ ρ '' Icc (0 : ℝ) 1 ∧ ¬ ∃ m' ∈ Icc (0 : ℝ) 1, a < ρ m' ∧ ρ m' < a + 2 * b}
    with hD
  have hDfin := finite_induced hb h
  set s : Finset ℝ := hDfin.toFinset.filter fun a => 0 < P {p | ρ p.2 = a} with hs
  have hsD : ∀ a ∈ s, a ∈ D := fun a ha => hDfin.mem_toFinset.1 (Finset.mem_filter.1 ha).1
  have hsA : ∀ a ∈ s, ∃ m ∈ Icc (0 : ℝ) 1, ρ m = a := fun a ha => (hsD a ha).1
  have hspos : ∀ a ∈ s, 0 < P {p | ρ p.2 = a} := fun a ha => (Finset.mem_filter.1 ha).2
  -- Almost surely, the induced action is one of the actions induced with positive probability.
  have hae_s : ∀ᵐ p ∂P, ρ p.2 ∈ s := by
    have h1 : ∀ᵐ p ∂P, ∀ a ∈ hDfin.toFinset, ¬ 0 < P {p | ρ p.2 = a} → ρ p.2 ≠ a := by
      rw [Filter.eventually_all_finset]
      intro a _
      by_cases ha : 0 < P {p | ρ p.2 = a}
      · exact Filter.Eventually.of_forall fun p h' => absurd ha h'
      · have h0 : P {p | ρ p.2 = a} = 0 := le_antisymm (not_lt.1 ha) zero_le
        exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun p hp _ => hp
    filter_upwards [ae_closest h, ae_not_gap h, h1] with p hp hgap hne
    have hpD : ρ p.2 ∈ D := ⟨⟨p.2, hp.2.1, rfl⟩, hgap⟩
    refine Finset.mem_filter.2 ⟨hDfin.mem_toFinset.2 hpD, ?_⟩
    by_contra hc
    exact hne _ (hDfin.mem_toFinset.2 hpD) hc rfl
  set K := s.card with hKdef
  have hK : 1 ≤ K := by
    by_contra hK0
    have hs0 : s = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [hs0] at hae_s
    simp only [Finset.notMem_empty, Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hae_s
    exact IsProbabilityMeasure.ne_zero P hae_s
  -- The actions induced with positive probability, in increasing order.
  set e := s.orderEmbOfFin (rfl : s.card = K) with he
  set d : ℕ → ℝ := fun k => if hk : k < K then e ⟨k, hk⟩ else 0 with hd
  have hd_mem : ∀ k < K, d k ∈ s := fun k hk => by
    simp only [hd, hk, dite_true]
    exact s.orderEmbOfFin_mem rfl _
  have hd_lt : ∀ i j, i < j → j < K → d i < d j := fun i j hij hj => by
    simp only [hd, hij.trans hj, hj, dite_true]
    exact e.strictMono (show (⟨i, hij.trans hj⟩ : Fin K) < ⟨j, hj⟩ from hij)
  have hd_inj : ∀ i j, i < K → j < K → d i = d j → i = j := fun i j hi hj hij => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hd_lt i j hlt hj).ne hij
    · exact (hd_lt j i hgt hi).ne hij.symm
  have hd_surj : ∀ a ∈ s, ∃ k < K, d k = a := fun a ha => by
    have : a ∈ Set.range e := by rw [he, s.range_orderEmbOfFin rfl]; exact ha
    obtain ⟨⟨k, hk⟩, rfl⟩ := this
    refine ⟨k, hk, ?_⟩
    change (if h : k < K then e ⟨k, h⟩ else 0) = e ⟨k, hk⟩
    split_ifs with h'
    · rfl
    · exact absurd hk h'
  -- The boundaries of the partition: `0`, the midpoints of consecutive actions minus `b`, and `1`.
  set x : ℕ → ℝ := fun k => if k = 0 then 0 else if k < K then (d (k - 1) + d k) / 2 - b else 1
    with hx
  have hx0 : x 0 = 0 := by simp [hx]
  have hxK : x K = 1 := by simp [hx, show K ≠ 0 by omega]
  have hxmid : ∀ k, 1 ≤ k → k < K → x k = (d (k - 1) + d k) / 2 - b := fun k hk1 hk => by
    simp [hx, show k ≠ 0 by omega, hk]
  -- Almost every type lies in the cell of the action it induces.
  have hstruct : ∀ᵐ p ∂P, p.1 ∈ Icc (0 : ℝ) 1 ∧
      ∃ j < K, ρ p.2 = d j ∧ x j ≤ p.1 ∧ p.1 ≤ x (j + 1) := by
    filter_upwards [ae_closest h, hae_s] with p hp hps
    obtain ⟨j, hj, hdj⟩ := hd_surj _ hps
    refine ⟨hp.1, j, hj, hdj.symm, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hx0]
        exact hp.1.1
      · obtain ⟨m', hm', hρm'⟩ := hsA _ (hd_mem (j - 1) (by omega))
        have hc := hp.2.2 m' hm'
        rw [hρm', ← hdj] at hc
        have := mid_le_of_closest hc (hd_lt (j - 1) j (by omega) hj)
        rw [hxmid j hj0 hj]
        linarith
    · by_cases hj1 : j + 1 < K
      · obtain ⟨m', hm', hρm'⟩ := hsA _ (hd_mem (j + 1) hj1)
        have hc := hp.2.2 m' hm'
        rw [hρm', ← hdj] at hc
        have := le_mid_of_closest hc (hd_lt j (j + 1) (by omega) hj1)
        rw [hxmid (j + 1) (by omega) hj1, Nat.add_sub_cancel]
        linarith
      · have : j + 1 = K := by omega
        rw [this, hxK]
        exact hp.1.2
  -- Each induced action has probability at most the length of its cell, which is so positive.
  have hcellpos : ∀ j < K, max (x j) 0 < min (x (j + 1)) 1 := by
    intro j hj
    have hle : P {p | ρ p.2 = d j} ≤ P (Prod.fst ⁻¹' (Icc (x j) (x (j + 1)) ∩ Icc 0 1)) := by
      refine measure_mono_ae (hstruct.mono fun p hp hpj => ?_)
      obtain ⟨hp1, i, hi, hpi, hl, hu⟩ := hp
      have : i = j := hd_inj i j hi hj (hpi.symm.trans hpj)
      subst this
      exact ⟨⟨hl, hu⟩, hp1⟩
    rw [measure_fst_preimage (measurableSet_Icc.inter measurableSet_Icc), unif,
      Measure.restrict_apply (measurableSet_Icc.inter measurableSet_Icc), inter_assoc,
      inter_self, Icc_inter_Icc, Real.volume_Icc] at hle
    have := (hspos _ (hd_mem j hj)).trans_le hle
    rw [ENNReal.ofReal_pos] at this
    linarith
  have hx_lt : ∀ k < K, x k < x (k + 1) := fun k hk => by
    have := hcellpos k hk
    have h1 := le_max_left (x k) 0
    have h2 := min_le_left (x (k + 1)) 1
    linarith
  have hx_mem : ∀ k ≤ K, x k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨hx0 ▸ le_of_lt_succ hx_lt (Nat.zero_le k) hk, hxK ▸ le_of_lt_succ hx_lt hk le_rfl⟩
  -- The cell of each induced action is, up to a null set, the event that it is induced.
  have hfin_null : P (Prod.fst ⁻¹' (x '' Set.Iic K)) = 0 := by
    have hfin : (x '' Set.Iic K).Finite := (Set.finite_Iic K).image x
    rw [measure_fst_preimage hfin.measurableSet, unif, Measure.restrict_apply hfin.measurableSet]
    exact measure_mono_null inter_subset_left (hfin.measure_zero volume)
  have hcell : ∀ j < K,
      {p : ℝ × ℝ | ρ p.2 = d j} =ᵐ[P] Prod.fst ⁻¹' Ioo (x j) (x (j + 1)) := by
    intro j hj
    rw [Filter.eventuallyEqSet_iff]
    have hnot : ∀ᵐ p ∂P, p ∉ Prod.fst ⁻¹' (x '' Set.Iic K) :=
      measure_eq_zero_iff_ae_notMem.1 hfin_null
    filter_upwards [hstruct, hnot] with p hp hpn
    obtain ⟨-, i, hi, hpi, hl, hu⟩ := hp
    have hne : ∀ k ≤ K, p.1 ≠ x k := fun k hk heq => hpn ⟨k, hk, heq.symm⟩
    constructor
    · intro hpj
      have : i = j := hd_inj i j hi hj (hpi.symm.trans hpj)
      subst this
      exact ⟨lt_of_le_of_ne hl (hne i (by omega)).symm, lt_of_le_of_ne hu (hne (i + 1) (by omega))⟩
    · rintro ⟨hl', hu'⟩
      have : i = j := by
        by_contra hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have := le_of_lt_succ hx_lt (show i + 1 ≤ j by omega) (by omega)
          linarith
        · have := le_of_lt_succ hx_lt (show j + 1 ≤ i by omega) (by omega)
          linarith
      subst this
      exact hpi
  have hmeas_cell : ∀ j, MeasurableSet {p : ℝ × ℝ | ρ p.2 = d j} := fun j =>
    (h.measurable.comp measurable_snd) (measurableSet_singleton (d j))
  -- Integrals over the event that an action is induced are integrals over its cell.
  have hcell_int : ∀ j < K, ∀ g : ℝ → ℝ, Measurable g →
      ∫ p in {p : ℝ × ℝ | ρ p.2 = d j}, g p.1 ∂P = ∫ θ in x j..x (j + 1), g θ := by
    intro j hj g hg
    rw [setIntegral_congr_set (hcell j hj), setIntegral_fst measurableSet_Ioo hg,
      setIntegral_unif_Ioo (hx_mem j (by omega)).1 (hx_lt j hj).le (hx_mem (j + 1) hj).2]
  -- Bayes' rule makes each induced action the midpoint of its cell.
  have hmid : ∀ j < K, d j = (x j + x (j + 1)) / 2 := by
    intro j hj
    have h0 := setIntegral_action h (measurableSet_singleton (d j))
    have e1 : ∫ p in {p : ℝ × ℝ | ρ p.2 ∈ ({d j} : Set ℝ)}, (p.1 - ρ p.2) ∂P =
        ∫ p in {p : ℝ × ℝ | ρ p.2 = d j}, (p.1 - d j) ∂P :=
      setIntegral_congr_fun (hmeas_cell j) fun p hp => by
        have hp' : ρ p.2 = d j := hp
        change p.1 - ρ p.2 = p.1 - d j
        rw [hp']
    rw [e1, hcell_int j hj (fun θ => θ - d j) (measurable_id.sub_const _),
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id,
      intervalIntegral.integral_const, smul_eq_mul] at h0
    have hlt := hx_lt j hj
    have h2 : (x (j + 1) - x j) * ((x j + x (j + 1)) - 2 * d j) = 0 := by
      linear_combination 2 * h0
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  -- The receiver's payoff is the sum over the cells.
  have hbound : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |-(p.1 - ρ p.2) ^ 2| ≤ 1 := by
    intro p hp
    have h1 := h.mem_Icc p.2 hp.2
    have h2 : |p.1 - ρ p.2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2, h1.1, h1.2]
    rw [abs_neg, abs_pow]
    nlinarith [abs_nonneg (p.1 - ρ p.2)]
  have hint : Integrable (fun p : ℝ × ℝ => -(p.1 - ρ p.2) ^ 2) P := by
    rw [hP, ← law_zero]
    exact integrable_law ⟨le_rfl, zero_le_one⟩ h.messages
      ((measurable_fst.sub (h.measurable.comp measurable_snd)).pow_const 2).neg 1 hbound
  have hU : (⋃ j ∈ Finset.range K, {p : ℝ × ℝ | ρ p.2 = d j}) =ᵐ[P] (univ : Set (ℝ × ℝ)) := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae_s] with p hp
    obtain ⟨j, hj, hdj⟩ := hd_surj _ hp
    simp only [mem_iUnion, Finset.mem_range, exists_prop, mem_univ, iff_true]
    exact ⟨j, hj, hdj.symm⟩
  have hpay : payoffR 0 σ ρ =
      ∑ j ∈ Finset.range K, ∫ θ in x j..x (j + 1), -(θ - d j) ^ 2 := by
    rw [payoffR, law_zero, ← hP, ← setIntegral_univ, ← setIntegral_congr_set hU,
      integral_biUnion_finset _ (fun j _ => hmeas_cell j) ?_ fun j _ => hint.integrableOn]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [setIntegral_congr_fun (hmeas_cell j) (g := fun p : ℝ × ℝ => -(p.1 - d j) ^ 2)
        fun p hp => by
          have hp' : ρ p.2 = d j := hp
          change -(p.1 - ρ p.2) ^ 2 = -(p.1 - d j) ^ 2
          rw [hp']]
      exact hcell_int j hj' (fun θ => -(θ - d j) ^ 2)
        ((measurable_id.sub_const _).pow_const 2).neg
    · intro i hi j hj hij
      refine Set.disjoint_left.2 fun p hpi hpj => hij ?_
      exact hd_inj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) (hpi.symm.trans hpj)
  -- Consecutive cells grow by `4b`.
  have harb : ∀ k, 1 ≤ k → k < K → x (k + 1) - x k = x k - x (k - 1) + 4 * b := by
    intro k hk1 hk
    have hxk := hxmid k hk1 hk
    have h1 := hmid (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at h1
    rw [h1, hmid k hk] at hxk
    linarith
  have hstep : ∀ k < K, x (k + 1) - x k = x 1 + 4 * b * k := by
    intro k hk
    induction k with
    | zero => simp [hx0]
    | succ n ih =>
      have h1 := harb (n + 1) (by omega) hk
      rw [show n + 1 - 1 = n by omega, ih (by omega)] at h1
      rw [h1]
      push_cast
      ring
  obtain ⟨hval, hrel⟩ := partition_payoff hK hx0 hxK hstep
  have hx1 : 0 < x 1 := by simpa [hx0] using hx_lt 0 (by omega)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨K, hK, by nlinarith, ?_⟩
  rw [hpay, ← hval, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hmid j (Finset.mem_range.1 hj), integral_sq_mid]
  ring

end CS

/-! ### The front-loading equilibrium of the noise model -/

section Noise

variable {b : ℝ} {N : ℕ} {ε t : ℝ}

-- The length `(1 - t)/(N - 1) - 2b(N - 2)` of the second cell of the front-loading partition.
private noncomputable def len (b : ℝ) (N : ℕ) (t : ℝ) : ℝ := (1 - t) / (N - 1) - 2 * b * (N - 2)

-- The boundary types `θ_0 = 0`, `θ_1 = t`, …, `θ_N = 1` of the front-loading partition, whose
-- cells after the first grow by `4b`.
private noncomputable def bd (b : ℝ) (N : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else t + (i - 1) * len b N t + 2 * b * (i - 1) * (i - 2)

-- The receiver's action after a message of the lowest cell: the posterior mean of the type when
-- the types of `[0, t]` send uniform messages and any message may be an error.
private noncomputable def act1 (ε t : ℝ) : ℝ := ((1 - ε) * t ^ 2 / 2 + ε / 2) / ((1 - ε) * t + ε)

-- The receiver's actions: `act1` after the lowest cell, and the midpoint of the cell `k ≥ 2`.
private noncomputable def act (b : ℝ) (N : ℕ) (ε t : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then act1 ε t else (bd b N t (k - 1) + bd b N t k) / 2

-- The types of the cell `(θ_{k+1}, θ_{k+2}]` send the message `θ_{k+2}`.
private noncomputable def msg (b : ℝ) (N : ℕ) (t : ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N - 1),
    (Ioc (bd b N t (k + 1)) (bd b N t (k + 2))).indicator (fun _ => bd b N t (k + 2)) θ

private theorem measurable_msg : Measurable (msg b N t) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc

-- The front-loading strategy: the types of `[0, t]` send a uniform message, and the types of the
-- other cells the message of their cell.
private noncomputable def sender (b : ℝ) (N : ℕ) (t : ℝ) : Kernel ℝ ℝ :=
  Kernel.piecewise (measurableSet_Iic : MeasurableSet (Iic t)) (Kernel.const ℝ unif)
    (Kernel.deterministic (msg b N t) (measurable_msg (b := b) (N := N) (t := t)))

-- The receiver takes `act1` except after the message `θ_{k+2}` of a cell `k + 2 ≥ 2`.
private noncomputable def receiver (b : ℝ) (N : ℕ) (ε t : ℝ) (m : ℝ) : ℝ :=
  act1 ε t + ∑ k ∈ Finset.range (N - 1), ({bd b N t (k + 2)} : Set ℝ).indicator
    (fun _ => act b N ε t (k + 2) - act1 ε t) m

private theorem measurable_receiver : Measurable (receiver b N ε t) :=
  measurable_const.add
    (Finset.measurable_sum _ fun _ _ => measurable_const.indicator (measurableSet_singleton _))

-- The conditions under which the front-loading profile is an equilibrium.
private structure Valid (b : ℝ) (N : ℕ) (ε t : ℝ) : Prop where
  two_le : 2 ≤ N
  b_pos : 0 < b
  t_pos : 0 < t
  ε_pos : 0 < ε
  ε_lt_one : ε < 1
  len_pos : 0 < len b N t
  indiff : t + b = (act1 ε t + (2 * t + len b N t) / 2) / 2
  act1_lt : act1 ε t < (2 * t + len b N t) / 2

private theorem bd_zero : bd b N t 0 = 0 := by simp [bd]

private theorem bd_succ (i : ℕ) :
    bd b N t (i + 1) = t + i * len b N t + 2 * b * i * (i - 1) := by
  simp only [bd, Nat.add_one_ne_zero, ↓reduceIte]
  push_cast
  ring

private theorem bd_one : bd b N t 1 = t := by simp [bd]

private theorem bd_step (i : ℕ) :
    bd b N t (i + 2) - bd b N t (i + 1) = len b N t + 4 * b * i := by
  change bd b N t (i + 1 + 1) - bd b N t (i + 1) = _
  rw [bd_succ, bd_succ]
  push_cast
  ring

private theorem bd_last (hN : 2 ≤ N) : bd b N t N = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [bd_succ, len]
  have hn : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  push_cast
  rw [show (n : ℝ) + 1 - 1 = n by ring, show (n : ℝ) + 1 - 2 = n - 1 by ring]
  field_simp
  ring

private theorem bd_lt (hv : Valid b N ε t) {i : ℕ} (hi : i < N) :
    bd b N t i < bd b N t (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [bd_zero, bd_one]
    exact hv.t_pos
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := bd_step (b := b) (N := N) (t := t) j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [hv.len_pos, hv.b_pos]

private theorem bd_mono (hv : Valid b N ε t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    bd b N t i ≤ bd b N t j :=
  le_of_lt_succ (x := bd b N t) (K := N) (fun _ hk => bd_lt hv hk) hij hj

private theorem bd_mem (hv : Valid b N ε t) {i : ℕ} (hi : i ≤ N) : bd b N t i ∈ Icc (0 : ℝ) 1 :=
  ⟨bd_zero (b := b) (N := N) (t := t) ▸ bd_mono hv (Nat.zero_le i) hi,
    bd_last (b := b) (t := t) hv.two_le ▸ bd_mono hv hi le_rfl⟩

private theorem bd_strictMono (hv : Valid b N ε t) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    bd b N t i < bd b N t j :=
  (bd_lt hv (by omega : i < N)).trans_le (bd_mono hv hij hj)

private theorem act1_mem (hv : Valid b N ε t) : act1 ε t ∈ Icc (0 : ℝ) 1 := by
  have ht1 : t < 1 := by
    have := bd_strictMono hv (show 1 < N by have := hv.two_le; omega) le_rfl
    rwa [bd_one, bd_last hv.two_le] at this
  have hden : 0 < (1 - ε) * t + ε := by nlinarith [hv.ε_pos, hv.ε_lt_one, hv.t_pos]
  unfold act1
  constructor
  · apply div_nonneg _ hden.le
    nlinarith [hv.ε_pos, hv.ε_lt_one, hv.t_pos]
  · rw [div_le_one hden]
    nlinarith [hv.ε_pos, hv.ε_lt_one, hv.t_pos]

private theorem act_one : act b N ε t 1 = act1 ε t := by simp [act]

private theorem act_add_two (k : ℕ) :
    act b N ε t (k + 2) = (bd b N t (k + 1) + bd b N t (k + 2)) / 2 := by
  simp [act]

-- The actions increase.
private theorem act_lt (hv : Valid b N ε t) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ N) :
    act b N ε t k < act b N ε t (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [act_one, act_add_two, bd_one, bd_succ]
    have := hv.act1_lt
    simp only [Nat.cast_one, sub_self, mul_zero, add_zero, one_mul] at this ⊢
    linarith
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [act_add_two, show i + 1 + 1 + 1 = (i + 1) + 2 by ring, act_add_two]
    have h1 := bd_lt hv (show i + 1 < N by omega)
    have h2 := bd_lt hv (show i + 2 < N by omega)
    linarith

-- Each boundary type plus `b` is the midpoint of the actions of its two cells.
private theorem act_indiff (hv : Valid b N ε t) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ N) :
    bd b N t k + b = (act b N ε t k + act b N ε t (k + 1)) / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [act_one, act_add_two, bd_one, bd_succ]
    have := hv.indiff
    simp only [Nat.cast_one, sub_self, mul_zero, add_zero, one_mul] at this ⊢
    linarith
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [act_add_two, show i + 1 + 1 + 1 = (i + 1) + 2 by ring, act_add_two]
    have h1 := bd_step (b := b) (N := N) (t := t) i
    have h2 := bd_step (b := b) (N := N) (t := t) (i + 1)
    rw [show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring] at h2
    rw [show i + 1 + 1 = i + 2 by ring]
    push_cast at h1 h2
    linarith

private theorem act_mono (hv : Valid b N ε t) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ N) :
    act b N ε t p ≤ act b N ε t q := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hpq ih => exact (ih (by omega)).trans (act_lt hv (by omega) hq).le

private theorem act_mem (hv : Valid b N ε t) {k : ℕ} (hk : k ≤ N) :
    act b N ε t k ∈ Icc (0 : ℝ) 1 := by
  by_cases hk1 : k ≤ 1
  · simp only [act, hk1, ↓reduceIte]
    exact act1_mem hv
  · simp only [act, hk1, ↓reduceIte]
    have h1 := bd_mem hv (show k - 1 ≤ N by omega)
    have h2 := bd_mem hv hk
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

-- With increasing actions, the action `j` is closest to every point between the midpoints of the
-- actions around it.
private theorem closest_act (hv : Valid b N ε t) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) {y : ℝ}
    (hlo : 2 ≤ j → (act b N ε t (j - 1) + act b N ε t j) / 2 ≤ y)
    (hhi : j < N → y ≤ (act b N ε t j + act b N ε t (j + 1)) / 2) {i : ℕ} (hi1 : 1 ≤ i)
    (hiN : i ≤ N) : (y - act b N ε t j) ^ 2 ≤ (y - act b N ε t i) ^ 2 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 := act_mono hv hi1 (show i ≤ j - 1 by omega) (by omega)
    have h2 := act_lt hv (k := j - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hj1] at h2
    have h3 := hlo (by omega)
    nlinarith [mul_nonneg (sub_nonneg.2 (h1.trans h2.le)) (show 0 ≤ 2 * y - act b N ε t i -
      act b N ε t j by linarith)]
  · exact le_rfl
  · have h1 := act_mono hv (show 1 ≤ j + 1 by omega) (show j + 1 ≤ i by omega) hiN
    have h2 := act_lt hv hj1 (by omega)
    have h3 := hhi (by omega)
    nlinarith [mul_nonneg (sub_nonneg.2 (h2.le.trans h1)) (show 0 ≤ act b N ε t i +
      act b N ε t j - 2 * y by linarith)]

-- On the cell `(θ_{k+1}, θ_{k+2}]`, the message is `θ_{k+2}`.
private theorem msg_eq (hv : Valid b N ε t) {k : ℕ} (hk : k < N - 1) {θ : ℝ}
    (hθ : θ ∈ Ioc (bd b N t (k + 1)) (bd b N t (k + 2))) : msg b N t θ = bd b N t (k + 2) := by
  unfold msg
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hθ _
  · intro j hj hjk
    refine Set.indicator_of_notMem (fun hθj => ?_) _
    have hj' := Finset.mem_range.1 hj
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have := bd_mono hv (show j + 2 ≤ k + 1 by omega) (by omega)
      linarith [hθj.2, hθ.1]
    · have := bd_mono hv (show k + 2 ≤ j + 1 by omega) (by omega)
      linarith [hθj.1, hθ.2]
  · intro hk'
    exact absurd (Finset.mem_range.2 hk) hk'

-- Every type of `(t, 1]` lies in a cell `(θ_{k+1}, θ_{k+2}]`.
private theorem exists_cell (hv : Valid b N ε t) {θ : ℝ} (hθ : θ ∈ Ioc t 1) :
    ∃ k < N - 1, θ ∈ Ioc (bd b N t (k + 1)) (bd b N t (k + 2)) := by
  classical
  have hN := hv.two_le
  have hex : ∃ k, θ ≤ bd b N t (k + 2) := ⟨N - 2, by
    rw [show N - 2 + 2 = N by omega, bd_last hN]
    exact hθ.2⟩
  set k := Nat.find hex with hk
  have hkθ : θ ≤ bd b N t (k + 2) := Nat.find_spec hex
  have hlast : θ ≤ bd b N t (N - 2 + 2) := by
    rw [show N - 2 + 2 = N by omega, bd_last hN]
    exact hθ.2
  have hkN : k ≤ N - 2 := Nat.find_min' hex hlast
  refine ⟨k, by omega, ?_, hkθ⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0, bd_one]
    exact hθ.1
  · have := Nat.find_min hex (show k - 1 < k by omega)
    rw [show k - 1 + 2 = k + 1 by omega] at this
    exact lt_of_not_ge this

-- The messages lie in `[0, 1]`.
private theorem msg_mem (hv : Valid b N ε t) (θ : ℝ) : msg b N t θ ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ k < N - 1, θ ∈ Ioc (bd b N t (k + 1)) (bd b N t (k + 2))
  · obtain ⟨k, hk, hθ⟩ := h
    rw [msg_eq hv hk hθ]
    exact bd_mem hv (by omega)
  · push Not at h
    unfold msg
    rw [Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (h k (Finset.mem_range.1 hk)) _]
    exact ⟨le_rfl, zero_le_one⟩

-- After the message `θ_{k+2}` the receiver takes the action of the cell `k + 2`.
private theorem receiver_bd (hv : Valid b N ε t) {k : ℕ} (hk : k < N - 1) :
    receiver b N ε t (bd b N t (k + 2)) = act b N ε t (k + 2) := by
  unfold receiver
  rw [Finset.sum_eq_single k]
  · rw [Set.indicator_of_mem (Set.mem_singleton _)]
    ring
  · intro j hj hjk
    refine Set.indicator_of_notMem (fun h => ?_) _
    rw [Set.mem_singleton_iff] at h
    have hj' := Finset.mem_range.1 hj
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have := bd_strictMono hv (show j + 2 < k + 2 by omega) (by omega)
      linarith
    · have := bd_strictMono hv (show k + 2 < j + 2 by omega) (by omega)
      linarith
  · intro hk'
    exact absurd (Finset.mem_range.2 hk) hk'

private theorem receiver_of_notMem {m : ℝ} (hm : ∀ k < N - 1, m ≠ bd b N t (k + 2)) :
    receiver b N ε t m = act1 ε t := by
  unfold receiver
  rw [Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (hm k (Finset.mem_range.1 hk)) _,
    add_zero]

private theorem receiver_range (hv : Valid b N ε t) (m : ℝ) :
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ receiver b N ε t m = act b N ε t i := by
  by_cases h : ∃ k < N - 1, m = bd b N t (k + 2)
  · obtain ⟨k, hk, rfl⟩ := h
    exact ⟨k + 2, by omega, by omega, receiver_bd hv hk⟩
  · push Not at h
    exact ⟨1, le_rfl, by have := hv.two_le; omega, (receiver_of_notMem h).trans act_one.symm⟩

-- The messages of the cells `k + 2 ≥ 2` form a finite set, of zero uniform probability.
private theorem ae_unif_notMem_bd :
    ∀ᵐ m ∂unif, ∀ k < N - 1, m ≠ bd b N t (k + 2) := by
  set F : Finset ℝ := (Finset.range (N - 1)).image fun k => bd b N t (k + 2) with hF
  have hfin : (F : Set ℝ).Finite := Finset.finite_toSet _
  have h0 : unif (F : Set ℝ) = 0 := by
    rw [unif, Measure.restrict_apply hfin.measurableSet]
    exact measure_mono_null inter_subset_left (hfin.measure_zero volume)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with m hm k hk heq
  exact hm (by
    simp only [hF, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
    exact ⟨k, hk, heq.symm⟩)

private theorem sender_apply (θ : ℝ) :
    sender b N t θ = if θ ≤ t then unif else Measure.dirac (msg b N t θ) := by
  unfold sender
  rw [Kernel.piecewise_apply]
  simp only [mem_Iic, Kernel.const_apply, Kernel.deterministic_apply]

private instance : IsMarkovKernel (sender b N t) := by
  unfold sender
  infer_instance

private theorem sender_messages (hv : Valid b N ε t) (θ : ℝ) :
    sender b N t θ (Icc 0 1)ᶜ = 0 := by
  rw [sender_apply]
  split_ifs
  · rw [unif, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  · rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (show msg b N t θ ∉ (Icc (0 : ℝ) 1)ᶜ from
        fun h => h (msg_mem hv θ))]

private theorem integral_unif_eq (f : ℝ → ℝ) : ∫ θ, f θ ∂unif = ∫ θ in (0 : ℝ)..1, f θ := by
  rw [intervalIntegral.integral_of_le zero_le_one, unif, integral_Icc_eq_integral_Ioc]

private theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) {a c : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) (C : ℝ) (hC : ∀ θ ∈ Icc (0 : ℝ) 1, |f θ| ≤ C) :
    IntervalIntegrable f volume a c := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
  refine Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc]) hf.aestronglyMeasurable
    (M := C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact (Real.norm_eq_abs _).le.trans (hC θ ⟨ha.trans hθ.1.le, hθ.2.trans hc⟩)

-- An integral against the joint distribution of the front-loading profile: the types of `[0, t]`
-- and the errors give uniform messages, and the types of the cell `(θ_{k+1}, θ_{k+2}]` the message
-- `θ_{k+2}`.
private theorem integral_law_sender (hv : Valid b N ε t) {G : ℝ → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G)) (C : ℝ)
    (hC : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m ∈ Icc (0 : ℝ) 1, |G θ m| ≤ C) :
    ∫ p, G p.1 p.2 ∂law ε (sender b N t) =
      (1 - ε) * ((∫ θ in (0 : ℝ)..t, ∫ m, G θ m ∂unif) +
        ∑ k ∈ Finset.range (N - 1),
          ∫ θ in bd b N t (k + 1)..bd b N t (k + 2), G θ (bd b N t (k + 2))) +
      ε * ∫ θ in (0 : ℝ)..1, ∫ m, G θ m ∂unif := by
  have hN := hv.two_le
  have hf : Measurable fun p : ℝ × ℝ => G p.1 p.2 := hG
  have hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖G p.1 p.2‖ ≤ C := fun p hp =>
    (Real.norm_eq_abs _).le.trans (hC p.1 hp.1 p.2 hp.2)
  have hi1 : Integrable (fun p : ℝ × ℝ => G p.1 p.2) (unif ⊗ₘ sender b N t) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      ((ae_compProd_mem (sender_messages hv)).mono fun p hp => hbd p hp)
  have hi2 : Integrable (fun p : ℝ × ℝ => G p.1 p.2) (unif.prod unif) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_prod_mem.mono fun p hp => hbd p hp)
  -- The inner integral on the unit square.
  have hmeasU : Measurable fun θ => ∫ m, G θ m ∂unif :=
    (hG.stronglyMeasurable.integral_prod_right' (ν := unif)).measurable
  have hboundU : ∀ θ ∈ Icc (0 : ℝ) 1, |∫ m, G θ m ∂unif| ≤ C := by
    intro θ hθ
    have := norm_integral_le_of_norm_le_const (μ := unif) (f := fun m => G θ m) (C := C)
      (ae_unif_mem.mono fun m hm => (Real.norm_eq_abs _).le.trans (hC θ hθ m hm))
    simpa using this
  set F : ℝ → ℝ := fun θ => if θ ≤ t then ∫ m, G θ m ∂unif else G θ (msg b N t θ) with hF
  have hmeasF : Measurable F :=
    Measurable.ite measurableSet_Iic hmeasU (hG.comp (measurable_id.prodMk measurable_msg))
  have hboundF : ∀ θ ∈ Icc (0 : ℝ) 1, |F θ| ≤ C := by
    intro θ hθ
    simp only [hF]
    split_ifs
    · exact hboundU θ hθ
    · exact hC θ hθ _ (msg_mem hv θ)
  have ht1 : t ≤ 1 := by
    have := bd_mono hv (show 1 ≤ N by omega) le_rfl
    rwa [bd_one, bd_last hN] at this
  rw [law, integral_add_measure (hi1.smul_measure ENNReal.ofReal_ne_top)
      (hi2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith [hv.ε_lt_one]), ENNReal.toReal_ofReal hv.ε_pos.le,
    smul_eq_mul, smul_eq_mul]
  congr 1
  · congr 1
    rw [Measure.integral_compProd hi1]
    have hinner : ∀ θ, ∫ m, G θ m ∂(sender b N t θ) = F θ := by
      intro θ
      rw [sender_apply]
      simp only [hF]
      split_ifs
      · rfl
      · exact integral_dirac _ _
    simp_rw [hinner]
    rw [integral_unif_eq, ← intervalIntegral.integral_add_adjacent_intervals (b := t)
      (intervalIntegrable_of_bounded hmeasF le_rfl hv.t_pos.le ht1 C hboundF)
      (intervalIntegrable_of_bounded hmeasF hv.t_pos.le ht1 le_rfl C hboundF)]
    congr 1
    · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
      rw [uIoc_of_le hv.t_pos.le] at hθ
      simp only [hF, hθ.2, ↓reduceIte]
    · have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F)
        (a := fun k => bd b N t (k + 1)) (n := N - 1) fun k hk =>
          intervalIntegrable_of_bounded hmeasF (bd_mem hv (by omega)).1
            (bd_mono hv (by omega) (by omega)) (bd_mem hv (by omega)).2 C hboundF
      simp only [zero_add, show N - 1 + 1 = N by omega, bd_one, bd_last hN] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
      rw [uIoc_of_le (bd_mono hv (by omega) (by omega))] at hθ
      have hθt : ¬ θ ≤ t := by
        have := bd_mono hv (show 1 ≤ k + 1 by omega) (show k + 1 ≤ N by omega)
        rw [bd_one] at this
        linarith [hθ.1]
      simp only [hF, hθt, ↓reduceIte, msg_eq hv hk' hθ]
  · congr 1
    rw [integral_prod _ hi2, integral_unif_eq]

private theorem receiver_mem (hv : Valid b N ε t) (m : ℝ) :
    receiver b N ε t m ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨i, -, hiN, hi⟩ := receiver_range hv m
  rw [hi]
  exact act_mem hv hiN

private theorem integral_neg_sq (l u a : ℝ) :
    ∫ θ in l..u, -(θ - a) ^ 2 = -((u - a) ^ 3 - (l - a) ^ 3) / 3 := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right (fun θ => θ ^ 2),
    integral_pow]
  ring

private theorem integral_sub_const (l u a : ℝ) :
    ∫ θ in l..u, (θ - a) = (u ^ 2 - l ^ 2) / 2 - (u - l) * a := by
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]

-- The front-loading profile is an equilibrium of the noise model.
private theorem isEquilibrium_construction (hv : Valid b N ε t) :
    IsEquilibrium b ε (sender b N t) (receiver b N ε t) where
  isMarkovKernel := inferInstance
  messages := sender_messages hv
  measurable := measurable_receiver
  mem_Icc m _ := receiver_mem hv m
  sender θ hθ := by
    have hN := hv.two_le
    have key : ∀ j, 1 ≤ j → j ≤ N →
        (2 ≤ j → (act b N ε t (j - 1) + act b N ε t j) / 2 ≤ θ + b) →
        (j < N → θ + b ≤ (act b N ε t j + act b N ε t (j + 1)) / 2) →
        ∀ m, receiver b N ε t m = act b N ε t j → ∀ m' ∈ Icc (0 : ℝ) 1,
          -(θ + b - receiver b N ε t m') ^ 2 ≤ -(θ + b - receiver b N ε t m) ^ 2 := by
      intro j hj1 hjN hlo hhi m hm m' _
      obtain ⟨i, hi1, hiN, hi⟩ := receiver_range hv m'
      rw [hm, hi]
      have := closest_act hv hj1 hjN hlo hhi hi1 hiN
      linarith
    rw [sender_apply]
    split_ifs with hθt
    · filter_upwards [ae_unif_notMem_bd] with m hm
      refine key 1 le_rfl (by omega) (fun h => absurd h (by norm_num)) (fun _ => ?_) m
        ((receiver_of_notMem hm).trans act_one.symm)
      have := act_indiff hv (k := 1) le_rfl (by omega)
      rw [bd_one] at this
      linarith
    · obtain ⟨k, hk, hθk⟩ := exists_cell hv ⟨lt_of_not_ge hθt, hθ.2⟩
      rw [ae_dirac_eq, Filter.eventually_pure, msg_eq hv hk hθk]
      refine key (k + 2) (by omega) (by omega) (fun _ => ?_) (fun _ => ?_) _ (receiver_bd hv hk)
      · have := act_indiff hv (k := k + 1) (by omega) (by omega)
        rw [show k + 2 - 1 = k + 1 by omega]
        linarith [hθk.1]
      · have := act_indiff hv (k := k + 2) (by omega) (by omega)
        linarith [hθk.2]
  bayes B hB := by
    set G : ℝ → ℝ → ℝ := fun θ m => B.indicator (fun m => θ - receiver b N ε t m) m with hG
    have e : (Prod.snd ⁻¹' B).indicator (fun p : ℝ × ℝ => p.1 - receiver b N ε t p.2) =
        fun p => G p.1 p.2 := by
      funext p
      by_cases hp : p.2 ∈ B <;> simp [hG, hp]
    have hGm : Measurable (Function.uncurry G) := by
      have : Function.uncurry G = fun p : ℝ × ℝ => G p.1 p.2 := rfl
      rw [this, ← e]
      exact (measurable_fst.sub (measurable_receiver.comp measurable_snd)).indicator
        (measurable_snd hB)
    have hGb : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m ∈ Icc (0 : ℝ) 1, |G θ m| ≤ 1 := by
      intro θ hθ m _
      have hr := receiver_mem hv m
      by_cases hm : m ∈ B
      · simp only [hG, Set.indicator_of_mem hm]
        rw [abs_le]
        constructor <;> linarith [hθ.1, hθ.2, hr.1, hr.2]
      · simp [hG, hm]
    rw [← integral_indicator (measurable_snd hB), e, integral_law_sender hv hGm 1 hGb]
    have hinner : ∀ θ, ∫ m, G θ m ∂unif = unif.real B * (θ - act1 ε t) := by
      intro θ
      simp only [hG]
      rw [integral_indicator hB, setIntegral_congr_ae hB
        (ae_unif_notMem_bd.mono fun m hm _ => by rw [receiver_of_notMem hm]), setIntegral_const,
        smul_eq_mul]
    simp_rw [hinner]
    have hcell : ∀ k ∈ Finset.range (N - 1),
        ∫ θ in bd b N t (k + 1)..bd b N t (k + 2), G θ (bd b N t (k + 2)) = 0 := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      simp only [hG]
      by_cases hmem : bd b N t (k + 2) ∈ B
      · simp only [Set.indicator_of_mem hmem, receiver_bd hv hk', act_add_two]
        rw [integral_sub_const]
        ring
      · simp only [Set.indicator_of_notMem hmem, intervalIntegral.integral_zero]
    rw [Finset.sum_eq_zero hcell, add_zero, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sub_const, integral_sub_const]
    have hden : (1 - ε) * t + ε ≠ 0 := by
      have := hv.t_pos
      have := hv.ε_pos
      have := hv.ε_lt_one
      nlinarith
    unfold act1
    field_simp
    ring

-- The receiver's payoff in the front-loading equilibrium.
private theorem payoffR_construction (hv : Valid b N ε t) :
    payoffR ε (sender b N t) (receiver b N ε t) =
      (1 - ε) * (-((t - act1 ε t) ^ 3 - (0 - act1 ε t) ^ 3) / 3 +
        ∑ k ∈ Finset.range (N - 1), -(bd b N t (k + 2) - bd b N t (k + 1)) ^ 3 / 12) +
      ε * (-((1 - act1 ε t) ^ 3 - (0 - act1 ε t) ^ 3) / 3) := by
  set G : ℝ → ℝ → ℝ := fun θ m => -(θ - receiver b N ε t m) ^ 2 with hG
  have hGm : Measurable (Function.uncurry G) :=
    ((measurable_fst.sub (measurable_receiver.comp measurable_snd)).pow_const 2).neg
  have hGb : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m ∈ Icc (0 : ℝ) 1, |G θ m| ≤ 1 := by
    intro θ hθ m _
    have hr := receiver_mem hv m
    have h2 : |θ - receiver b N ε t m| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hθ.1, hθ.2, hr.1, hr.2]
    simp only [hG, abs_neg, abs_pow]
    nlinarith [abs_nonneg (θ - receiver b N ε t m)]
  rw [payoffR, integral_law_sender hv hGm 1 hGb]
  have hinner : ∀ θ, ∫ m, G θ m ∂unif = -(θ - act1 ε t) ^ 2 := by
    intro θ
    simp only [hG]
    rw [integral_congr_ae (ae_unif_notMem_bd.mono fun m hm => by
      rw [receiver_of_notMem hm]), integral_const]
    simp
  simp_rw [hinner]
  have hsum : ∑ k ∈ Finset.range (N - 1),
      ∫ θ in bd b N t (k + 1)..bd b N t (k + 2), G θ (bd b N t (k + 2)) =
      ∑ k ∈ Finset.range (N - 1), -(bd b N t (k + 2) - bd b N t (k + 1)) ^ 3 / 12 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hG, receiver_bd hv (Finset.mem_range.1 hk), act_add_two]
    exact integral_sq_mid _ _
  rw [integral_neg_sq, integral_neg_sq, hsum]

-- The noise level `ε` of the `N`-step front-loading equilibrium with first boundary `t`.
private noncomputable def epsOf (b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  t * (-1 - 2 * b * N + 2 * b * N ^ 2 + N * t) / (N * (1 - t) * (1 + 2 * b - 2 * b * N - t))

-- The receiver's payoff in that equilibrium.
private noncomputable def noiseValue (b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  -(4 * b ^ 2 * (N - 2) * (N - 1) ^ 2 * N + 4 * b * (N - 1) ^ 2 * (2 * N - 1) * t +
    ((2 * N - 1) * t - 1) ^ 2) / (12 * (N - 1) ^ 2)

private theorem act1_epsOf (hN : 2 ≤ N) (ht1 : t < 1) (hd : 1 + 2 * b - 2 * b * N - t ≠ 0)
    (hW : (1 - epsOf b N t) * t + epsOf b N t ≠ 0) :
    act1 (epsOf b N t) t = 2 * (t + b) - (2 * t + len b N t) / 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := by linarith
  have hn1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have ht1' : 1 - t ≠ 0 := by linarith
  rw [act1, div_eq_iff hW, epsOf, len]
  field_simp
  ring

-- Conditions on `t` under which the front-loading profile with noise `epsOf b N t` is valid.
private theorem valid_of (hN : 2 ≤ N) (hb : 0 < b) (ht : 0 < t) (ht1 : t < 1)
    (hd : 0 < 1 + 2 * b - 2 * b * N - t) (hε : 0 < epsOf b N t) (hε1 : epsOf b N t < 1)
    (hL : 2 * b < len b N t) : Valid b N (epsOf b N t) t := by
  have hW : (1 - epsOf b N t) * t + epsOf b N t ≠ 0 := by nlinarith
  have ha := act1_epsOf hN ht1 hd.ne' hW
  exact ⟨hN, hb, ht, hε, hε1, by linarith, by rw [ha]; ring, by rw [ha]; linarith⟩

-- The receiver's payoff in the front-loading equilibrium is `noiseValue b N t`.
private theorem payoffR_epsOf (hN : 2 ≤ N) (hb : 0 < b) (ht : 0 < t) (ht1 : t < 1)
    (hd : 0 < 1 + 2 * b - 2 * b * N - t) (hε : 0 < epsOf b N t) (hε1 : epsOf b N t < 1)
    (hL : 2 * b < len b N t) :
    payoffR (epsOf b N t) (sender b N t) (receiver b N (epsOf b N t) t) = noiseValue b N t := by
  have hv := valid_of hN hb ht ht1 hd hε hε1 hL
  have hW : (1 - epsOf b N t) * t + epsOf b N t ≠ 0 := by nlinarith
  have ha := act1_epsOf hN ht1 hd.ne' hW
  have hsum : ∑ k ∈ Finset.range (N - 1), -(bd b N t (k + 2) - bd b N t (k + 1)) ^ 3 / 12 =
      -(∑ k ∈ Finset.range (N - 1), (len b N t + 4 * b * k) ^ 3) / 12 := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bd_step]
    ring
  rw [payoffR_construction hv, hsum, sum_cube, ha]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := by linarith
  have hn1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have ht1' : 1 - t ≠ 0 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, epsOf, len, noiseValue]
  field_simp
  ring

/-! ### Comparing the payoffs -/

-- The receiver's payoff in the `K`-step partition equilibrium of the Crawford–Sobel model.
private noncomputable def csValue (b : ℝ) (K : ℕ) : ℝ :=
  -1 / (12 * K ^ 2) - b ^ 2 * (K ^ 2 - 1) / 3

-- More steps are better as long as the partition exists.
private theorem csValue_mono (hb : 0 < b) {K K' : ℕ} (hK : 1 ≤ K) (hKK' : K ≤ K')
    (hK' : 2 * b * K' * (K' - 1) < 1) : csValue b K ≤ csValue b K' := by
  rcases eq_or_lt_of_le hKK' with rfl | hlt
  · exact le_rfl
  · have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hlt' : (K : ℝ) + 1 ≤ K' := by exact_mod_cast hlt
    have hKpos : (0 : ℝ) < K := by linarith
    have hK'pos : (0 : ℝ) < K' := by linarith
    have h2 : 2 * b * K * K' < 1 := by nlinarith
    have hpos : 0 < 2 * b * K * K' := by positivity
    have key : csValue b K' - csValue b K =
        ((K' : ℝ) ^ 2 - K ^ 2) * (1 - (2 * b * K * K') ^ 2) / (12 * K ^ 2 * K' ^ 2) := by
      unfold csValue
      field_simp
      ring
    have : 0 ≤ ((K' : ℝ) ^ 2 - K ^ 2) * (1 - (2 * b * K * K') ^ 2) / (12 * K ^ 2 * K' ^ 2) := by
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by nlinarith)
      nlinarith
    linarith

-- The analytic core: near the first boundary `t₀` of a Crawford–Sobel partition, noise levels
-- `epsOf b N t` sweep out an interval `(0, ε₀)`, and their front-loading equilibria beat the best
-- Crawford–Sobel payoff `csValue b K⋆` while `t < r`.
private theorem exists_noise_of (hN : 2 ≤ N) {t₀ r : ℝ} {Kstar : ℕ}
    (h0 : 0 ≤ t₀) (hr : t₀ < r) (hnum : 0 ≤ -1 - 2 * b * N + 2 * b * N ^ 2 + N * t₀)
    (hd0 : 0 < 1 + 2 * b - 2 * b * N - t₀) (h10 : t₀ < 1) (hL0 : 2 * b < len b N t₀)
    (heps0 : epsOf b N t₀ = 0)
    (hgain : ∀ t, t₀ < t → t < r → csValue b Kstar < noiseValue b N t)
    (hstar : ∀ K : ℕ, 1 ≤ K → 2 * b * K * (K - 1) < 1 → csValue b K ≤ csValue b Kstar) :
    ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∃ t, epsOf b N t = ε ∧ 0 < t ∧ t < 1 ∧
      0 < 1 + 2 * b - 2 * b * N - t ∧ 0 < epsOf b N t ∧ epsOf b N t < 1 ∧ 2 * b < len b N t ∧
      ∀ K : ℕ, 1 ≤ K → 2 * b * K * (K - 1) < 1 → csValue b K < noiseValue b N t := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hden : ∀ t, 0 < 1 + 2 * b - 2 * b * N - t → t < 1 →
      N * (1 - t) * (1 + 2 * b - 2 * b * N - t) ≠ 0 := fun t h1 h2 => by
    have : 0 < 1 - t := by linarith
    positivity
  have hcontAt : ∀ t, 0 < 1 + 2 * b - 2 * b * N - t → t < 1 → ContinuousAt (epsOf b N) t := by
    intro t h1 h2
    have e : epsOf b N = fun t => (t * (-1 - 2 * b * N + 2 * b * N ^ 2 + N * t)) /
        (N * (1 - t) * (1 + 2 * b - 2 * b * N - t)) := rfl
    rw [e]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (hden t h1 h2)
  have hlen : Continuous (len b N) := by
    unfold len
    fun_prop
  have hev : ∀ᶠ t in 𝓝 t₀, 0 < 1 + 2 * b - 2 * b * N - t ∧ t < 1 ∧ 2 * b < len b N t ∧
      epsOf b N t < 1 ∧ t < r := by
    refine (ContinuousAt.eventually_lt (f := fun _ => (0 : ℝ)) continuousAt_const (by fun_prop)
      hd0).and ?_
    refine (ContinuousAt.eventually_lt continuousAt_id continuousAt_const h10).and ?_
    refine (ContinuousAt.eventually_lt continuousAt_const hlen.continuousAt hL0).and ?_
    refine (ContinuousAt.eventually_lt (hcontAt t₀ hd0 h10) continuousAt_const
      (by rw [heps0]; norm_num)).and ?_
    exact ContinuousAt.eventually_lt continuousAt_id continuousAt_const hr
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t₁ := t₀ + δ / 2 with ht₁
  have hgood : ∀ t, t₀ ≤ t → t ≤ t₁ → 0 < 1 + 2 * b - 2 * b * N - t ∧ t < 1 ∧
      2 * b < len b N t ∧ epsOf b N t < 1 ∧ t < r := by
    intro t h1 h2
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hεpos : ∀ t, t₀ < t → t ≤ t₁ → 0 < epsOf b N t := by
    intro t h1 h2
    obtain ⟨hd, ht1, -, -, -⟩ := hgood t h1.le h2
    unfold epsOf
    apply div_pos
    · apply mul_pos (by linarith)
      nlinarith [mul_pos hNpos (sub_pos.2 h1)]
    · have : 0 < 1 - t := by linarith
      positivity
  refine ⟨epsOf b N t₁, hεpos t₁ (by linarith) le_rfl,
    (hgood t₁ (by linarith) le_rfl).2.2.2.1.le, fun ε hε => ?_⟩
  have hcont : ContinuousOn (epsOf b N) (Icc t₀ t₁) := fun t ht =>
    (hcontAt t (hgood t ht.1 ht.2).1 (hgood t ht.1 ht.2).2.1).continuousWithinAt
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by linarith : t₀ ≤ t₁) hcont
    (show ε ∈ Icc (epsOf b N t₀) (epsOf b N t₁) by rw [heps0]; exact ⟨hε.1.le, hε.2.le⟩)
  have ht₀t : t₀ < t := lt_of_le_of_ne ht.1 fun h => by
    rw [← h, heps0] at hte
    exact hε.1.ne hte
  obtain ⟨hd, ht1, hL, hε1, htr⟩ := hgood t ht.1 ht.2
  exact ⟨t, hte, by linarith, ht1, hd, hεpos t ht₀t ht.2, hε1, hL,
    fun K hK hKb => (hstar K hK hKb).trans_lt (hgain t ht₀t htr)⟩

-- The number of steps: the `N ≥ 2` with `1/(2N²) < b < 1/(2(N - 1)²)`.
private theorem exists_N (hb : 0 < b) (hb2 : b < 1 / 2)
    (hbN : ∀ N : ℕ, 1 < N → b ≠ 1 / (2 * N ^ 2)) :
    ∃ N : ℕ, 2 ≤ N ∧ 1 < 2 * b * (N : ℝ) ^ 2 ∧ 2 * b * ((N : ℝ) - 1) ^ 2 < 1 := by
  classical
  have hex : ∃ n : ℕ, 1 < 2 * b * ((n : ℝ) + 2) ^ 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * b))
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  set n := Nat.find hex with hn
  have hspec : 1 < 2 * b * ((n : ℝ) + 2) ^ 2 := Nat.find_spec hex
  refine ⟨n + 2, by omega, by push_cast; exact hspec, ?_⟩
  push_cast
  rw [show (n : ℝ) + 2 - 1 = n + 1 by ring]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]
    norm_num
    linarith
  · have hmin := Nat.find_min hex (show n - 1 < n by omega)
    push Not at hmin
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, show (n : ℝ) - 1 + 2 = n + 1 by ring] at hmin
    have hne := hbN (n + 1) (by omega)
    push_cast at hne
    rcases lt_or_eq_of_le hmin with hlt | heq
    · exact hlt
    · exfalso
      apply hne
      have hpos' : (0 : ℝ) < 2 * ((n : ℝ) + 1) ^ 2 := by positivity
      field_simp
      linarith

private theorem exists_noise (hb : 0 < b) (hb2 : b < 1 / 2)
    (hbN : ∀ N : ℕ, 1 < N → b ≠ 1 / (2 * N ^ 2)) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∃ t, epsOf b N t = ε ∧ 0 < t ∧
      t < 1 ∧
      0 < 1 + 2 * b - 2 * b * N - t ∧ 0 < epsOf b N t ∧ epsOf b N t < 1 ∧ 2 * b < len b N t ∧
      ∀ K : ℕ, 1 ≤ K → 2 * b * K * (K - 1) < 1 → csValue b K < noiseValue b N t := by
  obtain ⟨N, hN, hB, hA⟩ := exists_N hb hb2 hbN
  refine ⟨N, hN, ?_⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hN2 : (0 : ℝ) < 2 * N - 1 := by linarith
  have hlen : ∀ t, len b N t = (1 - t) / (N - 1) - 2 * b * (N - 2) := fun t => rfl
  by_cases hcase : 1 ≤ 2 * b * N * (N - 1)
  · -- The best Crawford–Sobel partition has `N - 1` steps.
    have hstarK : ∀ K : ℕ, 1 ≤ K → 2 * b * K * (K - 1) < 1 → K ≤ N - 1 := by
      intro K hK hKb
      by_contra hc
      have hKN : (N : ℝ) ≤ K := by exact_mod_cast (show N ≤ K by omega)
      have hprod : (N : ℝ) * (N - 1) ≤ K * (K - 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ 2 * b)]
    have hfeas : 2 * b * ((N - 1 : ℕ) : ℝ) * (((N - 1 : ℕ) : ℝ) - 1) < 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      nlinarith
    refine exists_noise_of hN (t₀ := 0) (r := (2 - 4 * b * (N - 1) ^ 2) / (2 * N - 1))
      (Kstar := N - 1) le_rfl (div_pos (by linarith) hN2) (by nlinarith) (by nlinarith)
      zero_lt_one ?_ (by simp [epsOf]) ?_ ?_
    · rw [hlen, sub_zero, lt_sub_iff_add_lt, lt_div_iff₀ hN1]
      nlinarith
    · intro t ht htr
      rw [lt_div_iff₀ hN2] at htr
      have key : noiseValue b N t - csValue b (N - 1) =
          (2 * N - 1) * t * (2 - 4 * b * (N - 1) ^ 2 - (2 * N - 1) * t) / (12 * (N - 1) ^ 2) := by
        rw [noiseValue, csValue, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        field_simp
        ring
      have : 0 < (2 * N - 1) * t * (2 - 4 * b * (N - 1) ^ 2 - (2 * N - 1) * t) /
          (12 * ((N : ℝ) - 1) ^ 2) := by
        apply div_pos _ (by positivity)
        apply mul_pos (mul_pos hN2 ht)
        linarith
      linarith
    · intro K hK hKb
      exact csValue_mono hb hK (hstarK K hK hKb) hfeas
  · -- The best Crawford–Sobel partition has `N` steps.
    push Not at hcase
    have hstarK : ∀ K : ℕ, 1 ≤ K → 2 * b * K * (K - 1) < 1 → K ≤ N := by
      intro K hK hKb
      by_contra hc
      have hKN : (N : ℝ) + 1 ≤ K := by exact_mod_cast (show N + 1 ≤ K by omega)
      have hprod : (N : ℝ) ^ 2 ≤ K * (K - 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ 2 * b)]
    have hfeas : 2 * b * (N : ℝ) * ((N : ℝ) - 1) < 1 := hcase
    set t₀ := (1 - 2 * b * N * (N - 1)) / N with ht₀
    have ht₀pos : 0 < t₀ := div_pos (by linarith) hNpos
    have hnum0 : -1 - 2 * b * N + 2 * b * N ^ 2 + N * t₀ = 0 := by
      rw [ht₀]
      field_simp
      ring
    refine exists_noise_of hN (t₀ := t₀) (r := (1 + 2 * b * N * (N - 1)) / (N * (2 * N - 1)))
      (Kstar := N) ht₀pos.le ?_ hnum0.ge ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ht₀, div_lt_div_iff₀ hNpos (by positivity)]
      nlinarith
    · rw [ht₀]
      have : 1 + 2 * b - 2 * b * N - (1 - 2 * b * N * (N - 1)) / N = (N - 1) / N := by
        field_simp
        ring
      rw [this]
      exact div_pos hN1 hNpos
    · rw [ht₀, div_lt_one hNpos]
      nlinarith
    · rw [hlen, ht₀]
      have : (1 - (1 - 2 * b * N * (N - 1)) / N) / (N - 1) - 2 * b * (N - 2) - 2 * b =
          1 / N - 2 * b * (N - 2) := by
        field_simp
        ring
      have h2 : 2 * b * N * (N - 2) < 1 := by nlinarith
      have h3 : 2 * b * (N - 2) < 1 / N := by
        rw [lt_div_iff₀ hNpos]
        linarith
      linarith
    · simp [epsOf, hnum0]
    · intro t ht htr
      have htr' : (2 * N - 1) * t < (1 + 2 * b * N * (N - 1)) / N := by
        rw [lt_div_iff₀ (by positivity)] at htr
        rw [lt_div_iff₀ hNpos]
        linarith
      have key : noiseValue b N t - csValue b N = (2 * N - 1) * (t - t₀) *
          ((1 + 2 * b * N * (N - 1)) / N - (2 * N - 1) * t) / (12 * (N - 1) ^ 2) := by
        rw [noiseValue, csValue, ht₀]
        field_simp
        ring
      have : 0 < (2 * N - 1) * (t - t₀) * ((1 + 2 * b * N * (N - 1)) / N - (2 * N - 1) * t) /
          (12 * ((N : ℝ) - 1) ^ 2) := by
        apply div_pos _ (by positivity)
        apply mul_pos (mul_pos hN2 (by linarith))
        linarith
      linarith
    · intro K hK hKb
      exact csValue_mono hb hK (hstarK K hK hKb) hfeas

end Noise

/-- **Noisy cheap talk can improve both payoffs under almost-sure sender optimality.** A sender
privately observes her type $\theta$, uniform on $[0, 1]$, and sends a message in $[0, 1]$; a
receiver then takes an action $a$. The sender's payoff is $-(\theta + b - a)^2$ and the receiver's
$-(\theta - a)^2$, with bias $b > 0$. In the noise model with error probability $\varepsilon$, the
receiver observes the sent message with probability $1 - \varepsilon$ and otherwise an independent
uniform draw from $[0, 1]$; for $\varepsilon = 0$ this is the Crawford–Sobel model. An equilibrium
is a behavior strategy of the sender, a Markov kernel from types to messages in $[0, 1]$, and a
measurable pure strategy $\rho$ of the receiver with actions in $[0, 1]$, such that almost every
message a type sends maximizes $-(\theta + b - \rho(m'))^2$ over the messages $m'$ in $[0, 1]$,
and $\rho$ is the receiver's posterior mean of the type: the integral of $\theta - \rho(m)$ over
the event that the received message $m$ lies in $B$ is zero for every measurable $B$. Payoffs are
ex ante expected payoffs.

1. In every equilibrium of the noise model with $\varepsilon \in (0, 1)$, and of the
   Crawford–Sobel model, the sender's expected payoff is the receiver's minus $b^2$.
2. If $b < 1/2$ and $b \ne 1/(2N^2)$ for every integer $N > 1$, there is
   $\bar\varepsilon \in (0, 1]$ such that for every $\varepsilon \in (0, \bar\varepsilon)$ the
   noise model has an equilibrium in which the expected payoffs of both players are higher than
   in every equilibrium of the Crawford–Sobel model.

The sender's strategy is measurable in the type, as the joint distribution of the type and the
message requires. Bayes' rule is the integral identity, which also covers strategies whose
messages have atoms; it determines the receiver's action up to a null set of messages, and
actions in $[0, 1]$ stand for beliefs about the types. The sender's optimality is required of
almost every message she sends rather than of every message in the support.

Source: A. Blume, O. J. Board and K. Kawamura, “Noisy talk”, *Theoretical Economics* 2(4) (2007),
395–440, Definition 1, Sections 3–4 and Proposition 9 (Appendix proof). -/
theorem noisyTalk_paretoSuperior {b : ℝ} (hb : 0 < b) :
    (∀ ε ∈ Ico (0 : ℝ) 1, ∀ σ ρ, IsEquilibrium b ε σ ρ →
      payoffS b ε σ ρ = payoffR ε σ ρ - b ^ 2) ∧
    (b < 1 / 2 → (∀ N : ℕ, 1 < N → b ≠ 1 / (2 * N ^ 2)) →
      ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ σ ρ, IsEquilibrium b ε σ ρ ∧
        ∀ σ' ρ', IsEquilibrium b 0 σ' ρ' →
          payoffR 0 σ' ρ' < payoffR ε σ ρ ∧ payoffS b 0 σ' ρ' < payoffS b ε σ ρ) := by
  refine ⟨fun ε hε σ ρ h => payoffS_eq ⟨hε.1, hε.2.le⟩ h, fun hb2 hbN => ?_⟩
  obtain ⟨N, hN, ε₀, hε₀, hε₀1, hgood⟩ := exists_noise hb hb2 hbN
  refine ⟨ε₀, hε₀, hε₀1, fun ε hε => ?_⟩
  obtain ⟨t, rfl, ht, ht1, hd, hεp, hε1, hL, hcmp⟩ := hgood ε hε
  have hv := valid_of hN hb ht ht1 hd hεp hε1 hL
  have heq := isEquilibrium_construction hv
  refine ⟨sender b N t, receiver b N (epsOf b N t) t, heq, fun σ' ρ' h' => ?_⟩
  obtain ⟨K, hK, hKb, hpay⟩ := cs_payoff hb h'
  have hR : payoffR 0 σ' ρ' <
      payoffR (epsOf b N t) (sender b N t) (receiver b N (epsOf b N t) t) := by
    rw [hpay, payoffR_epsOf hN hb ht ht1 hd hεp hε1 hL]
    exact hcmp K hK hKb
  refine ⟨hR, ?_⟩
  rw [payoffS_eq ⟨le_rfl, zero_le_one⟩ h', payoffS_eq ⟨hεp.le, hε1.le⟩ heq]
  linarith

end Domains.Economics.NoisyCheapTalk
