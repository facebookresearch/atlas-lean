/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
import MathlibExt.Probability.MartingaleOrthogonality
import Mathlib.Probability.Martingale.Centering

/-!
# Rewarding each step by the change of the probability of success

A solution of $T$ steps is checked only at the end: the outcome $R$ is $1$ when the final answer is
right. A process reward pays every step instead. Let $G_t = \mathbb{E}[R \mid \mathcal{F}_t]$ be the
conditional expectation of the outcome given what is known after $t$ steps, which is the probability
of success given the first $t$ steps when $R$ is $0$ or $1$ and the measure is a probability, and
reward step $t$ by its change $G_{t+1} - G_t$. The score of step $t$ of a policy, the gradient of
the log-probability of that step, is a random vector $S_t$ known after $t + 1$ steps with
$\mathbb{E}[S_t \mid \mathcal{F}_t] = 0$. The statements hold for any filtration, any
square-integrable outcome and any such vectors with values in a real normed space.

## Results

* `sum_increments`: for an integrable outcome known after $T$ steps, the changes add up to $R -
  G_0$, and each has conditional mean $0$, the one-step form of the vanishing of the predictable
  part of a martingale in its Doob decomposition (this second item needs no condition).
* `integral_increment_smul`: for a square-integrable outcome and a square-integrable score known
  after $t + 1$ steps with conditional mean $0$,
  $\mathbb{E}[(G_{t+1} - G_t) S_t] = \mathbb{E}[R S_t] = \mathbb{E}[(R - G_0) S_t]$: the same mean
  gradient as the outcome, with or without the initial baseline.
* `integral_estimated_increment_smul`: with square-integrable estimates $V_0$ of $G_t$, known after
  $t$ steps, and $V_1$ of $G_{t+1}$, the bias is $\mathbb{E}[(V_1 - G_{t+1}) S_t]$, of norm at most
  $B\, \mathbb{E}|V_1 - G_{t+1}|$ when $\|S_t\| \le B$.
* `sum_second_moments`: for a square-integrable outcome known after $T$ steps on a probability
  space, $\sum_t \mathbb{E}[(G_{t+1} - G_t)^2] = \mathbb{E}[(R - G_0)^2]$; if the vectors $S_t$ are
  measurable and $\|S_t\| \le B$ the gains give second moments at most
  $B^2 \mathbb{E}[(R - G_0)^2]$ in total and the outcome minus $G_0$ at most
  $T B^2 \mathbb{E}[(R - G_0)^2]$, with equality in both when $\|S_t\| = B$.

The exact $G_t$ is not known
in practice: the third theorem says that only the error of the estimate after the step creates a
bias. The gains are a potential difference, with the potential $G$ and no discount.

## References

* J. Uesato and others, *Solving math word problems with process- and outcome-based feedback*, 2022,
  arXiv:2211.14275 (not read; unverified).
* D. Williams, *Probability with Martingales*, Cambridge University Press, 1991 (not read;
  unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.DoobIncrements

open MeasureTheory Finset

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ℱ : Filtration ℕ m0} {R : Ω → ℝ}

/-! ### Helpers -/

-- A real factor and a vector factor, both square integrable, have an integrable product.
private lemma integrable_smul {φ : Ω → ℝ} {S : Ω → E} (hφ : MemLp φ 2 μ) (hS : MemLp S 2 μ) :
    Integrable (fun ω => φ ω • S ω) μ :=
  memLp_one_iff_integrable.1 (hφ.smul hS)

-- The error of a conditional expectation is orthogonal to the vectors that it knows.
private lemma integral_sub_condExp_smul [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) {f : Ω → ℝ} (hf : MemLp f 2 μ) {S : Ω → E} (hSm : StronglyMeasurable[m] S)
    (hS : MemLp S 2 μ) :
    ∫ ω, (f ω - μ[f | m] ω) • S ω ∂μ = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  have hd : MemLp (fun ω => f ω - μ[f | m] ω) 2 μ := hf.sub (hf.condExp one_le_two)
  have hint := integrable_smul hd hS
  have hpull := condExp_smul_of_aestronglyMeasurable_right (m := m) (μ := μ)
    (f := fun ω => f ω - μ[f | m] ω) (g := S) (hd.integrable one_le_two) hint
    hSm.aestronglyMeasurable
  have hzero : μ[fun ω => f ω - μ[f | m] ω | m] =ᵐ[μ] 0 := by
    have h1 := condExp_sub (m := m) (hf.integrable one_le_two) (integrable_condExp (m := m)
      (μ := μ) (f := f))
    have h2 : μ[μ[f | m] | m] = μ[f | m] :=
      condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
    filter_upwards [h1] with ω h1
    change μ[f - μ[f | m] | m] ω = 0
    rw [h1, Pi.sub_apply, h2, sub_self]
  rw [← integral_condExp hm]
  refine (integral_congr_ae (hpull.trans ?_)).trans (integral_zero _ _)
  filter_upwards [hzero] with ω hω
  change μ[fun ω => f ω - μ[f | m] ω | m] ω • S ω = 0
  rw [hω, Pi.zero_apply, zero_smul]

-- A known real factor is orthogonal to a vector of conditional mean `0`.
private lemma integral_smul_eq_zero [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {V : Ω → ℝ} (hVm : StronglyMeasurable[m] V) (hV : MemLp V 2 μ) {S : Ω → E}
    (hS : MemLp S 2 μ) (hS0 : μ[S | m] =ᵐ[μ] 0) :
    ∫ ω, V ω • S ω ∂μ = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  have hint := integrable_smul hV hS
  have hpull := condExp_smul_of_aestronglyMeasurable_left (m := m) (μ := μ) (f := V) (g := S)
    hVm.aestronglyMeasurable hint (hS.integrable one_le_two)
  rw [← integral_condExp hm]
  refine (integral_congr_ae (hpull.trans ?_)).trans (integral_zero _ _)
  filter_upwards [hS0] with ω hω
  change V ω • μ[S | m] ω = 0
  rw [hω, Pi.zero_apply, smul_zero]

/-! ### The theorems -/

/-- **The increments of the conditional expectations of an outcome add up to the outcome minus its
initial conditional expectation, and each has conditional mean zero.** Let
$(\mathcal{F}_t)_{t \in \mathbb{N}}$ be a filtration on a space with a finite measure $\mu$ (what
is known after $t$ steps), let $R$ be a real random variable, the outcome, and let
$G_t = \mathbb{E}[R \mid \mathcal{F}_t]$. Then:

1. for every $T \in \mathbb{N}$, if $R$ is integrable and known after $T$ steps (measurable for
   $\mathcal{F}_T$), then $\sum_{t < T} (G_{t+1} - G_t) = R - G_0$ almost everywhere;
2. for every $t$, $\mathbb{E}[G_{t+1} - G_t \mid \mathcal{F}_t] = 0$ almost everywhere; no
   condition on $R$ is needed, conditional expectations of a function that is not integrable being
   read as $0$.

Reading: $R = 1$ when the final answer of a solution is right and $0$ otherwise and $\mu$ is a
probability, $G_t$ is the probability of success given the first $t$ steps, and $G_{t+1} - G_t$ is
the change of this probability made by step $t$.

Source: item 1 is derived here, with its proof. Item 2 is, for the martingale $(G_t)$, the one-step
form of the vanishing of the predictable part of the Doob decomposition of a martingale, which
Mathlib proves; its proof here applies that theorem. Rewarding the steps of a solution, rather than
only its final outcome, is compared with outcome-based rewards in J. Uesato and others, *Solving
math word problems with process- and outcome-based feedback*, 2022, arXiv:2211.14275 (not read;
unverified). -/
theorem sum_increments [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) (R : Ω → ℝ) :
    (∀ T, Integrable R μ → StronglyMeasurable[ℱ T] R →
      (fun ω => ∑ t ∈ range T, (μ[R | ℱ (t + 1)] ω - μ[R | ℱ t] ω)) =ᵐ[μ]
        (fun ω => R ω - μ[R | ℱ 0] ω)) ∧
    ∀ t, μ[μ[R | ℱ (t + 1)] - μ[R | ℱ t] | ℱ t] =ᵐ[μ] 0 := by
  refine ⟨fun T hR hRT => Filter.Eventually.of_forall fun ω => ?_, fun t => ?_⟩
  · change ∑ t ∈ range T, (μ[R | ℱ (t + 1)] ω - μ[R | ℱ t] ω) = R ω - μ[R | ℱ 0] ω
    rw [sum_range_sub (fun t => μ[R | ℱ t] ω) T]
    change μ[R | ℱ T] ω - μ[R | ℱ 0] ω = R ω - μ[R | ℱ 0] ω
    rw [condExp_of_stronglyMeasurable (ℱ.le T) hRT hR]
  · -- the predictable part of the martingale `G` vanishes (Mathlib's Doob decomposition)
    have hG := martingale_condExp R ℱ μ
    filter_upwards [hG.predictablePart_eq_zero (t + 1), hG.predictablePart_eq_zero t] with ω h1 h0
    rw [predictablePart_add_one, Pi.add_apply, h0, Pi.zero_apply, zero_add] at h1
    exact h1

/-- **Against a square-integrable vector known one step later and with conditional mean zero, the
increment of the conditional expectation has the same mean product as the outcome itself.** Let
$(\mathcal{F}_t)_{t \in \mathbb{N}}$ be a filtration on a space with a finite measure $\mu$ (what
is known after $t$ steps), let $R$ be a real random variable, the outcome, and let
$G_t = \mathbb{E}[R \mid \mathcal{F}_t]$. Assume that $R$ is square integrable and let
$t \in \mathbb{N}$. Let $S$ be a square-integrable random vector with values in a real normed
space, known after $t + 1$ steps (measurable for $\mathcal{F}_{t+1}$), with
$\mathbb{E}[S \mid \mathcal{F}_t] = 0$; expectations of vectors are Bochner integrals, read as $0$
when the space is not complete. Then:

1. $\mathbb{E}[(G_{t+1} - G_t) S] = \mathbb{E}[R S]$;
2. $\mathbb{E}[(R - G_0) S] = \mathbb{E}[R S]$.

Reading: $R = 1$ when the final answer of a solution is right and $0$ otherwise and $\mu$ is a
probability, $G_t$ is the probability of success given the first $t$ steps, and $S$ is the score of
step $t$ of a policy, the gradient of the log-probability of that step: rewarding step $t$ by
$G_{t+1} - G_t$ gives the same mean gradient as the outcome.

Source: derived here. Rewarding the steps of a solution, rather than only its final outcome, is
compared with outcome-based rewards in J. Uesato and others, *Solving math word problems with
process- and outcome-based feedback*, 2022, arXiv:2211.14275 (not read; unverified). -/
theorem integral_increment_smul [IsFiniteMeasure μ] (hR : MemLp R 2 μ) {S : Ω → E} {t : ℕ}
    (hSm : StronglyMeasurable[ℱ (t + 1)] S) (hS : MemLp S 2 μ) (hS0 : μ[S | ℱ t] =ᵐ[μ] 0) :
    ∫ ω, (μ[R | ℱ (t + 1)] ω - μ[R | ℱ t] ω) • S ω ∂μ = ∫ ω, R ω • S ω ∂μ ∧
    ∫ ω, (R ω - μ[R | ℱ 0] ω) • S ω ∂μ = ∫ ω, R ω • S ω ∂μ := by
  have hG : ∀ k, MemLp (μ[R | ℱ k]) 2 μ := fun k => hR.condExp one_le_two
  have hA := integral_sub_condExp_smul (ℱ.le (t + 1)) hR hSm hS
  have hB := integral_smul_eq_zero (ℱ.le t) stronglyMeasurable_condExp (hG t) hS hS0
  have hB0 := integral_smul_eq_zero (ℱ.le t)
    (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.zero_le t))) (hG 0) hS hS0
  have iR := integrable_smul hR hS
  have i1 := integrable_smul (hG (t + 1)) hS
  have i0 := integrable_smul (hG t) hS
  have iz := integrable_smul (hG 0) hS
  simp_rw [sub_smul] at hA ⊢
  rw [integral_sub iR i1] at hA
  refine ⟨?_, ?_⟩
  · rw [integral_sub i1 i0, hB, sub_zero]
    exact (sub_eq_zero.1 hA).symm
  · rw [integral_sub iR iz, hB0, sub_zero]

/-- **When the conditional expectations are only estimated, the error on the mean product of their
increment with such a vector comes only from the estimate after the step.** Let
$(\mathcal{F}_t)_{t \in \mathbb{N}}$ be a filtration on a space with a finite measure $\mu$ (what
is known after $t$ steps), let $R$ be a real random variable, the outcome, and let
$G_t = \mathbb{E}[R \mid \mathcal{F}_t]$. Assume that $R$ is square integrable and let
$t \in \mathbb{N}$. Let $S$ be a square-integrable random vector with values in a real normed
space, known after $t + 1$ steps (measurable for $\mathcal{F}_{t+1}$), with
$\mathbb{E}[S \mid \mathcal{F}_t] = 0$; expectations of vectors are Bochner integrals, read as $0$
when the space is not complete. Let $V_0$ and $V_1$ be square-integrable real random variables,
with $V_0$ known after $t$ steps. Then:

1. $\mathbb{E}[(V_1 - V_0) S] - \mathbb{E}[R S] = \mathbb{E}[(V_1 - G_{t+1}) S]$;
2. if $\|S\| \le B$ almost everywhere, the norm of this error is at most
   $B\, \mathbb{E}|V_1 - G_{t+1}|$.

Reading: $R = 1$ when the final answer of a solution is right and $0$ otherwise and $\mu$ is a
probability, $G_t$ is the probability of success given the first $t$ steps, $S$ is the score of step
$t$ of a policy, and $V_0$, $V_1$ are estimates of $G_t$, $G_{t+1}$: an error on $V_0$ alone costs
no bias.

Source: derived here. Rewarding the steps of a solution, rather than only its final outcome, is
compared with outcome-based rewards in J. Uesato and others, *Solving math word problems with
process- and outcome-based feedback*, 2022, arXiv:2211.14275 (not read; unverified). -/
theorem integral_estimated_increment_smul [IsFiniteMeasure μ] (hR : MemLp R 2 μ) {S : Ω → E}
    {t : ℕ} (hSm : StronglyMeasurable[ℱ (t + 1)] S) (hS : MemLp S 2 μ) (hS0 : μ[S | ℱ t] =ᵐ[μ] 0)
    {V₀ V₁ : Ω → ℝ} (hV₀m : StronglyMeasurable[ℱ t] V₀) (hV₀ : MemLp V₀ 2 μ)
    (hV₁ : MemLp V₁ 2 μ) :
    ∫ ω, (V₁ ω - V₀ ω) • S ω ∂μ - ∫ ω, R ω • S ω ∂μ =
      ∫ ω, (V₁ ω - μ[R | ℱ (t + 1)] ω) • S ω ∂μ ∧
    ∀ B : ℝ, (∀ᵐ ω ∂μ, ‖S ω‖ ≤ B) →
      ‖∫ ω, (V₁ ω - μ[R | ℱ (t + 1)] ω) • S ω ∂μ‖ ≤
        B * ∫ ω, |V₁ ω - μ[R | ℱ (t + 1)] ω| ∂μ := by
  have hG : MemLp (μ[R | ℱ (t + 1)]) 2 μ := hR.condExp one_le_two
  have hA := integral_sub_condExp_smul (ℱ.le (t + 1)) hR hSm hS
  have hB := integral_smul_eq_zero (ℱ.le t) hV₀m hV₀ hS hS0
  have iR := integrable_smul hR hS
  have i1 := integrable_smul hG hS
  have iV₀ := integrable_smul hV₀ hS
  have iV₁ := integrable_smul hV₁ hS
  refine ⟨?_, fun B hB' => ?_⟩
  · simp_rw [sub_smul] at hA ⊢
    rw [integral_sub iR i1] at hA
    rw [integral_sub iV₁ iV₀, integral_sub iV₁ i1, hB, sub_zero, sub_eq_zero.1 hA]
  · have hd : Integrable (fun ω => |V₁ ω - μ[R | ℱ (t + 1)] ω|) μ :=
      ((hV₁.sub hG).integrable one_le_two).abs
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hd.const_mul B) ?_
    filter_upwards [hB'] with ω hω
    rw [norm_smul, Real.norm_eq_abs, mul_comm B]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

/-- **The mean squares of the increments add up to the mean square of the outcome minus its initial
conditional expectation $G_0$; with vectors of the same norm, the total second moment of the
products with the outcome minus $G_0$ is $T$ times that of the products with the increments.** Let
$(\mathcal{F}_t)_{t \in \mathbb{N}}$ be a filtration on a space with a probability measure $\mu$
(what is known after $t$ steps), let $R$ be a real random variable, the outcome, and let
$G_t = \mathbb{E}[R \mid \mathcal{F}_t]$. Let $T \in \mathbb{N}$, assume that $R$ is square
integrable and known after $T$ steps, and let $S_0, S_1, \dots$ be vector-valued functions with
values in a real normed space. Then:

1. $\sum_{t < T} \mathbb{E}[(G_{t+1} - G_t)^2] = \mathbb{E}[(R - G_0)^2]$;
2. if, for every $t < T$, $S_t$ is almost everywhere strongly measurable and $\|S_t\| \le B$ almost
   everywhere, then the vectors $(G_{t+1} - G_t) S_t$ and $(R - G_0) S_t$ are square integrable,
   $\sum_{t < T} \mathbb{E}\|(G_{t+1} - G_t) S_t\|^2 \le B^2\, \mathbb{E}[(R - G_0)^2]$ and
   $\sum_{t < T} \mathbb{E}\|(R - G_0) S_t\|^2 \le T B^2\, \mathbb{E}[(R - G_0)^2]$;
3. if $\|S_t\| = B$ almost everywhere for every $t < T$, both inequalities are equalities.

Reading: $R = 1$ when the final answer of a solution is right and $0$ otherwise and $\mu$ is a
probability, $G_t$ is the probability of success given the first $t$ steps, and $S_t$ is the score
of step $t$ of a policy: with scores of the same norm, the total second moment of the products with
$R - G_0$ is $T$ times that of the products with the changes of the probability of success.

Source: item 1 is the orthogonality of the increments of a square-integrable martingale, here the
martingale $(G_t)$, as in D. Williams, *Probability with Martingales*, Cambridge University Press,
1991 (not read; unverified). Derived here, with their proofs: items 2 and 3. Rewarding the steps of
a solution, rather than only its final outcome, is compared with outcome-based rewards in J. Uesato
and others, *Solving math word problems with process- and outcome-based feedback*, 2022,
arXiv:2211.14275 (not read; unverified). -/
theorem sum_second_moments [IsProbabilityMeasure μ] {T : ℕ} (hR : MemLp R 2 μ)
    (hRT : StronglyMeasurable[ℱ T] R) (S : ℕ → Ω → E) (B : ℝ) :
    ∑ t ∈ range T, ∫ ω, (μ[R | ℱ (t + 1)] ω - μ[R | ℱ t] ω) ^ 2 ∂μ =
      ∫ ω, (R ω - μ[R | ℱ 0] ω) ^ 2 ∂μ ∧
    ((∀ t < T, AEStronglyMeasurable (S t) μ) → (∀ t < T, ∀ᵐ ω ∂μ, ‖S t ω‖ ≤ B) →
      (∀ t < T, MemLp (fun ω => (μ[R | ℱ (t + 1)] ω - μ[R | ℱ t] ω) • S t ω) 2 μ ∧
        MemLp (fun ω => (R ω - μ[R | ℱ 0] ω) • S t ω) 2 μ) ∧
      ∑ t ∈ range T, ∫ ω, ‖(μ[R | ℱ (t + 1)] ω - μ[R | ℱ t] ω) • S t ω‖ ^ 2 ∂μ ≤
        B ^ 2 * ∫ ω, (R ω - μ[R | ℱ 0] ω) ^ 2 ∂μ ∧
      ∑ t ∈ range T, ∫ ω, ‖(R ω - μ[R | ℱ 0] ω) • S t ω‖ ^ 2 ∂μ ≤
        T * B ^ 2 * ∫ ω, (R ω - μ[R | ℱ 0] ω) ^ 2 ∂μ) ∧
    ((∀ t < T, ∀ᵐ ω ∂μ, ‖S t ω‖ = B) →
      ∑ t ∈ range T, ∫ ω, ‖(μ[R | ℱ (t + 1)] ω - μ[R | ℱ t] ω) • S t ω‖ ^ 2 ∂μ =
        B ^ 2 * ∫ ω, (R ω - μ[R | ℱ 0] ω) ^ 2 ∂μ ∧
      ∑ t ∈ range T, ∫ ω, ‖(R ω - μ[R | ℱ 0] ω) • S t ω‖ ^ 2 ∂μ =
        T * B ^ 2 * ∫ ω, (R ω - μ[R | ℱ 0] ω) ^ 2 ∂μ) := by
  set G : ℕ → Ω → ℝ := fun k => μ[R | ℱ k] with hGdef
  have hmart : Martingale G ℱ μ := martingale_condExp R ℱ μ
  have hG2 : ∀ k, Integrable (fun ω => G k ω ^ 2) μ := fun k =>
    (hR.condExp one_le_two).integrable_sq
  have hGT : G T = R := condExp_of_stronglyMeasurable (ℱ.le T) hRT (hR.integrable one_le_two)
  -- the Pythagorean identity, by the orthogonality of martingale increments
  have hpyth : ∑ t ∈ range T, ∫ ω, (G (t + 1) ω - G t ω) ^ 2 ∂μ =
      ∫ ω, (R ω - G 0 ω) ^ 2 ∂μ := by
    have hstep : ∀ t, ∫ ω, (G (t + 1) ω - G t ω) ^ 2 ∂μ =
        ∫ ω, G (t + 1) ω ^ 2 ∂μ - ∫ ω, G t ω ^ 2 ∂μ := fun t =>
      hmart.integral_sub_sq_eq t.le_succ hG2
    rw [sum_congr rfl fun t _ => hstep t,
      sum_range_sub (fun t => ∫ ω, G t ω ^ 2 ∂μ) T, ← hmart.integral_sub_sq_eq (Nat.zero_le T) hG2,
      hGT]
  have hD2 : ∀ t, Integrable (fun ω => (G (t + 1) ω - G t ω) ^ 2) μ := fun t =>
    ((hR.condExp one_le_two).sub (hR.condExp one_le_two)).integrable_sq
  have hO2 : Integrable (fun ω => (R ω - G 0 ω) ^ 2) μ :=
    (hR.sub (hR.condExp one_le_two)).integrable_sq
  have hnorm : ∀ (a : ℝ) (x : E), ‖a • x‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 := fun a x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- the products with a measurable score of bounded norm are square integrable
  have hmem : ∀ f : Ω → ℝ, MemLp f 2 μ → ∀ t, AEStronglyMeasurable (S t) μ →
      (∀ᵐ ω ∂μ, ‖S t ω‖ ≤ B) → MemLp (fun ω => f ω • S t ω) 2 μ := by
    intro f hf t hSt hB
    refine hf.of_le_mul (hf.aestronglyMeasurable.smul hSt) (c := B) ?_
    filter_upwards [hB] with ω hω
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  -- one step, with a bound on the norm of the score
  have hle : ∀ (f : Ω → ℝ), Integrable (fun ω => f ω ^ 2) μ → ∀ t, (∀ᵐ ω ∂μ, ‖S t ω‖ ≤ B) →
      ∫ ω, ‖f ω • S t ω‖ ^ 2 ∂μ ≤ B ^ 2 * ∫ ω, f ω ^ 2 ∂μ := by
    intro f hf t hB
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      (hf.const_mul _) ?_
    filter_upwards [hB] with ω hω
    rw [hnorm, mul_comm (B ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) (sq_nonneg _)
  have heq : ∀ (f : Ω → ℝ) (t : ℕ), (∀ᵐ ω ∂μ, ‖S t ω‖ = B) →
      ∫ ω, ‖f ω • S t ω‖ ^ 2 ∂μ = B ^ 2 * ∫ ω, f ω ^ 2 ∂μ := by
    intro f t hB
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hB] with ω hω
    rw [hnorm, hω, mul_comm]
  refine ⟨hpyth, fun hSm hB => ⟨fun t ht => ⟨hmem _ ((hR.condExp one_le_two).sub
    (hR.condExp one_le_two)) t (hSm t ht) (hB t ht), hmem _ (hR.sub (hR.condExp one_le_two)) t
    (hSm t ht) (hB t ht)⟩, ?_, ?_⟩, fun hB => ⟨?_, ?_⟩⟩
  · calc ∑ t ∈ range T, ∫ ω, ‖(G (t + 1) ω - G t ω) • S t ω‖ ^ 2 ∂μ
        ≤ ∑ t ∈ range T, B ^ 2 * ∫ ω, (G (t + 1) ω - G t ω) ^ 2 ∂μ :=
          sum_le_sum fun t ht => hle _ (hD2 t) t (hB t (mem_range.1 ht))
      _ = B ^ 2 * ∫ ω, (R ω - G 0 ω) ^ 2 ∂μ := by rw [← mul_sum, hpyth]
  · calc ∑ t ∈ range T, ∫ ω, ‖(R ω - G 0 ω) • S t ω‖ ^ 2 ∂μ
        ≤ ∑ _t ∈ range T, B ^ 2 * ∫ ω, (R ω - G 0 ω) ^ 2 ∂μ :=
          sum_le_sum fun t ht => hle _ hO2 t (hB t (mem_range.1 ht))
      _ = T * B ^ 2 * ∫ ω, (R ω - G 0 ω) ^ 2 ∂μ := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
  · calc ∑ t ∈ range T, ∫ ω, ‖(G (t + 1) ω - G t ω) • S t ω‖ ^ 2 ∂μ
        = ∑ t ∈ range T, B ^ 2 * ∫ ω, (G (t + 1) ω - G t ω) ^ 2 ∂μ :=
          sum_congr rfl fun t ht => heq _ t (hB t (mem_range.1 ht))
      _ = B ^ 2 * ∫ ω, (R ω - G 0 ω) ^ 2 ∂μ := by rw [← mul_sum, hpyth]
  · calc ∑ t ∈ range T, ∫ ω, ‖(R ω - G 0 ω) • S t ω‖ ^ 2 ∂μ
        = ∑ _t ∈ range T, B ^ 2 * ∫ ω, (R ω - G 0 ω) ^ 2 ∂μ :=
          sum_congr rfl fun t ht => heq _ t (hB t (mem_range.1 ht))
      _ = T * B ^ 2 * ∫ ω, (R ω - G 0 ω) ^ 2 ∂μ := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

end MathlibExt.Probability.DoobIncrements
