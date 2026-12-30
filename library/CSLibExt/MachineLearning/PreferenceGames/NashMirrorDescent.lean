/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Nash mirror descent for the regularized preference game

Let `Y` be a finite type of responses, `P : Y → Y → ℝ` a preference with `0 ≤ P` and
`P y y' + P y' y = 1`, `μ` a reference policy charging every response, `τ > 0` and a step `η ≥ 0`
with `η τ ≤ 1`. Nash mirror descent (Nash-MD) moves a policy `π` to the policy

`π'(y) ∝ π^μ(y) exp (η 𝒫(y ≻ π^μ))`, where `π^μ(y) ∝ π(y)^(1 - η τ) μ(y)^(η τ)`

is the geometric mixture of `π` and `μ` (`geometricMixture`). The new policy is the unique
maximizer of `σ ↦ η 𝒫(σ ≻ π^μ) - KL(σ ‖ π^μ)` (`nashMDStep_spec`). Its divergence from the Nash
equilibrium `π⋆` of the regularized game contracts:
`KL(π⋆ ‖ π') ≤ (1 - η τ) KL(π⋆ ‖ π) + η (exp η - 1)`, which is at most
`(1 - η τ) KL(π⋆ ‖ π) + 2 η²` for `η ≤ 1` (`klDiv_nashMDStep_le`). Iterating gives the last-iterate
bound `KL(π⋆ ‖ π_T) ≤ (1 - η τ)^T KL(π⋆ ‖ π_0) + 2 η / τ`, and for `η = log T / (τ T)` the rate
`(KL(π⋆ ‖ π_0) + 2 log T / τ²) / T` (`klDiv_nashMirrorDescent_le`).

## Main results

* `geometricMixture` and `geometricMixture_spec`: the mixture, its values and its variational
  characterization.
* `nashMDStep`, `nashMirrorDescent` and `nashMDStep_spec`: the step, the iterates, and the step as
  the unique maximizer.
* `klDiv_nashMDStep_le`: the one-step contraction.
* `klDiv_nashMirrorDescent_le`: the last-iterate bounds.

## Implementation notes

The mixture and the step are `KLRegularizedReward.optimalPolicy`, the tilt of a reference: the
mixture tilts `μ` by `(1 - α) log (π / μ)`, so that it charges every response that `μ` charges, and
the step tilts `π^μ` by `y ↦ 𝒫(y ≻ π^μ)` with coefficient `η⁻¹`. Divergences are Mathlib's
`klDiv` of the laws, as real numbers; every divergence used is finite. The proof follows the
three-point identity of the entropic step, the cancellation of the mixture's normalizer, the
equilibrium inequality `𝒫_τ(π⋆ ≻ σ) ≥ 1/2` of `exists_nashEquilibrium`, and the bound
`|π'(y) - π^μ(y)| ≤ (exp η - 1) π^μ(y)`.

Public helpers: `geometricMixture_ne_zero`, `geometricMixture_toReal`, `nashMDStep_ne_zero`,
`nashMDStep_toReal` and `nashMirrorDescent_ne_zero`.

## References

* [R. Munos et al., *Nash Learning from Human Feedback* (Section 5)][munos2024nash]
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame

open MeasureTheory InformationTheory KLRegularizedReward
open scoped ENNReal

variable {Y : Type*} [Fintype Y]

private theorem sum_toReal_eq_one' (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

omit [Fintype Y] in
private theorem toReal_pos' {p : PMF Y} {y : Y} (h : p y ≠ 0) : 0 < (p y).toReal :=
  ENNReal.toReal_pos h (PMF.apply_ne_top _ _)

-- A tilt of a reference charges every response that the reference charges.
private theorem tilt_ne_zero {ν : PMF Y} (hν : ∀ y, ν y ≠ 0) (f : Y → ℝ) (β : ℝ)
    (y : Y) : optimalPolicy (fun q : Unit × Y => f q.2) (fun _ => ν) β () y ≠ 0 := fun h =>
  hν y ((optimalPolicy_eq_zero_iff _ _ β () y).1 h)

/-! ### The geometric mixture -/

/-- **Geometric mixture of two policies.** Let $Y$ be a finite set of responses, $\mu$ and $\pi$
probability mass functions on $Y$ and $\alpha$ a real number. The geometric mixture of $\pi$ and
$\mu$ with weight $\alpha$ is the probability mass function $\pi^\mu$ on $Y$ with

$$\pi^\mu(y) = \frac{\mu(y) \exp\bigl((1 - \alpha) \log (\pi(y) / \mu(y))\bigr)}
  {\sum_{y' \in Y} \mu(y') \exp\bigl((1 - \alpha) \log (\pi(y') / \mu(y'))\bigr)},$$

with the conventions $t / 0 = 0$ and $\log 0 = 0$; it charges exactly the responses that $\mu$
charges. When $\pi(y) > 0$ and $\mu(y) > 0$ for every $y$, it is
$\pi^\mu(y) = \pi(y)^{1 - \alpha} \mu(y)^{\alpha} \big/ \sum_{y'} \pi(y')^{1 - \alpha}
\mu(y')^{\alpha}$. Nash mirror descent uses $\alpha = \eta \tau$.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 5)][munos2024nash]
(not read; unverified). -/
noncomputable def geometricMixture (μ : PMF Y) (α : ℝ) (π : PMF Y) : PMF Y :=
  optimalPolicy (fun q : Unit × Y => (1 - α) * Real.log ((π q.2).toReal / (μ q.2).toReal))
    (fun _ => μ) 1 ()

-- The mixture charges every response that `μ` charges.
theorem geometricMixture_ne_zero {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (α : ℝ) (π : PMF Y) (y : Y) :
    geometricMixture μ α π y ≠ 0 :=
  tilt_ne_zero hμ (fun y => (1 - α) * Real.log ((π y).toReal / (μ y).toReal)) 1 y

-- The values of the mixture for policies charging every response.
theorem geometricMixture_toReal {μ π : PMF Y} (hμ : ∀ y, μ y ≠ 0) (hπ : ∀ y, π y ≠ 0) (α : ℝ)
    (y : Y) :
    (geometricMixture μ α π y).toReal =
      (π y).toReal ^ (1 - α) * (μ y).toReal ^ α /
        ∑ y', (π y').toReal ^ (1 - α) * (μ y').toReal ^ α := by
  have key : ∀ y, (μ y).toReal *
      Real.exp ((1 - α) * Real.log ((π y).toReal / (μ y).toReal) / 1) =
      (π y).toReal ^ (1 - α) * (μ y).toReal ^ α := by
    intro y
    have hm := toReal_pos' (hμ y)
    have hp := toReal_pos' (hπ y)
    have h1 : ∀ X, (μ y).toReal * Real.exp X = Real.exp (Real.log (μ y).toReal + X) := fun X => by
      rw [Real.exp_add, Real.exp_log hm]
    rw [div_one, Real.log_div hp.ne' hm.ne', Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hm, h1,
      ← Real.exp_add]
    congr 1
    ring
  rw [geometricMixture, optimalPolicy_toReal]
  change (μ y).toReal * Real.exp ((1 - α) * Real.log ((π y).toReal / (μ y).toReal) / 1) /
    ∑ y', (μ y').toReal * Real.exp ((1 - α) * Real.log ((π y').toReal / (μ y').toReal) / 1) = _
  rw [key y, Finset.sum_congr rfl fun y' _ => key y']

/-! ### The Nash-MD step -/

/-- **Nash mirror descent step.** Let $Y$ be a finite set of responses,
$P : Y \times Y \to \mathbb{R}$ a preference, $\mu$ a reference probability mass function on $Y$,
and $\tau$ and $\eta$ real numbers. For a probability mass function $\pi$ on $Y$, let $\pi^\mu$ be
the geometric mixture of $\pi$ and $\mu$ with weight $\eta \tau$ and
$\mathcal{P}(y \succ \pi^\mu) = \sum_{y'} \pi^\mu(y')\, P(y, y')$. The Nash mirror descent step
moves $\pi$ to the probability mass function

$$\pi'(y) = \frac{\pi^\mu(y) \exp\bigl(\eta\, \mathcal{P}(y \succ \pi^\mu)\bigr)}
  {\sum_{y' \in Y} \pi^\mu(y') \exp\bigl(\eta\, \mathcal{P}(y' \succ \pi^\mu)\bigr)},$$

the normalized tilt of $\pi^\mu$ by $y \mapsto \exp(\eta\, \mathcal{P}(y \succ \pi^\mu))$. For
$\eta = 0$ it is $\pi^\mu$. For $\eta > 0$ it is the optimal policy of KL-regularized reward
maximization with the reward $y \mapsto \mathcal{P}(y \succ \pi^\mu)$, the reference $\pi^\mu$
and the coefficient $1 / \eta$; for every real $\eta$, it is the unique maximizer of
$\sigma \mapsto \eta\, \mathcal{P}(\sigma \succ \pi^\mu) - \mathrm{KL}(\sigma \,\|\, \pi^\mu)$,
where $\mathrm{KL}$ is the Kullback–Leibler divergence. The statement on the step as a maximizer
proves this when $\mu$ charges every response.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 5)][munos2024nash]
(not read; unverified). -/
noncomputable def nashMDStep (P : Y → Y → ℝ) (μ : PMF Y) (τ η : ℝ) (π : PMF Y) : PMF Y :=
  optimalPolicy (fun q : Unit × Y => preferenceAgainst P (geometricMixture μ (η * τ) π) q.2)
    (fun _ => geometricMixture μ (η * τ) π) η⁻¹ ()

/-- **Nash mirror descent.** Let $Y$ be a finite set of responses,
$P : Y \times Y \to \mathbb{R}$ a preference, $\mu$ a reference probability mass function on $Y$,
$\tau$ and $\eta$ real numbers and $\pi_0$ a probability mass function on $Y$. Nash mirror descent
started at $\pi_0$ is the sequence $(\pi_t)_{t \in \mathbb{N}}$ of probability mass functions on $Y$
with $\pi_{t+1}$ the Nash mirror descent step from $\pi_t$:
$\pi_{t+1}(y) \propto \pi_t^\mu(y) \exp(\eta\, \mathcal{P}(y \succ \pi_t^\mu))$, where
$\pi_t^\mu$ is the geometric mixture of $\pi_t$ and $\mu$ with weight $\eta \tau$ and
$\mathcal{P}(y \succ \pi_t^\mu) = \sum_{y'} \pi_t^\mu(y')\, P(y, y')$.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 5)][munos2024nash]
(not read; unverified). -/
noncomputable def nashMirrorDescent (P : Y → Y → ℝ) (μ : PMF Y) (τ η : ℝ) (π₀ : PMF Y) :
    ℕ → PMF Y
  | 0 => π₀
  | t + 1 => nashMDStep P μ τ η (nashMirrorDescent P μ τ η π₀ t)

-- The step charges every response that `μ` charges.
theorem nashMDStep_ne_zero (P : Y → Y → ℝ) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (τ η : ℝ)
    (π : PMF Y) (y : Y) : nashMDStep P μ τ η π y ≠ 0 :=
  tilt_ne_zero (geometricMixture_ne_zero hμ (η * τ) π) _ η⁻¹ y

-- The iterates after the first charge every response that `μ` charges, and so do all of them when
-- `π₀` does.
theorem nashMirrorDescent_ne_zero (P : Y → Y → ℝ) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (τ η : ℝ)
    {π₀ : PMF Y} (hπ₀ : ∀ y, π₀ y ≠ 0) : ∀ t y, nashMirrorDescent P μ τ η π₀ t y ≠ 0
  | 0, y => hπ₀ y
  | _ + 1, y => nashMDStep_ne_zero P hμ τ η _ y

-- The values of the step.
theorem nashMDStep_toReal (P : Y → Y → ℝ) (μ : PMF Y) (τ η : ℝ) (π : PMF Y) (y : Y) :
    (nashMDStep P μ τ η π y).toReal =
      (geometricMixture μ (η * τ) π y).toReal *
          Real.exp (η * preferenceAgainst P (geometricMixture μ (η * τ) π) y) /
        ∑ y', (geometricMixture μ (η * τ) π y').toReal *
          Real.exp (η * preferenceAgainst P (geometricMixture μ (η * τ) π) y') := by
  have h : ∀ y', preferenceAgainst P (geometricMixture μ (η * τ) π) y' / η⁻¹ =
      η * preferenceAgainst P (geometricMixture μ (η * τ) π) y' := fun y' => by
    rw [div_inv_eq_mul, mul_comm]
  rw [nashMDStep, optimalPolicy_toReal]
  change (geometricMixture μ (η * τ) π y).toReal *
      Real.exp (preferenceAgainst P (geometricMixture μ (η * τ) π) y / η⁻¹) /
    ∑ y', (geometricMixture μ (η * τ) π y').toReal *
      Real.exp (preferenceAgainst P (geometricMixture μ (η * τ) π) y' / η⁻¹) = _
  simp only [h]

omit [Fintype Y] in
private theorem preferenceAgainst_nonneg [Fintype Y] {P : Y → Y → ℝ} (hP0 : ∀ y y', 0 ≤ P y y')
    (σ : PMF Y) (y : Y) : 0 ≤ preferenceAgainst P σ y :=
  Finset.sum_nonneg fun y' _ => mul_nonneg ENNReal.toReal_nonneg (hP0 y y')

private theorem preferenceAgainst_le_one {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (hP0 : ∀ y y', 0 ≤ P y y') (σ : PMF Y) (y : Y) : preferenceAgainst P σ y ≤ 1 := by
  unfold preferenceAgainst
  calc ∑ y', (σ y').toReal * P y y' ≤ ∑ y', (σ y').toReal * 1 :=
        Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left
          (by linarith [hP y y', hP0 y' y]) ENNReal.toReal_nonneg
    _ = 1 := by rw [← Finset.sum_mul, sum_toReal_eq_one', one_mul]

-- A tilt by `η g` with `0 ≤ g ≤ 1` and `η ≥ 0` moves each value by at most `(exp η - 1)` times it.
private theorem abs_tilt_sub_le (q : PMF Y) {g : Y → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∀ y, g y ≤ 1) {η : ℝ} (hη : 0 ≤ η) (y : Y) :
    |(q y).toReal * Real.exp (η * g y) / ∑ y', (q y').toReal * Real.exp (η * g y') -
        (q y).toReal| ≤ (Real.exp η - 1) * (q y).toReal := by
  have hqy : 0 ≤ (q y).toReal := ENNReal.toReal_nonneg
  have ha1 : ∀ y, 1 ≤ Real.exp (η * g y) := fun y => Real.one_le_exp (mul_nonneg hη (hg0 y))
  have hae : ∀ y, Real.exp (η * g y) ≤ Real.exp η := fun y =>
    Real.exp_le_exp.2 (by nlinarith [hg1 y, hg0 y])
  have hZ1 : 1 ≤ ∑ y', (q y').toReal * Real.exp (η * g y') :=
    calc (1 : ℝ) = ∑ y', (q y').toReal * 1 := by
          rw [← Finset.sum_mul, sum_toReal_eq_one', one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y' _ =>
        mul_le_mul_of_nonneg_left (ha1 y') ENNReal.toReal_nonneg
  have hZe : ∑ y', (q y').toReal * Real.exp (η * g y') ≤ Real.exp η :=
    calc _ ≤ ∑ y', (q y').toReal * Real.exp η := Finset.sum_le_sum fun y' _ =>
          mul_le_mul_of_nonneg_left (hae y') ENNReal.toReal_nonneg
      _ = Real.exp η := by rw [← Finset.sum_mul, sum_toReal_eq_one', one_mul]
  have hE1 : 1 ≤ Real.exp η := Real.one_le_exp hη
  generalize ∑ y', (q y').toReal * Real.exp (η * g y') = Z at hZ1 hZe ⊢
  have hZpos : 0 < Z := lt_of_lt_of_le one_pos hZ1
  have h1 := mul_le_mul_of_nonneg_left hZe hqy
  have h2 := mul_le_mul_of_nonneg_left hZ1 (mul_nonneg hqy (sub_nonneg.2 hE1))
  have h3 := mul_le_mul_of_nonneg_left (ha1 y) hqy
  have h4 := mul_le_mul_of_nonneg_left (hae y) hqy
  have h5 := mul_le_mul_of_nonneg_left hZ1 (mul_nonneg hqy (zero_le_one.trans hE1))
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hZpos]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hZpos]
    nlinarith

-- The step moves each value of the mixture by at most `(exp η - 1)` times it.
private theorem abs_nashMDStep_sub_le {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (hP0 : ∀ y y', 0 ≤ P y y') (μ : PMF Y) (τ : ℝ) {η : ℝ} (hη : 0 ≤ η) (π : PMF Y) (y : Y) :
    |(nashMDStep P μ τ η π y).toReal - (geometricMixture μ (η * τ) π y).toReal| ≤
      (Real.exp η - 1) * (geometricMixture μ (η * τ) π y).toReal := by
  rw [nashMDStep_toReal]
  exact abs_tilt_sub_le _ (preferenceAgainst_nonneg hP0 _) (preferenceAgainst_le_one hP hP0 _)
    hη y

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

private theorem toReal_klDiv_eq_sum' {p q : PMF Y} (hq : ∀ y, q y ≠ 0) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) :=
  toReal_klDiv_toMeasure fun y h => absurd h (hq y)

omit [Fintype Y] in
private theorem toReal_klDiv_eq_zero_iff' [Finite Y] {p q : PMF Y} (hq : ∀ y, q y ≠ 0) :
    (klDiv p.toMeasure q.toMeasure).toReal = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => by rw [h, klDiv_self, ENNReal.toReal_zero]⟩
  rcases (ENNReal.toReal_eq_zero_iff _).1 h with h0 | h0
  · exact PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 h0)
  · exact absurd h0 (klDiv_ne_top (toMeasure_absolutelyContinuous fun y hy => absurd hy (hq y))
      Integrable.of_finite)

-- The divergence from a tilt: `KL(σ ‖ ν_f) = KL(σ ‖ ν) - ∑ σ(y) f(y) / β + c` for a constant `c`.
private theorem exists_toReal_klDiv_tilt {ν : PMF Y} (hν : ∀ y, ν y ≠ 0) (f : Y → ℝ) (β : ℝ) :
    ∃ c : ℝ, ∀ σ : PMF Y,
      (klDiv σ.toMeasure
          (optimalPolicy (fun q : Unit × Y => f q.2) (fun _ => ν) β ()).toMeasure).toReal =
        (klDiv σ.toMeasure ν.toMeasure).toReal - ∑ y, (σ y).toReal * (f y / β) + c := by
  refine ⟨Real.log (partitionFunction (fun q : Unit × Y => f q.2) (fun _ => ν) β ()), fun σ => ?_⟩
  have hZ := partitionFunction_pos (fun q : Unit × Y => f q.2) (fun _ => ν) β ()
  rw [toReal_klDiv_eq_sum' (tilt_ne_zero hν f β), toReal_klDiv_eq_sum' hν]
  have hterm : ∀ y, (σ y).toReal * Real.log ((σ y).toReal /
      (optimalPolicy (fun q : Unit × Y => f q.2) (fun _ => ν) β () y).toReal) =
      (σ y).toReal * Real.log ((σ y).toReal / (ν y).toReal) - (σ y).toReal * (f y / β) +
        (σ y).toReal *
          Real.log (partitionFunction (fun q : Unit × Y => f q.2) (fun _ => ν) β ()) := by
    intro y
    rcases eq_or_ne (σ y) 0 with h0 | h0
    · simp [h0]
    · have hs := toReal_pos' h0
      have hn := toReal_pos' (hν y)
      have he := Real.exp_pos (f y / β)
      have hval : (optimalPolicy (fun q : Unit × Y => f q.2) (fun _ => ν) β () y).toReal =
          (ν y).toReal * Real.exp (f y / β) /
            partitionFunction (fun q : Unit × Y => f q.2) (fun _ => ν) β () :=
        optimalPolicy_toReal _ _ β () y
      rw [hval, Real.log_div hs.ne' (div_pos (mul_pos hn he) hZ).ne',
        Real.log_div (mul_pos hn he).ne' hZ.ne', Real.log_mul hn.ne' he.ne', Real.log_exp,
        Real.log_div hs.ne' hn.ne']
      ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_toReal_eq_one', one_mul]

-- The divergence from the mixture: `KL(σ ‖ π^μ) = (1 - α) KL(σ ‖ π) + α KL(σ ‖ μ) + c`.
private theorem exists_toReal_klDiv_geometricMixture {μ π : PMF Y} (hμ : ∀ y, μ y ≠ 0)
    (hπ : ∀ y, π y ≠ 0) (α : ℝ) :
    ∃ c : ℝ, ∀ σ : PMF Y, (klDiv σ.toMeasure (geometricMixture μ α π).toMeasure).toReal =
      (1 - α) * (klDiv σ.toMeasure π.toMeasure).toReal +
        α * (klDiv σ.toMeasure μ.toMeasure).toReal + c := by
  obtain ⟨c, hc⟩ := exists_toReal_klDiv_tilt hμ
    (fun y => (1 - α) * Real.log ((π y).toReal / (μ y).toReal)) 1
  refine ⟨c, fun σ => ?_⟩
  have h : (klDiv σ.toMeasure (geometricMixture μ α π).toMeasure).toReal =
      (klDiv σ.toMeasure μ.toMeasure).toReal -
        ∑ y, (σ y).toReal * ((1 - α) * Real.log ((π y).toReal / (μ y).toReal) / 1) + c := hc σ
  have hsum : ∑ y, (σ y).toReal * ((1 - α) * Real.log ((π y).toReal / (μ y).toReal) / 1) =
      (1 - α) * ((klDiv σ.toMeasure μ.toMeasure).toReal -
        (klDiv σ.toMeasure π.toMeasure).toReal) := by
    rw [toReal_klDiv_eq_sum' hμ, toReal_klDiv_eq_sum' hπ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases eq_or_ne (σ y) 0 with h0 | h0
    · simp [h0]
    · have hs := toReal_pos' h0
      have hm := toReal_pos' (hμ y)
      have hp := toReal_pos' (hπ y)
      rw [div_one, Real.log_div hp.ne' hm.ne', Real.log_div hs.ne' hm.ne',
        Real.log_div hs.ne' hp.ne']
      ring
  rw [h, hsum]
  ring

/-- **The geometric mixture minimizes the weighted divergences.** Let $Y$ be a finite set of
responses, with a σ-algebra in which every singleton is measurable, $\mu$ and $\pi$ probability mass
functions on $Y$ with $\mu(y) > 0$ and $\pi(y) > 0$ for every $y$, and $\alpha$ a real number. Let
$\pi^\mu$ be their geometric mixture with weight $\alpha$, and let $\mathrm{KL}$ be the
Kullback–Leibler divergence of the laws on $Y$, taken as a real number. Then:

1. $\pi^\mu(y) = \pi(y)^{1 - \alpha} \mu(y)^{\alpha} \big/ \sum_{y'} \pi(y')^{1 - \alpha}
   \mu(y')^{\alpha}$ and $\pi^\mu(y) > 0$ for every $y$;
2. there is a real number $c$ such that, for every probability mass function $\sigma$ on $Y$,
   $\mathrm{KL}(\sigma \,\|\, \pi^\mu) = (1 - \alpha)\, \mathrm{KL}(\sigma \,\|\, \pi) +
   \alpha\, \mathrm{KL}(\sigma \,\|\, \mu) + c$;
3. $\sigma \mapsto (1 - \alpha)\, \mathrm{KL}(\sigma \,\|\, \pi) + \alpha\,
   \mathrm{KL}(\sigma \,\|\, \mu)$ is minimized over all probability mass functions on $Y$ exactly
   at $\sigma = \pi^\mu$.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 5)][munos2024nash]
(not read; unverified). Statements 2 and 3 are derived here. -/
theorem geometricMixture_spec {μ π : PMF Y} (hμ : ∀ y, μ y ≠ 0) (hπ : ∀ y, π y ≠ 0) (α : ℝ) :
    (∀ y, (geometricMixture μ α π y).toReal =
      (π y).toReal ^ (1 - α) * (μ y).toReal ^ α /
        ∑ y', (π y').toReal ^ (1 - α) * (μ y').toReal ^ α) ∧
    (∀ y, 0 < geometricMixture μ α π y) ∧
    (∃ c : ℝ, ∀ σ : PMF Y, (klDiv σ.toMeasure (geometricMixture μ α π).toMeasure).toReal =
      (1 - α) * (klDiv σ.toMeasure π.toMeasure).toReal +
        α * (klDiv σ.toMeasure μ.toMeasure).toReal + c) ∧
    ∀ σ : PMF Y, IsMinOn (fun ρ : PMF Y => (1 - α) * (klDiv ρ.toMeasure π.toMeasure).toReal +
        α * (klDiv ρ.toMeasure μ.toMeasure).toReal) Set.univ σ ↔ σ = geometricMixture μ α π := by
  obtain ⟨c, hc⟩ := exists_toReal_klDiv_geometricMixture hμ hπ α
  have hq := geometricMixture_ne_zero hμ α π
  refine ⟨geometricMixture_toReal hμ hπ α, fun y => pos_iff_ne_zero.2 (hq y), ⟨c, hc⟩,
    fun σ => ?_⟩
  have hval : ∀ ρ : PMF Y, (1 - α) * (klDiv ρ.toMeasure π.toMeasure).toReal +
      α * (klDiv ρ.toMeasure μ.toMeasure).toReal =
      (klDiv ρ.toMeasure (geometricMixture μ α π).toMeasure).toReal - c := fun ρ => by
    rw [hc ρ]; ring
  simp only [isMinOn_univ_iff, hval]
  constructor
  · intro h
    have h1 := h (geometricMixture μ α π)
    rw [klDiv_self, ENNReal.toReal_zero] at h1
    exact (toReal_klDiv_eq_zero_iff' hq).1
      (le_antisymm (by linarith) ENNReal.toReal_nonneg)
  · rintro rfl ρ
    rw [klDiv_self, ENNReal.toReal_zero]
    linarith [ENNReal.toReal_nonneg (a := klDiv ρ.toMeasure (geometricMixture μ α π).toMeasure)]

-- The divergence from the step: `KL(σ ‖ π') = KL(σ ‖ π^μ) - η 𝒫(σ ≻ π^μ) + c`.
private theorem exists_toReal_klDiv_nashMDStep (P : Y → Y → ℝ) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0)
    (τ η : ℝ) (π : PMF Y) :
    ∃ c : ℝ, ∀ σ : PMF Y, (klDiv σ.toMeasure (nashMDStep P μ τ η π).toMeasure).toReal =
      (klDiv σ.toMeasure (geometricMixture μ (η * τ) π).toMeasure).toReal -
        η * preference P σ (geometricMixture μ (η * τ) π) + c := by
  obtain ⟨c, hc⟩ := exists_toReal_klDiv_tilt (geometricMixture_ne_zero hμ (η * τ) π)
    (preferenceAgainst P (geometricMixture μ (η * τ) π)) η⁻¹
  refine ⟨c, fun σ => ?_⟩
  have h : (klDiv σ.toMeasure (nashMDStep P μ τ η π).toMeasure).toReal =
      (klDiv σ.toMeasure (geometricMixture μ (η * τ) π).toMeasure).toReal -
        ∑ y, (σ y).toReal * (preferenceAgainst P (geometricMixture μ (η * τ) π) y / η⁻¹) + c :=
    hc σ
  have hsum : ∑ y, (σ y).toReal * (preferenceAgainst P (geometricMixture μ (η * τ) π) y / η⁻¹) =
      η * preference P σ (geometricMixture μ (η * τ) π) := by
    rw [preference, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [div_inv_eq_mul]
    ring
  rw [h, hsum]

/-- **The Nash mirror descent step as a maximizer.** Let $Y$ be a finite set of responses, with a
σ-algebra in which every singleton is measurable, $P : Y \times Y \to \mathbb{R}$ a preference,
$\mu$ a reference probability mass function on $Y$ with $\mu(y) > 0$ for every $y$, and $\tau$ and
$\eta$ real numbers. For a probability mass function $\pi$ on $Y$, let $\pi^\mu$ be the geometric
mixture of $\pi$ and $\mu$ with weight $\eta \tau$, $\pi'$ the Nash mirror descent step from $\pi$,
$\mathcal{P}(\sigma \succ \pi^\mu) = \sum_{y, y'} \sigma(y)\, \pi^\mu(y')\, P(y, y')$, and
$\mathrm{KL}$ the Kullback–Leibler divergence of the laws on $Y$, finite here and taken as a real
number. Then:

1. $\pi'(y) > 0$ for every $y$;
2. $\pi'(y) = \pi^\mu(y) \exp(\eta\, \mathcal{P}(y \succ \pi^\mu)) \big/ \sum_{y'} \pi^\mu(y')
   \exp(\eta\, \mathcal{P}(y' \succ \pi^\mu))$ for every $y$;
3. $\sigma \mapsto \eta\, \mathcal{P}(\sigma \succ \pi^\mu) - \mathrm{KL}(\sigma \,\|\, \pi^\mu)$ is
   maximized over all probability mass functions on $Y$ exactly at $\sigma = \pi'$.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 5)][munos2024nash]
(not read; unverified). -/
theorem nashMDStep_spec (P : Y → Y → ℝ) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (τ η : ℝ) (π : PMF Y) :
    (∀ y, 0 < nashMDStep P μ τ η π y) ∧
    (∀ y, (nashMDStep P μ τ η π y).toReal =
      (geometricMixture μ (η * τ) π y).toReal *
          Real.exp (η * preferenceAgainst P (geometricMixture μ (η * τ) π) y) /
        ∑ y', (geometricMixture μ (η * τ) π y').toReal *
          Real.exp (η * preferenceAgainst P (geometricMixture μ (η * τ) π) y')) ∧
    ∀ σ : PMF Y, IsMaxOn (fun ρ : PMF Y => η * preference P ρ (geometricMixture μ (η * τ) π) -
        (klDiv ρ.toMeasure (geometricMixture μ (η * τ) π).toMeasure).toReal) Set.univ σ ↔
      σ = nashMDStep P μ τ η π := by
  obtain ⟨c, hc⟩ := exists_toReal_klDiv_nashMDStep P hμ τ η π
  have hs := nashMDStep_ne_zero P hμ τ η π
  refine ⟨fun y => pos_iff_ne_zero.2 (hs y), nashMDStep_toReal P μ τ η π, fun σ => ?_⟩
  have hval : ∀ ρ : PMF Y, η * preference P ρ (geometricMixture μ (η * τ) π) -
      (klDiv ρ.toMeasure (geometricMixture μ (η * τ) π).toMeasure).toReal =
      c - (klDiv ρ.toMeasure (nashMDStep P μ τ η π).toMeasure).toReal := fun ρ => by
    rw [hc ρ]; ring
  simp only [isMaxOn_univ_iff, hval]
  constructor
  · intro h
    have h1 := h (nashMDStep P μ τ η π)
    rw [klDiv_self, ENNReal.toReal_zero] at h1
    exact (toReal_klDiv_eq_zero_iff' hs).1 (le_antisymm (by linarith) ENNReal.toReal_nonneg)
  · rintro rfl ρ
    rw [klDiv_self, ENNReal.toReal_zero]
    linarith [ENNReal.toReal_nonneg (a := klDiv ρ.toMeasure (nashMDStep P μ τ η π).toMeasure)]

/-! ### Convergence -/

-- At the Nash equilibrium, the regularized preference over every policy is at least `1/2`.
private theorem half_le_regularizedPreference {P : Y → Y → ℝ}
    (hP : ∀ y y', P y y' + P y' y = 1) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {πstar : PMF Y} (hstar : bestResponse P μ τ πstar = πstar) (σ : PMF Y) :
    1 / 2 ≤ regularizedPreference P μ τ πstar σ := by
  have : Nonempty Y := ⟨πstar.support_nonempty.some⟩
  obtain ⟨π₀, -, -, -, hfix, -, hhalf⟩ := exists_nashEquilibrium hP hμ hτ
  rw [(hfix πstar).1 hstar]
  exact (hhalf π₀).2 rfl σ

/-- **One-step contraction of Nash mirror descent.** Let $Y$ be a finite set of responses, with a
σ-algebra in which every singleton is measurable, $P : Y \times Y \to \mathbb{R}$ a preference with
$P(y, y') \ge 0$ and $P(y, y') + P(y', y) = 1$ for all responses $y$ and $y'$ (so
$0 \le P \le 1$), $\mu$ a reference probability mass function on $Y$ with $\mu(y) > 0$ for every
$y$, $\tau > 0$ and $\eta \ge 0$ with $\eta \tau \le 1$. Let $\pi^\star$ be the Nash equilibrium of
the regularized preference game, that is, the probability mass function on $Y$ with
$T(\pi^\star) = \pi^\star$, where $T(\pi')(y) \propto \mu(y) \exp\bigl(\sum_{y'} \pi'(y')\, P(y, y')
/ \tau\bigr)$ is the best response. Let $\pi$ be a probability mass function on $Y$ with
$\pi(y) > 0$ for every $y$, and $\pi'$ the Nash mirror descent step from $\pi$ with step $\eta$:
$\pi'(y) \propto \pi^\mu(y) \exp(\eta \sum_{y'} \pi^\mu(y')\, P(y, y'))$, where
$\pi^\mu(y) \propto \pi(y)^{1 - \eta \tau} \mu(y)^{\eta \tau}$ is the geometric mixture. With
$\mathrm{KL}$ the Kullback–Leibler divergence of the laws on $Y$, finite here and taken as a real
number,

$$\mathrm{KL}(\pi^\star \,\|\, \pi') \le (1 - \eta \tau)\, \mathrm{KL}(\pi^\star \,\|\, \pi) +
  \eta\, (e^{\eta} - 1),$$

and, if moreover $\eta \le 1$,
$\mathrm{KL}(\pi^\star \,\|\, \pi') \le (1 - \eta \tau)\, \mathrm{KL}(\pi^\star \,\|\, \pi) +
2 \eta^2$.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 5)][munos2024nash]
(not read; unverified). The bound with $\eta (e^\eta - 1)$ and the hypothesis $\eta \le 1$ for
the constant $2$ are derived here. -/
theorem klDiv_nashMDStep_le {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (hP0 : ∀ y y', 0 ≤ P y y') {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ η : ℝ} (hτ : 0 < τ)
    (hη : 0 ≤ η) (hητ : η * τ ≤ 1) {πstar : PMF Y} (hstar : bestResponse P μ τ πstar = πstar)
    {π : PMF Y} (hπ : ∀ y, π y ≠ 0) :
    (klDiv πstar.toMeasure (nashMDStep P μ τ η π).toMeasure).toReal ≤
        (1 - η * τ) * (klDiv πstar.toMeasure π.toMeasure).toReal + η * (Real.exp η - 1) ∧
      (η ≤ 1 → (klDiv πstar.toMeasure (nashMDStep P μ τ η π).toMeasure).toReal ≤
        (1 - η * τ) * (klDiv πstar.toMeasure π.toMeasure).toReal + 2 * η ^ 2) := by
  obtain ⟨cs, hs⟩ := exists_toReal_klDiv_nashMDStep P hμ τ η π
  obtain ⟨cm, hm⟩ := exists_toReal_klDiv_geometricMixture hμ hπ (η * τ)
  set q := geometricMixture μ (η * τ) π with hq_def
  set π' := nashMDStep P μ τ η π with hπ'_def
  have h1 := hs πstar
  have h2 := hs π'
  rw [klDiv_self, ENNReal.toReal_zero] at h2
  have h3 := hm πstar
  have h4 := hm π'
  have h5 := half_le_regularizedPreference hP hμ hτ hstar π'
  unfold regularizedPreference at h5
  -- The preference terms, as a sum against `π' - q`.
  have hE : preference P πstar π' - 1 / 2 + preference P π' q - preference P πstar q =
      ∑ y, ((π' y).toReal - (q y).toReal) *
        (preferenceAgainst P q y - preferenceAgainst P πstar y) := by
    have e1 := preference_add_preference_swap hP π' πstar
    have e2 := preference_self hP q
    have e3 := preference_add_preference_swap hP q πstar
    have hsum : ∑ y, ((π' y).toReal - (q y).toReal) *
        (preferenceAgainst P q y - preferenceAgainst P πstar y) =
        preference P π' q - preference P π' πstar - preference P q q + preference P q πstar := by
      simp only [preference, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsum]
    linarith
  have hEle : ∑ y, ((π' y).toReal - (q y).toReal) *
      (preferenceAgainst P q y - preferenceAgainst P πstar y) ≤ Real.exp η - 1 := by
    calc _ ≤ ∑ y, (Real.exp η - 1) * (q y).toReal := Finset.sum_le_sum fun y _ => by
          have hab := abs_nashMDStep_sub_le hP hP0 μ τ hη π y
          have hh : |preferenceAgainst P q y - preferenceAgainst P πstar y| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [preferenceAgainst_nonneg hP0 q y,
              preferenceAgainst_le_one hP hP0 q y, preferenceAgainst_nonneg hP0 πstar y,
              preferenceAgainst_le_one hP hP0 πstar y]
          calc ((π' y).toReal - (q y).toReal) *
                (preferenceAgainst P q y - preferenceAgainst P πstar y)
              ≤ |((π' y).toReal - (q y).toReal) *
                (preferenceAgainst P q y - preferenceAgainst P πstar y)| := le_abs_self _
            _ = |(π' y).toReal - (q y).toReal| *
                |preferenceAgainst P q y - preferenceAgainst P πstar y| := abs_mul _ _
            _ ≤ |(π' y).toReal - (q y).toReal| * 1 :=
                mul_le_mul_of_nonneg_left hh (abs_nonneg _)
            _ ≤ (Real.exp η - 1) * (q y).toReal := by rw [mul_one]; exact hab
      _ = Real.exp η - 1 := by rw [← Finset.mul_sum, sum_toReal_eq_one', mul_one]
  have hA : η * (τ * ((klDiv πstar.toMeasure μ.toMeasure).toReal -
      (klDiv π'.toMeasure μ.toMeasure).toReal)) ≤ η * (preference P πstar π' - 1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hη
  have hB : η * (preference P πstar π' - 1 / 2 + preference P π' q - preference P πstar q) ≤
      η * (Real.exp η - 1) := mul_le_mul_of_nonneg_left (hE ▸ hEle) hη
  have hC : 0 ≤ (1 - η * τ) * (klDiv π'.toMeasure π.toMeasure).toReal :=
    mul_nonneg (by linarith) ENNReal.toReal_nonneg
  have hmain : (klDiv πstar.toMeasure π'.toMeasure).toReal ≤
      (1 - η * τ) * (klDiv πstar.toMeasure π.toMeasure).toReal + η * (Real.exp η - 1) := by
    nlinarith
  refine ⟨hmain, fun hη1 => ?_⟩
  have hexp : Real.exp η - 1 ≤ 2 * η := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := η) (by rw [abs_of_nonneg hη]; exact hη1)
    have h' := (abs_le.1 h).2
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hexp hη]

/-- **Last-iterate convergence of Nash mirror descent.** Let $Y$ be a finite set of responses,
with a σ-algebra in which every singleton is measurable, $P : Y \times Y \to \mathbb{R}$ a
preference with $P(y, y') \ge 0$ and $P(y, y') + P(y', y) = 1$ for all responses $y$ and $y'$, $\mu$
a reference probability mass function on $Y$ with $\mu(y) > 0$ for every $y$, and $\tau > 0$. Let
$\pi^\star$ be the Nash equilibrium of the regularized preference game, the probability mass
function on $Y$ fixed by the best response
$T(\pi')(y) \propto \mu(y) \exp\bigl(\sum_{y'} \pi'(y')\, P(y, y') / \tau\bigr)$, and let
$\pi_0$ be a probability mass function on $Y$ with $\pi_0(y) > 0$ for every $y$. For a step
$\eta$, let $(\pi_t)_{t \in \mathbb{N}}$ be Nash mirror descent started at $\pi_0$:
$\pi_{t+1}(y) \propto \pi_t^\mu(y) \exp(\eta \sum_{y'} \pi_t^\mu(y')\, P(y, y'))$, with
$\pi_t^\mu(y) \propto \pi_t(y)^{1 - \eta \tau} \mu(y)^{\eta \tau}$. Let $\mathrm{KL}$ be the
Kullback–Leibler divergence of the laws on $Y$, finite here and taken as a real number. Then:

1. if $0 \le \eta \le 1$ and $\eta \tau \le 1$, for every $T \in \mathbb{N}$,
   $\mathrm{KL}(\pi^\star \,\|\, \pi_T) \le
   (1 - \eta \tau)^T\, \mathrm{KL}(\pi^\star \,\|\, \pi_0) + 2 \eta / \tau$;
2. if $T \ge 1$ is a natural number with $\log T \le \tau T$, where $\log$ is the natural logarithm,
   and $\eta = \log T / (\tau T)$, then
   $\mathrm{KL}(\pi^\star \,\|\, \pi_T) \le \bigl(\mathrm{KL}(\pi^\star \,\|\, \pi_0) +
   2 \log T / \tau^2\bigr) / T$.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 5)][munos2024nash]
(not read; unverified). The explicit constants and the hypotheses $\eta \le 1$ and
$\log T \le \tau T$ are derived here. -/
theorem klDiv_nashMirrorDescent_le {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (hP0 : ∀ y y', 0 ≤ P y y') {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {πstar : PMF Y} (hstar : bestResponse P μ τ πstar = πstar) {π₀ : PMF Y}
    (hπ₀ : ∀ y, π₀ y ≠ 0) :
    (∀ η : ℝ, 0 ≤ η → η ≤ 1 → η * τ ≤ 1 → ∀ T : ℕ,
      (klDiv πstar.toMeasure (nashMirrorDescent P μ τ η π₀ T).toMeasure).toReal ≤
        (1 - η * τ) ^ T * (klDiv πstar.toMeasure π₀.toMeasure).toReal + 2 * η / τ) ∧
    ∀ T : ℕ, 1 ≤ T → Real.log T ≤ τ * T →
      (klDiv πstar.toMeasure
          (nashMirrorDescent P μ τ (Real.log T / (τ * T)) π₀ T).toMeasure).toReal ≤
        ((klDiv πstar.toMeasure π₀.toMeasure).toReal + 2 * Real.log T / τ ^ 2) / T := by
  have hgen : ∀ η : ℝ, 0 ≤ η → η ≤ 1 → η * τ ≤ 1 → ∀ T : ℕ,
      (klDiv πstar.toMeasure (nashMirrorDescent P μ τ η π₀ T).toMeasure).toReal ≤
        (1 - η * τ) ^ T * (klDiv πstar.toMeasure π₀.toMeasure).toReal + 2 * η / τ := by
    intro η hη hη1 hητ T
    induction T with
    | zero =>
      simp only [nashMirrorDescent, pow_zero, one_mul]
      have : 0 ≤ 2 * η / τ := div_nonneg (by linarith) hτ.le
      linarith
    | succ T ih =>
      have hstep := (klDiv_nashMDStep_le hP hP0 hμ hτ hη hητ hstar
        (nashMirrorDescent_ne_zero P hμ τ η hπ₀ T)).2 hη1
      have hk : (1 - η * τ) * (2 * η / τ) + 2 * η ^ 2 = 2 * η / τ := by
        field_simp
        ring
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - η * τ)
      change (klDiv πstar.toMeasure
          (nashMDStep P μ τ η (nashMirrorDescent P μ τ η π₀ T)).toMeasure).toReal ≤ _
      rw [pow_succ]
      nlinarith
  refine ⟨hgen, fun T hT hlog => ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  have hτT : 0 < τ * T := mul_pos hτ hTpos
  set η := Real.log T / (τ * T) with hη_def
  have hη : 0 ≤ η := div_nonneg hlog0 hτT.le
  have hη1 : η ≤ 1 := (div_le_one hτT).2 hlog
  have hητ : η * τ = Real.log T / T := by
    rw [hη_def]
    field_simp
  have hητ1 : η * τ ≤ 1 := by
    rw [hητ, div_le_one hTpos]
    linarith [Real.log_le_sub_one_of_pos hTpos]
  have h := hgen η hη hη1 hητ1 T
  have hpow : (1 - η * τ) ^ T ≤ 1 / T := by
    calc (1 - η * τ) ^ T ≤ Real.exp (-(η * τ)) ^ T :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) T
      _ = Real.exp (T * -(η * τ)) := (Real.exp_nat_mul _ T).symm
      _ = 1 / T := by
          rw [hητ, show (T : ℝ) * -(Real.log T / T) = -Real.log T by field_simp,
            Real.exp_neg,
            Real.exp_log hTpos, one_div]
  have hK := ENNReal.toReal_nonneg (a := klDiv πstar.toMeasure π₀.toMeasure)
  have h2 : 2 * η / τ = 2 * Real.log T / τ ^ 2 / T := by
    rw [hη_def]
    field_simp
  calc _ ≤ (1 - η * τ) ^ T * (klDiv πstar.toMeasure π₀.toMeasure).toReal + 2 * η / τ := h
    _ ≤ 1 / T * (klDiv πstar.toMeasure π₀.toMeasure).toReal + 2 * Real.log T / τ ^ 2 / T := by
        rw [h2]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hpow hK) _
    _ = _ := by ring

end Cslib.MachineLearning.PreferenceGame
