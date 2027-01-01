/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# The regularized preference game and its Nash equilibrium

Let `Y` be a finite type of responses and `P : Y → Y → ℝ` a preference, `P y y'` being the
probability that `y` is preferred to `y'`, with `P y y' + P y' y = 1`. For policies, that is,
probability mass functions `π` and `π'` on `Y`, the preference of `π` over `π'` is
`𝒫(π ≻ π') = ∑ y, ∑ y', π(y) π'(y') P(y, y')` (`preference`). For a reference policy `μ`
charging every response and `τ > 0`, the regularized preference is
`𝒫_τ(π ≻ π') = 𝒫(π ≻ π') - τ KL(π ‖ μ) + τ KL(π' ‖ μ)` (`regularizedPreference`), and the
regularized preference game is the two-player zero-sum game in which the first player chooses
`π` to maximize `𝒫_τ(π ≻ π')` and the second chooses `π'` to minimize it.

The best response to `π'` (`bestResponse`) is the optimal policy of KL-regularized reward
maximization (`KLRegularizedReward.optimalPolicy`) for the reward `y ↦ 𝒫(y ≻ π')`, the
reference `μ` and the coefficient `τ`: the tilt `T(π')(y) ∝ μ(y) exp (𝒫(y ≻ π') / τ)`. The
game has exactly one Nash equilibrium. It is symmetric, its common policy is the unique fixed
point of `T`, charges every response and has value `1/2`, and it is the only policy whose
regularized preference over every policy is at least `1/2`.

## Main results

* `regularizedPreference_antisymm`: `𝒫(π ≻ π') + 𝒫(π' ≻ π) = 1`, `𝒫(π ≻ π) = 1/2`, and the
  same identity for `𝒫_τ`.
* `bestResponse_spec`: the values of `T(π')`, the identity
  `𝒫_τ(π ≻ π') = 𝒫_τ(T(π') ≻ π') - τ KL(π ‖ T(π'))`, and `T(π')` as the unique maximizer.
* `exists_nashEquilibrium`: the unique Nash equilibrium and its properties.
* `averagedRegularizedPreference` and `isMaxOn_isMinOn_averagedRegularizedPreference_iff`: with
  prompts drawn from a law `ρ`, a pair of policies is a Nash equilibrium of the averaged game
  exactly when, at every prompt of positive probability, both policies are the fixed point of
  that prompt's best-response map.

## Implementation notes

The divergences are Mathlib's `klDiv` of the laws of the probability mass functions, taken as
real numbers; they are finite because `μ` and every best response charge every response. The
existence of a fixed point of `T` comes from Brouwer's theorem on the set of probability vectors
in `Y → ℝ` (`MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint`). No bound
`0 ≤ P ≤ 1` is used: only `P y y' + P y' y = 1`.

Public helpers: `preferenceAgainst`, `bestResponse`, `preference_add_preference_swap`,
`preference_self`, `regularizedPreference_add_swap`, `regularizedPreference_self`,
`toReal_klDiv_eq_zero_iff`, `bestResponse_ne_zero`, `regularizedPreference_eq_bestResponse_sub`,
`isMaxOn_iff_eq_bestResponse`, `isMinOn_iff_eq_bestResponse`, `eq_of_eq_bestResponse` and
`averagedRegularizedPreference_add_swap`.

## References

* [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash]
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame

open MeasureTheory InformationTheory KLRegularizedReward
open scoped ENNReal

variable {Y : Type*} [Fintype Y]

/-! ### Preferences between policies -/

-- The preference for the response `y` over the policy `π'`: `𝒫(y ≻ π') = ∑ y', π'(y') P(y, y')`.
@[nolint docBlame]
noncomputable def preferenceAgainst (P : Y → Y → ℝ) (π' : PMF Y) (y : Y) : ℝ :=
  ∑ y', (π' y').toReal * P y y'

/-- **Preference between two policies.** Let $Y$ be a finite set of responses and
$P : Y \times Y \to \mathbb{R}$ a preference, $P(y, y')$ being read as the probability that the
response $y$ is preferred to the response $y'$. For probability mass functions $\pi$ and $\pi'$
on $Y$ (policies), the preference of $\pi$ over $\pi'$ is

$$\mathcal{P}(\pi \succ \pi') = \sum_{y \in Y} \sum_{y' \in Y} \pi(y)\, \pi'(y')\, P(y, y'),$$

the probability that a response drawn from $\pi$ is preferred to an independent response drawn
from $\pi'$. No condition on $P$ is needed for the definition.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash]
(not read; unverified). -/
noncomputable def preference (P : Y → Y → ℝ) (π π' : PMF Y) : ℝ :=
  ∑ y, (π y).toReal * preferenceAgainst P π' y

-- The best response to `π'`: the optimal policy of KL-regularized reward maximization with one
-- prompt, the reward `y ↦ 𝒫(y ≻ π')`, the reference `μ` and the coefficient `τ`.
@[nolint docBlame]
noncomputable def bestResponse (P : Y → Y → ℝ) (μ : PMF Y) (τ : ℝ) (π' : PMF Y) : PMF Y :=
  optimalPolicy (fun q : Unit × Y => preferenceAgainst P π' q.2) (fun _ => μ) τ ()

private theorem sum_toReal_eq_one (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

private theorem preference_eq_sum (P : Y → Y → ℝ) (π π' : PMF Y) :
    preference P π π' = ∑ y, ∑ y', (π y).toReal * (π' y').toReal * P y y' := by
  unfold preference preferenceAgainst
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y' _ => by ring

-- `𝒫(π ≻ π') + 𝒫(π' ≻ π) = 1`.
theorem preference_add_preference_swap {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (π π' : PMF Y) : preference P π π' + preference P π' π = 1 := by
  have h2 : preference P π' π = ∑ y, ∑ y', (π y).toReal * (π' y').toReal * P y' y := by
    rw [preference_eq_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  rw [preference_eq_sum, h2, ← Finset.sum_add_distrib]
  calc ∑ y, (∑ y', (π y).toReal * (π' y').toReal * P y y' +
        ∑ y', (π y).toReal * (π' y').toReal * P y' y)
      = ∑ y, ∑ y', (π y).toReal * (π' y').toReal := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y' _ => by rw [← mul_add, hP, mul_one]
    _ = 1 := by rw [← Finset.sum_mul_sum, sum_toReal_eq_one, sum_toReal_eq_one, one_mul]

-- `𝒫(π ≻ π) = 1/2`.
theorem preference_self {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) (π : PMF Y) :
    preference P π π = 1 / 2 := by
  linarith [preference_add_preference_swap hP π π]

/-! ### The regularized preference -/

variable [MeasurableSpace Y]

/-- **Regularized preference between two policies.** Let $Y$ be a finite set of responses, with a
σ-algebra, $P : Y \times Y \to \mathbb{R}$ a preference,
$\mu$ a reference probability mass function on $Y$ and $\tau$ a real number. For probability mass
functions $\pi$ and $\pi'$ on $Y$, the regularized preference of $\pi$ over $\pi'$ is

$$\mathcal{P}_\tau(\pi \succ \pi') = \mathcal{P}(\pi \succ \pi')
  - \tau\, \mathrm{KL}(\pi \,\|\, \mu) + \tau\, \mathrm{KL}(\pi' \,\|\, \mu),$$

where $\mathcal{P}(\pi \succ \pi') = \sum_{y, y'} \pi(y)\, \pi'(y')\, P(y, y')$ is the preference of
$\pi$ over $\pi'$ and $\mathrm{KL}(p \,\|\, q)$ is the Kullback–Leibler divergence of the laws of
$p$ and $q$ on $Y$, taken as a real number, an infinite divergence being read as $0$. When
$\mu(y) > 0$ for every $y$ it is finite, and if moreover every singleton is measurable, it equals
$\sum_y p(y) \log (p(y) / \mu(y))$, with the natural logarithm and $0 \log 0 = 0$.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash]
(not read; unverified). -/
noncomputable def regularizedPreference (P : Y → Y → ℝ) (μ : PMF Y) (τ : ℝ) (π π' : PMF Y) :
    ℝ :=
  preference P π π' - τ * (klDiv π.toMeasure μ.toMeasure).toReal +
    τ * (klDiv π'.toMeasure μ.toMeasure).toReal

-- `𝒫_τ(π ≻ π') + 𝒫_τ(π' ≻ π) = 1`.
theorem regularizedPreference_add_swap {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (μ : PMF Y) (τ : ℝ) (π π' : PMF Y) :
    regularizedPreference P μ τ π π' + regularizedPreference P μ τ π' π = 1 := by
  unfold regularizedPreference
  linarith [preference_add_preference_swap hP π π']

-- `𝒫_τ(π ≻ π) = 1/2`.
theorem regularizedPreference_self {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (μ : PMF Y) (τ : ℝ) (π : PMF Y) : regularizedPreference P μ τ π π = 1 / 2 := by
  linarith [regularizedPreference_add_swap hP μ τ π π]

/-- **Antisymmetry of the regularized preference.** Let $Y$ be a finite set of responses, with a
σ-algebra, and $P : Y \times Y \to \mathbb{R}$ a preference
with $P(y, y') + P(y', y) = 1$ for all responses $y$ and $y'$. Let
$\mathcal{P}(\pi \succ \pi') = \sum_{y, y'} \pi(y)\, \pi'(y')\, P(y, y')$ be the preference of a
probability mass function $\pi$ on $Y$ over another, $\pi'$, and, for a reference probability mass
function $\mu$ on $Y$ and a real number $\tau$, let $\mathcal{P}_\tau(\pi \succ \pi') =
\mathcal{P}(\pi \succ \pi') - \tau\, \mathrm{KL}(\pi \,\|\, \mu) +
\tau\, \mathrm{KL}(\pi' \,\|\, \mu)$ be the regularized preference, with the Kullback–Leibler
divergences taken as real numbers. Then for all probability mass functions $\pi$ and $\pi'$ on
$Y$,

$$\mathcal{P}(\pi \succ \pi') + \mathcal{P}(\pi' \succ \pi) = 1, \qquad
  \mathcal{P}(\pi \succ \pi) = \tfrac12, \qquad
  \mathcal{P}_\tau(\pi \succ \pi') + \mathcal{P}_\tau(\pi' \succ \pi) = 1.$$

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash]
(not read; unverified). Only $P(y, y') + P(y', y) = 1$ is assumed here, not $0 \le P \le 1$;
this generality is derived here. -/
theorem regularizedPreference_antisymm {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (μ : PMF Y) (τ : ℝ) (π π' : PMF Y) :
    preference P π π' + preference P π' π = 1 ∧ preference P π π = 1 / 2 ∧
      regularizedPreference P μ τ π π' + regularizedPreference P μ τ π' π = 1 :=
  ⟨preference_add_preference_swap hP π π', preference_self hP π,
    regularizedPreference_add_swap hP μ τ π π'⟩

/-! ### The best response -/

variable [MeasurableSingletonClass Y]

omit [Fintype Y] in
private theorem klDiv_ne_top_of_ne_zero [Finite Y] {p q : PMF Y} (hq : ∀ y, q y ≠ 0) :
    klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
  klDiv_ne_top (toMeasure_absolutelyContinuous fun y h => absurd h (hq y)) Integrable.of_finite

omit [Fintype Y] in
/-- **The relative entropy to a law of full support vanishes only at that law.** Let $Y$ be a finite
set and $p$ and $q$ probability mass functions on $Y$ with $q(y) \ne 0$ for every $y$. Then
$\mathrm{KL}(p \,\|\, q)$, taken as a real number, is $0$ if and only if $p = q$.

Source: the equality case of the information inequality, as in Y. Polyanskiy and Y. Wu, *Information
Theory: From Coding to Learning*, Cambridge University Press, 2025, Theorem 2.3 (not read;
unverified); here for the relative entropy taken as a real number, which is finite since $q$ has
full support. -/
theorem toReal_klDiv_eq_zero_iff [Finite Y] {p q : PMF Y} (hq : ∀ y, q y ≠ 0) :
    (klDiv p.toMeasure q.toMeasure).toReal = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => by rw [h, klDiv_self, ENNReal.toReal_zero]⟩
  rcases (ENNReal.toReal_eq_zero_iff _).1 h with h0 | h0
  · exact PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 h0)
  · exact absurd h0 (klDiv_ne_top_of_ne_zero hq)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- A best response charges every response that the reference charges.
theorem bestResponse_ne_zero (P : Y → Y → ℝ) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (τ : ℝ)
    (π' : PMF Y) (y : Y) : bestResponse P μ τ π' y ≠ 0 := fun h =>
  hμ y ((optimalPolicy_eq_zero_iff _ _ τ () y).1 h)

-- The regularized preference through the partition function of the best response.
private theorem regularizedPreference_eq_log_sub {P : Y → Y → ℝ} {μ : PMF Y}
    (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : τ ≠ 0) (π π' : PMF Y) :
    regularizedPreference P μ τ π π' =
      τ * Real.log (partitionFunction (fun q : Unit × Y => preferenceAgainst P π' q.2)
          (fun _ => μ) τ ()) -
        τ * (klDiv π.toMeasure (bestResponse P μ τ π').toMeasure).toReal +
        τ * (klDiv π'.toMeasure μ.toMeasure).toReal := by
  have h : ∑ y, (π y).toReal * preferenceAgainst P π' y -
        τ * ∑ y, (π y).toReal * Real.log ((π y).toReal / (μ y).toReal) =
      τ * Real.log (partitionFunction (fun q : Unit × Y => preferenceAgainst P π' q.2)
          (fun _ => μ) τ ()) -
        τ * (klDiv π.toMeasure (bestResponse P μ τ π').toMeasure).toReal :=
    sub_eq_log_partitionFunction_sub_klDiv (fun q : Unit × Y => preferenceAgainst P π' q.2)
      (fun _ => μ) hτ () (δ := π) fun y hy => absurd hy (hμ y)
  have hkl : (klDiv π.toMeasure μ.toMeasure).toReal =
      ∑ y, (π y).toReal * Real.log ((π y).toReal / (μ y).toReal) :=
    toReal_klDiv_toMeasure fun y hy => absurd hy (hμ y)
  unfold regularizedPreference preference
  rw [hkl]
  linarith

-- `𝒫_τ(π ≻ π') = 𝒫_τ(T(π') ≻ π') - τ KL(π ‖ T(π'))`.
theorem regularizedPreference_eq_bestResponse_sub (P : Y → Y → ℝ) {μ : PMF Y}
    (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : τ ≠ 0) (π π' : PMF Y) :
    regularizedPreference P μ τ π π' =
      regularizedPreference P μ τ (bestResponse P μ τ π') π' -
        τ * (klDiv π.toMeasure (bestResponse P μ τ π').toMeasure).toReal := by
  rw [regularizedPreference_eq_log_sub hμ hτ π π',
    regularizedPreference_eq_log_sub hμ hτ (bestResponse P μ τ π') π', klDiv_self,
    ENNReal.toReal_zero]
  ring

-- `T(π')` is the unique maximizer of `π ↦ 𝒫_τ(π ≻ π')`.
theorem isMaxOn_iff_eq_bestResponse {P : Y → Y → ℝ} {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ}
    (hτ : 0 < τ) (π π' : PMF Y) :
    IsMaxOn (fun σ => regularizedPreference P μ τ σ π') Set.univ π ↔
      π = bestResponse P μ τ π' := by
  simp only [isMaxOn_univ_iff]
  constructor
  · intro h
    have h1 := h (bestResponse P μ τ π')
    have hid := regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' π π'
    have hk : (klDiv π.toMeasure (bestResponse P μ τ π').toMeasure).toReal = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      linarith [mul_pos hτ hpos]
    exact (toReal_klDiv_eq_zero_iff (bestResponse_ne_zero P hμ τ π')).1 hk
  · rintro rfl σ
    have hid := regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' σ π'
    have := mul_nonneg hτ.le
      (ENNReal.toReal_nonneg (a := klDiv σ.toMeasure (bestResponse P μ τ π').toMeasure))
    linarith

omit [MeasurableSingletonClass Y] in
-- Minimizing `π' ↦ 𝒫_τ(π ≻ π')` is maximizing `π' ↦ 𝒫_τ(π' ≻ π)`.
private theorem isMinOn_iff_isMaxOn_swap {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (μ : PMF Y) (τ : ℝ) (π π' : PMF Y) :
    IsMinOn (fun σ => regularizedPreference P μ τ π σ) Set.univ π' ↔
      IsMaxOn (fun σ => regularizedPreference P μ τ σ π) Set.univ π' := by
  simp only [isMinOn_univ_iff, isMaxOn_univ_iff]
  refine forall_congr' fun σ => ?_
  have h1 := regularizedPreference_add_swap hP μ τ π σ
  have h2 := regularizedPreference_add_swap hP μ τ π π'
  constructor <;> intro h <;> linarith

-- `T(π)` is the unique minimizer of `π' ↦ 𝒫_τ(π ≻ π')`.
theorem isMinOn_iff_eq_bestResponse {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ) (π π' : PMF Y) :
    IsMinOn (fun σ => regularizedPreference P μ τ π σ) Set.univ π' ↔
      π' = bestResponse P μ τ π := by
  rw [isMinOn_iff_isMaxOn_swap hP μ τ π π', isMaxOn_iff_eq_bestResponse hμ hτ]

/-- **Best response in the regularized preference game.** Let $Y$ be a finite set of responses,
with a σ-algebra in which every singleton is measurable, $P : Y \times Y \to \mathbb{R}$ a
preference, $\mu$ a reference probability mass function on $Y$ with $\mu(y) > 0$ for every $y$,
and $\tau > 0$. For probability mass functions $\pi$ and $\pi'$ on $Y$ let
$\mathcal{P}(y \succ \pi') = \sum_{y'} \pi'(y')\, P(y, y')$ and
$\mathcal{P}_\tau(\pi \succ \pi') = \sum_{y} \pi(y)\, \mathcal{P}(y \succ \pi') -
\tau\, \mathrm{KL}(\pi \,\|\, \mu) + \tau\, \mathrm{KL}(\pi' \,\|\, \mu)$, where
$\mathrm{KL}(p \,\|\, q)$ is the Kullback–Leibler divergence of the laws of $p$ and $q$ on $Y$,
taken as a real number. For a probability mass function $\pi'$, let $T(\pi')$ be the optimal
policy of KL-regularized reward maximization with one prompt, the reward
$y \mapsto \mathcal{P}(y \succ \pi')$, the reference $\mu$ and the coefficient $\tau$. Then:

1. $T(\pi')(y) = \mu(y) \exp(\mathcal{P}(y \succ \pi') / \tau) \big/
   \sum_{y''} \mu(y'') \exp(\mathcal{P}(y'' \succ \pi') / \tau)$ for every $y$;
2. for every probability mass function $\pi$ on $Y$,
   $\mathcal{P}_\tau(\pi \succ \pi') = \mathcal{P}_\tau(T(\pi') \succ \pi') -
   \tau\, \mathrm{KL}(\pi \,\|\, T(\pi'))$, where this divergence is finite;
3. $\pi$ maximizes $\sigma \mapsto \mathcal{P}_\tau(\sigma \succ \pi')$ over all probability mass
   functions on $Y$ if and only if $\pi = T(\pi')$, so $T(\pi')$ is its unique maximizer;
4. $T(\pi')(y) > 0$ for every $y$.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash]
(not read; unverified). No condition on $P$ is assumed here; this generality is derived here. -/
theorem bestResponse_spec {P : Y → Y → ℝ} {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ}
    (hτ : 0 < τ) (π' : PMF Y) :
    bestResponse P μ τ π' =
        optimalPolicy (fun q : Unit × Y => preferenceAgainst P π' q.2) (fun _ => μ) τ () ∧
      (∀ y, (bestResponse P μ τ π' y).toReal =
        (μ y).toReal * Real.exp (preferenceAgainst P π' y / τ) /
          ∑ y'', (μ y'').toReal * Real.exp (preferenceAgainst P π' y'' / τ)) ∧
      (∀ π, regularizedPreference P μ τ π π' =
        regularizedPreference P μ τ (bestResponse P μ τ π') π' -
          τ * (klDiv π.toMeasure (bestResponse P μ τ π').toMeasure).toReal) ∧
      (∀ π : PMF Y, klDiv π.toMeasure (bestResponse P μ τ π').toMeasure ≠ ⊤) ∧
      (∀ π, IsMaxOn (fun σ => regularizedPreference P μ τ σ π') Set.univ π ↔
        π = bestResponse P μ τ π') ∧
      ∀ y, 0 < bestResponse P μ τ π' y :=
  ⟨rfl, fun y => optimalPolicy_toReal _ _ τ () y,
    fun π => regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' π π',
    fun _ => klDiv_ne_top_of_ne_zero (bestResponse_ne_zero P hμ τ π'),
    fun π => isMaxOn_iff_eq_bestResponse hμ hτ π π',
    fun y => pos_iff_ne_zero.2 (bestResponse_ne_zero P hμ τ π' y)⟩

/-! ### The Nash equilibrium -/

-- If `π = T(π')` and `π' = T(π)`, then `π = π'`.
theorem eq_of_eq_bestResponse {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) {μ : PMF Y}
    (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ) {π π' : PMF Y} (h₁ : π = bestResponse P μ τ π')
    (h₂ : π' = bestResponse P μ τ π) : π = π' := by
  have e₁ := regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' π' π'
  have e₂ := regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' π π
  rw [← h₁, regularizedPreference_self hP μ τ π'] at e₁
  rw [← h₂, regularizedPreference_self hP μ τ π] at e₂
  have hsw := regularizedPreference_add_swap hP μ τ π π'
  have k₁ := mul_nonneg hτ.le (ENNReal.toReal_nonneg (a := klDiv π'.toMeasure π.toMeasure))
  have hk : (klDiv π.toMeasure π'.toMeasure).toReal = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    linarith [mul_pos hτ hpos]
  refine (toReal_klDiv_eq_zero_iff fun y => ?_).1 hk
  rw [h₂]
  exact bestResponse_ne_zero P hμ τ π y

-- Two fixed points of `T` are equal.
private theorem eq_of_bestResponse_eq_self {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ) {π₁ π₂ : PMF Y}
    (h₁ : bestResponse P μ τ π₁ = π₁) (h₂ : bestResponse P μ τ π₂ = π₂) : π₁ = π₂ := by
  have e₁ := regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' π₂ π₁
  have e₂ := regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' π₁ π₂
  rw [h₁, regularizedPreference_self hP μ τ π₁] at e₁
  rw [h₂, regularizedPreference_self hP μ τ π₂] at e₂
  have hsw := regularizedPreference_add_swap hP μ τ π₁ π₂
  have k₁ := mul_nonneg hτ.le (ENNReal.toReal_nonneg (a := klDiv π₂.toMeasure π₁.toMeasure))
  have hk : (klDiv π₁.toMeasure π₂.toMeasure).toReal = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    linarith [mul_pos hτ hpos]
  refine (toReal_klDiv_eq_zero_iff fun y => ?_).1 hk
  rw [← h₂]
  exact bestResponse_ne_zero P hμ τ π₂ y

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The probability vectors in `Y → ℝ`.
private def probabilityVectors : Set (Y → ℝ) := {w | (∀ y, 0 ≤ w y) ∧ ∑ y, w y = 1}

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem isCompact_probabilityVectors : IsCompact (probabilityVectors : Set (Y → ℝ)) := by
  have hclosed : IsClosed (probabilityVectors : Set (Y → ℝ)) := by
    have h₁ : IsClosed {w : Y → ℝ | ∀ y, 0 ≤ w y} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)
    have h₂ : IsClosed {w : Y → ℝ | ∑ y, w y = 1} :=
      isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const
    exact h₁.inter h₂
  refine (isCompact_Icc (a := (0 : Y → ℝ)) (b := 1)).of_isClosed_subset hclosed fun w hw => ?_
  exact ⟨fun y => hw.1 y,
    fun y => (Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ y)).trans_eq hw.2⟩

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem convex_probabilityVectors : Convex ℝ (probabilityVectors : Set (Y → ℝ)) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun y => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu.1 y)) (mul_nonneg hb (hv.1 y))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu.2, hv.2, mul_one, hab]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The weights of the tilt of `μ` by a vector `w`: `μ(y) exp ((∑ y', w(y') P(y, y')) / τ)`.
private noncomputable def tiltWeight (P : Y → Y → ℝ) (μ : PMF Y) (τ : ℝ) (w : Y → ℝ) (y : Y) :
    ℝ :=
  (μ y).toReal * Real.exp ((∑ y', w y' * P y y') / τ)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem tiltWeight_pos (P : Y → Y → ℝ) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (τ : ℝ)
    (w : Y → ℝ) (y : Y) : 0 < tiltWeight P μ τ w y :=
  mul_pos (ENNReal.toReal_pos (hμ y) (PMF.apply_ne_top _ _)) (Real.exp_pos _)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The tilt of `μ` by a vector `w`, normalized.
private noncomputable def tiltMap (P : Y → Y → ℝ) (μ : PMF Y) (τ : ℝ) (w : Y → ℝ) (y : Y) : ℝ :=
  tiltWeight P μ τ w y / ∑ y'', tiltWeight P μ τ w y''

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The best response has a fixed point, by Brouwer's theorem.
private theorem exists_bestResponse_eq_self [Nonempty Y] (P : Y → Y → ℝ) {μ : PMF Y}
    (hμ : ∀ y, μ y ≠ 0) (τ : ℝ) : ∃ π : PMF Y, bestResponse P μ τ π = π := by
  have hZ : ∀ w, 0 < ∑ y, tiltWeight P μ τ w y := fun w =>
    Finset.sum_pos (fun y _ => tiltWeight_pos P hμ τ w y) Finset.univ_nonempty
  have hweight : ∀ y, Continuous fun w : Y → ℝ => tiltWeight P μ τ w y := fun y =>
    continuous_const.mul (Real.continuous_exp.comp ((continuous_finsetSum _
      fun y' _ => (continuous_apply y').mul continuous_const).div_const τ))
  have hf : Continuous (tiltMap P μ τ) := continuous_pi fun y =>
    (hweight y).div (continuous_finsetSum _ fun y'' _ => hweight y'') fun w => (hZ w).ne'
  have hne : (probabilityVectors : Set (Y → ℝ)).Nonempty := by
    refine ⟨fun _ => 1 / Fintype.card Y, fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
    change ∑ _y : Y, 1 / (Fintype.card Y : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  have hmaps : Set.MapsTo (tiltMap P μ τ) probabilityVectors probabilityVectors := fun w _ =>
    ⟨fun y => (div_pos (tiltWeight_pos P hμ τ w y) (hZ w)).le, by
      simp only [tiltMap]
      rw [← Finset.sum_div, div_self (hZ w).ne']⟩
  obtain ⟨w, hw, hfw⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    isCompact_probabilityVectors convex_probabilityVectors hne hf.continuousOn hmaps
  let π : PMF Y := PMF.ofFintype (fun y => ENNReal.ofReal (w y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hw.1 y, hw.2, ENNReal.ofReal_one])
  have hπ : ∀ y, (π y).toReal = w y := fun y => by
    simp only [π, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw.1 y)]
  have hpa : ∀ y, preferenceAgainst P π y = ∑ y', w y' * P y y' := fun y => by
    simp only [preferenceAgainst, hπ]
  refine ⟨π, PMF.ext fun y => ?_⟩
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  rw [bestResponse, optimalPolicy_toReal, hπ, ← congrFun hfw y]
  simp only [tiltMap, tiltWeight, partitionFunction, hpa]

/-- **Nash equilibrium of the regularized preference game.** Let $Y$ be a finite nonempty set of
responses, with a σ-algebra in which every singleton is measurable, $P : Y \times Y \to \mathbb{R}$
a preference with $P(y, y') + P(y', y) = 1$ for all responses $y$ and $y'$, $\mu$ a reference
probability mass function on $Y$ with $\mu(y) > 0$ for every $y$, and $\tau > 0$. For probability
mass functions $\pi$ and $\pi'$ on $Y$ let
$\mathcal{P}_\tau(\pi \succ \pi') = \sum_{y, y'} \pi(y)\, \pi'(y')\, P(y, y') -
\tau\, \mathrm{KL}(\pi \,\|\, \mu) + \tau\, \mathrm{KL}(\pi' \,\|\, \mu)$ be the regularized
preference, where $\mathrm{KL}$ is the Kullback–Leibler divergence of the laws on $Y$, finite here,
and let $T(\pi')$ be the probability mass function
$T(\pi')(y) \propto \mu(y) \exp\bigl(\sum_{y'} \pi'(y')\, P(y, y') / \tau\bigr)$, the best response
to $\pi'$. There is a probability mass function $\pi^\ast$ on $Y$ such that:

1. a pair $(\pi, \pi')$ of probability mass functions on $Y$ is a Nash equilibrium of the game,
   that is, $\pi$ maximizes $\sigma \mapsto \mathcal{P}_\tau(\sigma \succ \pi')$ and $\pi'$
   minimizes $\sigma \mapsto \mathcal{P}_\tau(\pi \succ \sigma)$ over all probability mass
   functions on $Y$, if and only if $\pi = \pi' = \pi^\ast$; so the game has exactly one Nash
   equilibrium, and it is symmetric;
2. $\mathcal{P}_\tau(\pi^\ast \succ \pi^\ast) = \tfrac12$;
3. $T(\pi^\ast) = \pi^\ast$, and $\pi^\ast$ is the only probability mass function $\pi$ with
   $T(\pi) = \pi$;
4. $\pi^\ast(y) > 0$ for every $y$;
5. $\pi^\ast$ is the only probability mass function $\pi$ with
   $\mathcal{P}_\tau(\pi \succ \sigma) \ge \tfrac12$ for every probability mass function $\sigma$.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash]
(not read; unverified). Only $P(y, y') + P(y', y) = 1$ is assumed here, not $0 \le P \le 1$;
this generality is derived here. -/
theorem exists_nashEquilibrium [Nonempty Y] {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ πstar : PMF Y,
      (∀ π π' : PMF Y,
        (IsMaxOn (fun σ => regularizedPreference P μ τ σ π') Set.univ π ∧
          IsMinOn (fun σ => regularizedPreference P μ τ π σ) Set.univ π') ↔
          π = πstar ∧ π' = πstar) ∧
      regularizedPreference P μ τ πstar πstar = 1 / 2 ∧
      bestResponse P μ τ πstar = πstar ∧
      (∀ π, bestResponse P μ τ π = π ↔ π = πstar) ∧
      (∀ y, 0 < πstar y) ∧
      ∀ π, (∀ σ, 1 / 2 ≤ regularizedPreference P μ τ π σ) ↔ π = πstar := by
  obtain ⟨πs, hfix⟩ := exists_bestResponse_eq_self P hμ τ
  have huniq : ∀ π, bestResponse P μ τ π = π → π = πs := fun π hπ =>
    eq_of_bestResponse_eq_self hP hμ hτ hπ hfix
  have hπs : ∀ y, πs y ≠ 0 := fun y => by
    rw [← hfix]
    exact bestResponse_ne_zero P hμ τ πs y
  refine ⟨πs, fun π π' => ?_, regularizedPreference_self hP μ τ πs, hfix,
    fun π => ⟨huniq π, fun h => by rw [h]; exact hfix⟩, fun y => pos_iff_ne_zero.2 (hπs y),
    fun π => ?_⟩
  · rw [isMaxOn_iff_eq_bestResponse hμ hτ, isMinOn_iff_eq_bestResponse hP hμ hτ]
    constructor
    · rintro ⟨h₁, h₂⟩
      have heq : π = π' := eq_of_eq_bestResponse hP hμ hτ h₁ h₂
      have hfixπ : bestResponse P μ τ π = π := by
        rw [heq] at h₁ ⊢
        exact h₁.symm
      exact ⟨huniq π hfixπ, by rw [← heq]; exact huniq π hfixπ⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hfix.symm, hfix.symm⟩
  · constructor
    · intro h
      have h₁ := h πs
      have hid := regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' π πs
      rw [hfix, regularizedPreference_self hP μ τ πs] at hid
      have hk : (klDiv π.toMeasure πs.toMeasure).toReal = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        linarith [mul_pos hτ hpos]
      exact (toReal_klDiv_eq_zero_iff hπs).1 hk
    · intro hπ σ
      rw [hπ]
      have hid := regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' σ πs
      rw [hfix, regularizedPreference_self hP μ τ πs] at hid
      have hsw := regularizedPreference_add_swap hP μ τ πs σ
      have := mul_nonneg hτ.le (ENNReal.toReal_nonneg (a := klDiv σ.toMeasure πs.toMeasure))
      linarith

/-! ### Prompts -/

variable {X : Type*} [Fintype X]

/-- **Prompt-averaged regularized preference.** Let $X$ and $Y$ be finite sets of prompts and
responses, $Y$ with a σ-algebra, $\rho$ a probability mass function on $X$,
$P_x : Y \times Y \to \mathbb{R}$ a preference at each prompt $x$, $\mu$ a reference policy, a map
assigning to each prompt $x$ a probability mass function $\mu(\cdot \mid x)$ on $Y$, and $\tau$ a
real number. For policies $\pi$ and $\pi'$, maps assigning
to each prompt $x$ probability mass functions $\pi(\cdot \mid x)$ and $\pi'(\cdot \mid x)$ on $Y$,
the prompt-averaged regularized preference of $\pi$ over $\pi'$ is

$$\mathcal{P}_\tau(\pi \succ \pi') = \sum_{x \in X} \rho(x)\, \Bigl(\sum_{y, y'}
  \pi(y \mid x)\, \pi'(y' \mid x)\, P_x(y, y')
  - \tau\, \mathrm{KL}\bigl(\pi(\cdot \mid x) \,\|\, \mu(\cdot \mid x)\bigr)
  + \tau\, \mathrm{KL}\bigl(\pi'(\cdot \mid x) \,\|\, \mu(\cdot \mid x)\bigr)\Bigr),$$

where $\mathrm{KL}$ is the Kullback–Leibler divergence of the laws on $Y$, taken as a real number,
an infinite divergence being read as $0$. When $\mu(y \mid x) > 0$ for every $y$ it is finite.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash]
(not read; unverified). -/
noncomputable def averagedRegularizedPreference (ρ : PMF X) (P : X → Y → Y → ℝ) (μ : X → PMF Y)
    (τ : ℝ) (π π' : X → PMF Y) : ℝ :=
  ∑ x, (ρ x).toReal * regularizedPreference (P x) (μ x) τ (π x) (π' x)

omit [MeasurableSingletonClass Y] in
-- `𝒫_τ(π ≻ π') + 𝒫_τ(π' ≻ π) = 1` for the prompt-averaged regularized preference.
theorem averagedRegularizedPreference_add_swap (ρ : PMF X) {P : X → Y → Y → ℝ}
    (hP : ∀ x y y', P x y y' + P x y' y = 1) (μ : X → PMF Y) (τ : ℝ) (π π' : X → PMF Y) :
    averagedRegularizedPreference ρ P μ τ π π' + averagedRegularizedPreference ρ P μ τ π' π =
      1 := by
  unfold averagedRegularizedPreference
  rw [← Finset.sum_add_distrib]
  calc ∑ x, ((ρ x).toReal * regularizedPreference (P x) (μ x) τ (π x) (π' x) +
        (ρ x).toReal * regularizedPreference (P x) (μ x) τ (π' x) (π x))
      = ∑ x, (ρ x).toReal := Finset.sum_congr rfl fun x _ => by
        rw [← mul_add, regularizedPreference_add_swap (hP x), mul_one]
    _ = 1 := sum_toReal_eq_one ρ

omit [Fintype Y] in
-- A weighted sum of functions of the coordinates is maximized at `π` exactly when every
-- coordinate of positive weight is maximized.
private theorem isMaxOn_sum_iff {Z : Type*} (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (g : X → Z → ℝ)
    (π : X → Z) :
    IsMaxOn (fun σ : X → Z => ∑ x, w x * g x (σ x)) Set.univ π ↔
      ∀ x, 0 < w x → IsMaxOn (g x) Set.univ (π x) := by
  classical
  simp only [isMaxOn_univ_iff]
  constructor
  · intro h x hx z
    have h₁ := h (Function.update π x z)
    have hsplit : ∑ x', w x' * g x' (Function.update π x z x') -
        ∑ x', w x' * g x' (π x') = w x * (g x z - g x (π x)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
      · simp only [Function.update_self]
        ring
      · intro b _ hb
        simp only [Function.update_of_ne hb, sub_self]
      · intro hx'
        exact absurd (Finset.mem_univ x) hx'
    by_contra hlt
    have := mul_pos hx (sub_pos.2 (lt_of_not_ge hlt))
    linarith
  · intro h σ
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (hw x).lt_or_eq with hx | hx
    · exact mul_le_mul_of_nonneg_left (h x hx (σ x)) (hw x)
    · rw [← hx, zero_mul, zero_mul]

/-- **Nash equilibria of the prompt-averaged regularized preference game.** Let $X$ and $Y$ be
finite sets of prompts and responses, $Y$ with a σ-algebra in which every singleton is measurable,
$\rho$ a probability mass function on $X$, $P_x : Y \times Y \to \mathbb{R}$ a
preference at each prompt $x$ with $P_x(y, y') + P_x(y', y) = 1$ for all responses $y$ and $y'$,
$\mu$ a reference policy, a map assigning to each prompt $x$ a probability mass function
$\mu(\cdot \mid x)$ on $Y$ with $\mu(y \mid x) > 0$ for every $y$, and $\tau > 0$. Let
$\mathcal{P}_\tau(\pi \succ \pi')$ be the prompt-averaged regularized preference of a policy $\pi$
over a policy $\pi'$, policies being maps assigning to each prompt a probability mass function on
$Y$:
$\sum_x \rho(x) \bigl(\sum_{y, y'} \pi(y \mid x)\, \pi'(y' \mid x)\, P_x(y, y') -
\tau\, \mathrm{KL}(\pi(\cdot \mid x) \,\|\, \mu(\cdot \mid x)) +
\tau\, \mathrm{KL}(\pi'(\cdot \mid x) \,\|\, \mu(\cdot \mid x))\bigr)$, with the
Kullback–Leibler divergences of the laws on $Y$, finite here. At each prompt $x$ let $T_x$ be the
best response of that prompt's game,
$T_x(\sigma)(y) \propto \mu(y \mid x) \exp\bigl(\sum_{y'} \sigma(y')\, P_x(y, y') / \tau\bigr)$ for
a probability mass function $\sigma$ on $Y$. Then $\pi$ maximizes
$\sigma \mapsto \mathcal{P}_\tau(\sigma \succ \pi')$ and $\pi'$ minimizes
$\sigma \mapsto \mathcal{P}_\tau(\pi \succ \sigma)$ over all policies if and only if, at every
prompt $x$ with $\rho(x) > 0$, $\pi(\cdot \mid x) = \pi'(\cdot \mid x)$ and
$T_x(\pi(\cdot \mid x)) = \pi(\cdot \mid x)$. Prompts with $\rho(x) = 0$ are unconstrained.

Source: [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash]
(not read; unverified). Only $P_x(y, y') + P_x(y', y) = 1$ is assumed here, not
$0 \le P_x \le 1$; this generality is derived here. -/
theorem isMaxOn_isMinOn_averagedRegularizedPreference_iff (ρ : PMF X) {P : X → Y → Y → ℝ}
    (hP : ∀ x y y', P x y y' + P x y' y = 1) {μ : X → PMF Y} (hμ : ∀ x y, μ x y ≠ 0) {τ : ℝ}
    (hτ : 0 < τ) (π π' : X → PMF Y) :
    (IsMaxOn (fun σ => averagedRegularizedPreference ρ P μ τ σ π') Set.univ π ∧
        IsMinOn (fun σ => averagedRegularizedPreference ρ P μ τ π σ) Set.univ π') ↔
      ∀ x, 0 < ρ x → π x = π' x ∧ bestResponse (P x) (μ x) τ (π x) = π x := by
  have hw : ∀ x, 0 ≤ (ρ x).toReal := fun _ => ENNReal.toReal_nonneg
  have hpos : ∀ x, 0 < (ρ x).toReal ↔ 0 < ρ x := fun x =>
    ⟨fun h => ENNReal.toReal_pos_iff.1 h |>.1, fun h => ENNReal.toReal_pos h.ne' (ρ.apply_ne_top x)⟩
  have hmin : IsMinOn (fun σ => averagedRegularizedPreference ρ P μ τ π σ) Set.univ π' ↔
      IsMaxOn (fun σ => averagedRegularizedPreference ρ P μ τ σ π) Set.univ π' := by
    simp only [isMinOn_univ_iff, isMaxOn_univ_iff]
    refine forall_congr' fun σ => ?_
    have h₁ := averagedRegularizedPreference_add_swap ρ hP μ τ π σ
    have h₂ := averagedRegularizedPreference_add_swap ρ hP μ τ π π'
    constructor <;> intro h <;> linarith
  have hmax₁ := isMaxOn_sum_iff (fun x => (ρ x).toReal) hw
    (fun x σx => regularizedPreference (P x) (μ x) τ σx (π' x)) π
  have hmax₂ := isMaxOn_sum_iff (fun x => (ρ x).toReal) hw
    (fun x σx => regularizedPreference (P x) (μ x) τ σx (π x)) π'
  rw [hmin]
  unfold averagedRegularizedPreference
  rw [hmax₁, hmax₂]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    have e₁ := (isMaxOn_iff_eq_bestResponse (hμ x) hτ _ _).1 (h₁ x ((hpos x).2 hx))
    have e₂ := (isMaxOn_iff_eq_bestResponse (hμ x) hτ _ _).1 (h₂ x ((hpos x).2 hx))
    have heq := eq_of_eq_bestResponse (hP x) (hμ x) hτ e₁ e₂
    refine ⟨heq, ?_⟩
    rw [← e₂, heq]
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨heq, hfix⟩ := h x ((hpos x).1 hx)
      refine (isMaxOn_iff_eq_bestResponse (hμ x) hτ _ _).2 ?_
      rw [← heq, hfix]
    · obtain ⟨heq, hfix⟩ := h x ((hpos x).1 hx)
      refine (isMaxOn_iff_eq_bestResponse (hμ x) hτ _ _).2 ?_
      rw [← heq, hfix]

end Cslib.MachineLearning.PreferenceGame
