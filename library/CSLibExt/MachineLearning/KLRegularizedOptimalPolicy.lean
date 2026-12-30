/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedReward
public import CSLibExt.MachineLearning.RewardEquivalence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym

/-!
# The optimal policy of KL-regularized reward maximization

Let `X` and `Y` be finite types of prompts and responses, `r : X × Y → ℝ` a reward, `π_ref` a
reference policy and `β > 0`. For each prompt `x`, the partition function
`Z(x) = ∑ y, π_ref(y | x) exp (r(x, y) / β)` is positive, and the tilted policy
`π_r(y | x) = π_ref(y | x) exp (r(x, y) / β) / Z(x)` is a distribution on responses. For every
response distribution `δ`, the objective at `x` (`promptObjective`) satisfies

`∑ y, δ(y) r(x, y) - β KL(δ ‖ π_ref(· | x)) = β log Z(x) - β KL(δ ‖ π_r(· | x))`

in `[-∞, ∞)`, so `π_r(· | x)` is its unique maximizer, with value `β log Z(x)`, and a policy
maximizes the KL-regularized reward objective `J_β` (`objective`) exactly when it agrees with
`π_r` at every prompt of positive probability. Rewards that differ by a function of the prompt
give the same tilted policy.

## Main results

* `optimalPolicy_spec`: the identity, the unique maximizer at each prompt, the maximizers of
  `J_β`, and the supports.
* `optimalPolicy_eq_of_rewardSetoid`: equivalent rewards (`rewardSetoid`) give the same tilted
  policy.

## Implementation notes

`partitionFunction` and `optimalPolicy` are defined for every real `β`; with Lean's convention
`t / 0 = 0`, `β = 0` gives `π_r = π_ref`. The identity and the maximizers need `β > 0`; the
invariance under equivalent rewards holds for every `β`. For finite prompts and `β > 0`,
`optimalPolicy` is the optimal policy (`optimalPolicy_spec`), so `optimalPolicy_eq_of_rewardSetoid`
says that equivalent rewards have the same optimal policy.

Public helpers: `partitionFunction`, `partitionFunction_pos`, `optimalPolicy`,
`optimalPolicy_toReal`, `optimalPolicy_eq_zero_iff`, `sub_eq_log_partitionFunction_sub_klDiv`,
`promptObjective_eq_sub_klDiv`, `promptObjective_le`, `promptObjective_eq_iff` and
`isMaxOn_objective_iff`.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023.
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.KLRegularizedReward

open MeasureTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} [Fintype Y]

/-! ### The tilted policy -/

/-- **The partition function of a reward and a reference policy.** Let $X$ be a type of prompts, $Y$
a finite type of responses, $r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ a
reference policy, a map assigning to each prompt $x$ a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $\beta$ a real number. For each prompt $x$,
$Z(x) = \sum_{y \in Y} \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta}$, with $t / 0 = 0$, so that
$\beta = 0$ gives $Z(x) = 1$.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023. -/
noncomputable def partitionFunction (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) : ℝ :=
  ∑ y, (πref x y).toReal * Real.exp (r (x, y) / β)

private theorem sum_toReal_eq_one (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

-- The partition function is positive.
theorem partitionFunction_pos (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) :
    0 < partitionFunction r πref β x := by
  obtain ⟨y, hy⟩ : ∃ y, 0 < (πref x y).toReal := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h0 : ∑ y, (πref x y).toReal = 0 :=
      Finset.sum_eq_zero fun y _ => le_antisymm (h y) ENNReal.toReal_nonneg
    rw [sum_toReal_eq_one] at h0
    exact one_ne_zero h0
  exact Finset.sum_pos' (fun y _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    ⟨y, Finset.mem_univ _, mul_pos hy (Real.exp_pos _)⟩

/-- **The tilted policy of a reward and a reference policy.** Let $X$ be a type of prompts, $Y$ a
finite type of responses, $r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ a reference
policy, a map assigning to each prompt $x$ a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $\beta$ a real number. For each prompt $x$, the
tilted policy is the probability mass function on $Y$ with the values

$$\pi_r(y \mid x) = \frac{\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta}}{Z(x)}, \qquad
  Z(x) = \sum_{y \in Y} \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta},$$

with $t / 0 = 0$, so that $\beta = 0$ gives $\pi_r = \pi_{\mathrm{ref}}$. For $\beta > 0$,
$\pi_r(\cdot \mid x)$ is the only probability mass function $\delta$ on $Y$ that maximizes
$\sum_y \delta(y)\, r(x, y) - \beta\, \mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))$,
which is $-\infty$ when the divergence is infinite.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023; M.
Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General
Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024. -/
noncomputable def optimalPolicy (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) : PMF Y :=
  PMF.ofFintype (fun y => ENNReal.ofReal
      ((πref x y).toReal * Real.exp (r (x, y) / β) / partitionFunction r πref β x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => div_nonneg
        (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
        (partitionFunction_pos r πref β x).le, ← Finset.sum_div]
    change ENNReal.ofReal (partitionFunction r πref β x / partitionFunction r πref β x) = 1
    rw [div_self (partitionFunction_pos r πref β x).ne', ENNReal.ofReal_one])

-- The values of the tilted policy.
theorem optimalPolicy_toReal (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) (y : Y) :
    (optimalPolicy r πref β x y).toReal =
      (πref x y).toReal * Real.exp (r (x, y) / β) / partitionFunction r πref β x := by
  rw [optimalPolicy, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (partitionFunction_pos r πref β x).le)]

-- The tilted policy charges exactly the responses that the reference policy charges.
theorem optimalPolicy_eq_zero_iff (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) (y : Y) :
    optimalPolicy r πref β x y = 0 ↔ πref x y = 0 := by
  have hZ := partitionFunction_pos r πref β x
  have he := Real.exp_pos (r (x, y) / β)
  rw [optimalPolicy, PMF.ofFintype_apply]
  constructor
  · intro h
    have h1 := ENNReal.ofReal_eq_zero.1 h
    have h2 : (πref x y).toReal = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      by_contra h3
      exact absurd h1 (not_le.2 (div_pos (mul_pos (not_le.1 h3) he) hZ))
    rcases (ENNReal.toReal_eq_zero_iff _).1 h2 with h4 | h4
    · exact h4
    · exact absurd h4 (PMF.apply_ne_top _ _)
  · intro h
    rw [h, ENNReal.toReal_zero, zero_mul, zero_div, ENNReal.ofReal_zero]

/-- **Equivalent rewards induce the same KL-regularized optimal policy.** Let $X$ be a type of
prompts, $Y$ a finite type of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning
to each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and
$\beta$ a real number. For a reward $r : X \times Y \to \mathbb{R}$, let
$Z_r(x) = \sum_{y \in Y} \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$ and let
$\pi_r(\cdot \mid x)$ be the probability mass function
$\pi_r(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta} / Z_r(x)$ (`optimalPolicy`),
with $t / 0 = 0$, so that $\beta = 0$ gives $\pi_r = \pi_{\mathrm{ref}}$. If the rewards $r$ and
$r'$ are equivalent (`rewardSetoid`), that is, $r(x, y) - r'(x, y) = f(x)$ for all $x$ and $y$ and
some $f : X \to \mathbb{R}$, then $\pi_r(\cdot \mid x) = \pi_{r'}(\cdot \mid x)$ for every prompt
$x$.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023,
Section 5.1, Definition 1 and Lemma 2, with its proof in Appendix A.5 of the supplementary
material, stated there for the optimal policy of the KL-regularized objective, whose
coefficient is $\beta$. -/
theorem optimalPolicy_eq_of_rewardSetoid {r r' : X × Y → ℝ} (h : rewardSetoid X Y r r')
    (πref : X → PMF Y) (β : ℝ) : optimalPolicy r πref β = optimalPolicy r' πref β := by
  obtain ⟨f, hf⟩ := rewardSetoid_apply.1 h
  funext x
  have hexp : ∀ y, Real.exp (r (x, y) / β) = Real.exp (f x / β) * Real.exp (r' (x, y) / β) := by
    intro y
    rw [show r (x, y) = f x + r' (x, y) by linarith [hf x y], add_div, Real.exp_add]
  have hZ : partitionFunction r πref β x =
      Real.exp (f x / β) * partitionFunction r' πref β x := by
    unfold partitionFunction
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hexp y]; ring
  ext y
  simp only [optimalPolicy, PMF.ofFintype_apply]
  rw [hexp y, hZ, mul_left_comm, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-! ### The identity at one prompt -/

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- `main`'s `PMF.toMeasure_absolutelyContinuous_iff`, pointwise.
omit [Fintype Y] in
private theorem absolutelyContinuous_iff {p q : PMF Y} :
    p.toMeasure ≪ q.toMeasure ↔ ∀ y, q y = 0 → p y = 0 := by
  rw [PMF.toMeasure_absolutelyContinuous_iff]
  refine ⟨fun h y hq => ?_, fun h y hy => ?_⟩
  · by_contra hp
    exact (PMF.mem_support_iff _ _).1 (h ((PMF.mem_support_iff _ _).2 hp)) hq
  · exact (PMF.mem_support_iff _ _).2 fun hq => (PMF.mem_support_iff _ _).1 hy (h y hq)

private theorem absolutelyContinuous_optimalPolicy_iff (r : X × Y → ℝ) (πref : X → PMF Y)
    (β : ℝ) (x : X) (δ : PMF Y) :
    δ.toMeasure ≪ (optimalPolicy r πref β x).toMeasure ↔ δ.toMeasure ≪ (πref x).toMeasure := by
  simp only [absolutelyContinuous_iff, optimalPolicy_eq_zero_iff]

-- For `β ≠ 0` and a response distribution `δ` that charges only responses that `π_ref(· | x)`
-- charges: `∑ y, δ(y) r(x, y) - β ∑ y, δ(y) log (δ(y) / π_ref(y | x))` is
-- `β log Z(x) - β KL(δ ‖ π_r(· | x))`, with the divergence as a real number.
theorem sub_eq_log_partitionFunction_sub_klDiv (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : β ≠ 0) (x : X) {δ : PMF Y} (hδ : ∀ y, πref x y = 0 → δ y = 0) :
    ∑ y, (δ y).toReal * r (x, y) -
        β * ∑ y, (δ y).toReal * Real.log ((δ y).toReal / (πref x y).toReal) =
      β * Real.log (partitionFunction r πref β x) -
        β * (klDiv δ.toMeasure (optimalPolicy r πref β x).toMeasure).toReal := by
  have hZ := partitionFunction_pos r πref β x
  rw [toReal_klDiv_toMeasure fun y hy => hδ y ((optimalPolicy_eq_zero_iff r πref β x y).1 hy)]
  have hterm : ∀ y, (δ y).toReal *
      Real.log ((δ y).toReal / (optimalPolicy r πref β x y).toReal) =
      (δ y).toReal * Real.log ((δ y).toReal / (πref x y).toReal) -
        (δ y).toReal * r (x, y) / β + (δ y).toReal * Real.log (partitionFunction r πref β x) := by
    intro y
    rcases eq_or_ne (δ y) 0 with h0 | h0
    · simp [h0]
    · have hd : 0 < (δ y).toReal := ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)
      have hp : 0 < (πref x y).toReal :=
        ENNReal.toReal_pos (fun h => h0 (hδ y h)) (PMF.apply_ne_top _ _)
      have he := Real.exp_pos (r (x, y) / β)
      rw [optimalPolicy_toReal, Real.log_div hd.ne' (div_pos (mul_pos hp he) hZ).ne',
        Real.log_div (mul_pos hp he).ne' hZ.ne', Real.log_mul hp.ne' he.ne', Real.log_exp,
        Real.log_div hd.ne' hp.ne']
      ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_toReal_eq_one, ← Finset.sum_div]
  field_simp
  ring

-- The identity at a prompt, in `[-∞, ∞)`.
theorem promptObjective_eq_sub_klDiv (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β)
    (x : X) (δ : PMF Y) :
    promptObjective r πref β x δ =
      ((β * Real.log (partitionFunction r πref β x) : ℝ) : EReal) -
        (β : EReal) * (klDiv δ.toMeasure (optimalPolicy r πref β x).toMeasure : EReal) := by
  by_cases hac : δ.toMeasure ≪ (πref x).toMeasure
  · have hac' := (absolutelyContinuous_optimalPolicy_iff r πref β x δ).2 hac
    rw [promptObjective_eq_coe r πref β x hac,
      sub_eq_log_partitionFunction_sub_klDiv r πref hβ.ne' x (absolutelyContinuous_iff.1 hac),
      ← EReal.coe_ennreal_toReal (klDiv_ne_top hac' Integrable.of_finite), ← EReal.coe_mul,
      ← EReal.coe_sub]
  · have hac' : ¬ δ.toMeasure ≪ (optimalPolicy r πref β x).toMeasure :=
      fun h => hac ((absolutelyContinuous_optimalPolicy_iff r πref β x δ).1 h)
    rw [(promptObjective_eq_bot_iff r πref hβ x δ).2 hac, klDiv_of_not_ac hac',
      EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hβ, EReal.sub_top]

-- The objective at a prompt is at most `β log Z(x)`.
theorem promptObjective_le (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X)
    (δ : PMF Y) :
    promptObjective r πref β x δ ≤ ((β * Real.log (partitionFunction r πref β x) : ℝ) : EReal) := by
  rw [promptObjective_eq_sub_klDiv r πref hβ]
  exact EReal.sub_le_of_le_add (le_add_of_nonneg_right
    (EReal.mul_nonneg (EReal.coe_nonneg.2 hβ.le) (EReal.coe_ennreal_nonneg _)))

omit [Fintype Y] in
/-- Let `p` and `q` be probability mass functions on a measurable space `Y` in which every
singleton is measurable. For `β ≠ 0` and `KL(p ‖ q) ≠ ∞`, if `β KL(p ‖ q) = 0`, with the
divergence as a real number, then `p = q`. -/
private theorem eq_of_mul_toReal_klDiv_eq_zero {p q : PMF Y} {β : ℝ} (hβ : β ≠ 0)
    (htop : klDiv p.toMeasure q.toMeasure ≠ ⊤)
    (h : β * (klDiv p.toMeasure q.toMeasure).toReal = 0) : p = q := by
  rcases (ENNReal.toReal_eq_zero_iff _).1 ((mul_eq_zero.1 h).resolve_left hβ) with h0 | h0
  · exact PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 h0)
  · exact absurd h0 htop

-- The objective at a prompt is `β log Z(x)` exactly at the tilted policy.
theorem promptObjective_eq_iff (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X)
    (δ : PMF Y) :
    promptObjective r πref β x δ = ((β * Real.log (partitionFunction r πref β x) : ℝ) : EReal) ↔
      δ = optimalPolicy r πref β x := by
  rw [promptObjective_eq_sub_klDiv r πref hβ]
  constructor
  · intro h
    by_cases htop : klDiv δ.toMeasure (optimalPolicy r πref β x).toMeasure = ⊤
    · rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hβ, EReal.sub_top] at h
      exact absurd h.symm (EReal.coe_ne_bot _)
    · rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_mul, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff] at h
      exact eq_of_mul_toReal_klDiv_eq_zero hβ.ne' htop (by linarith)
  · rintro rfl
    rw [klDiv_self]
    simp

/-! ### The maximizers of the objective -/

variable [Fintype X]

-- A policy maximizes the KL-regularized reward objective exactly when it agrees with the tilted
-- policy at every prompt of positive probability.
theorem isMaxOn_objective_iff (ρ : PMF X) (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) (π : X → PMF Y) :
    IsMaxOn (objective ρ r πref β) Set.univ π ↔
      ∀ x, 0 < ρ x → π x = optimalPolicy r πref β x := by
  have hstar : ∀ x, (optimalPolicy r πref β x).toMeasure ≪ (πref x).toMeasure := fun x =>
    (absolutelyContinuous_optimalPolicy_iff r πref β x _).1 (Measure.AbsolutelyContinuous.refl _)
  have hmax : ∀ x, promptObjective r πref β x (optimalPolicy r πref β x) =
      ((β * Real.log (partitionFunction r πref β x) : ℝ) : EReal) := fun x =>
    (promptObjective_eq_iff r πref hβ x _).2 rfl
  rw [isMaxOn_univ_iff]
  constructor
  · intro h x hx
    have hge := h (optimalPolicy r πref β)
    have hbot : ⊥ < objective ρ r πref β π :=
      lt_of_lt_of_le ((bot_lt_objective_iff ρ r πref _ hβ).2 fun x _ => hstar x) hge
    have hπ := (bot_lt_objective_iff ρ r πref π hβ).1 hbot
    rw [objective_eq_coe_sum ρ r πref _ β fun x _ => hstar x,
      objective_eq_coe_sum ρ r πref π β hπ, EReal.coe_le_coe_iff] at hge
    have hval : ∀ x', (ρ x').toReal * (∑ y, (π x' y).toReal * r (x', y) -
        β * ∑ y, (π x' y).toReal * Real.log ((π x' y).toReal / (πref x' y).toReal)) =
        (ρ x').toReal * (β * Real.log (partitionFunction r πref β x') -
          β * (klDiv (π x').toMeasure (optimalPolicy r πref β x').toMeasure).toReal) := by
      intro x'
      rcases eq_or_ne (ρ x') 0 with h0 | h0
      · simp [h0]
      · rw [sub_eq_log_partitionFunction_sub_klDiv r πref hβ.ne' x'
          (absolutelyContinuous_iff.1 (hπ x' (pos_iff_ne_zero.2 h0)))]
    have hval' : ∀ x', (ρ x').toReal * (∑ y, (optimalPolicy r πref β x' y).toReal * r (x', y) -
        β * ∑ y, (optimalPolicy r πref β x' y).toReal *
          Real.log ((optimalPolicy r πref β x' y).toReal / (πref x' y).toReal)) =
        (ρ x').toReal * (β * Real.log (partitionFunction r πref β x')) := by
      intro x'
      rw [sub_eq_log_partitionFunction_sub_klDiv r πref hβ.ne' x'
        (absolutelyContinuous_iff.1 (hstar x')), klDiv_self, ENNReal.toReal_zero, mul_zero,
        sub_zero]
    rw [Finset.sum_congr rfl fun x' _ => hval x', Finset.sum_congr rfl fun x' _ => hval' x']
      at hge
    have hnn : ∀ x', 0 ≤ (ρ x').toReal *
        (β * (klDiv (π x').toMeasure (optimalPolicy r πref β x').toMeasure).toReal) :=
      fun x' => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hβ.le ENNReal.toReal_nonneg)
    have hsplit : ∑ x', (ρ x').toReal * (β * Real.log (partitionFunction r πref β x') -
          β * (klDiv (π x').toMeasure (optimalPolicy r πref β x').toMeasure).toReal) =
        ∑ x', (ρ x').toReal * (β * Real.log (partitionFunction r πref β x')) -
          ∑ x', (ρ x').toReal *
            (β * (klDiv (π x').toMeasure (optimalPolicy r πref β x').toMeasure).toReal) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x' _ => by ring
    have hsum : ∑ x', (ρ x').toReal *
        (β * (klDiv (π x').toMeasure (optimalPolicy r πref β x').toMeasure).toReal) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun x' _ => hnn x')
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hnn x').1 hsum x
      (Finset.mem_univ _)
    have hρ : 0 < (ρ x).toReal := ENNReal.toReal_pos hx.ne' (ρ.apply_ne_top x)
    have hac : (π x).toMeasure ≪ (optimalPolicy r πref β x).toMeasure :=
      (absolutelyContinuous_optimalPolicy_iff r πref β x _).2 (hπ x hx)
    exact eq_of_mul_toReal_klDiv_eq_zero hβ.ne' (klDiv_ne_top hac Integrable.of_finite)
      ((mul_eq_zero.1 hx0).resolve_left hρ.ne')
  · intro h π'
    have heq : objective ρ r πref β π = objective ρ r πref β (optimalPolicy r πref β) := by
      unfold objective
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases eq_or_ne (ρ x) 0 with h0 | h0
      · simp [h0]
      · rw [h x (pos_iff_ne_zero.2 h0)]
    rw [heq]
    unfold objective
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hmax x]
    exact mul_le_mul_of_nonneg_left (promptObjective_le r πref hβ x (π' x))
      (EReal.coe_nonneg.2 ENNReal.toReal_nonneg)

/-- **Optimal policy of KL-regularized reward maximization.** Let $X$ and $Y$ be finite types of
prompts and responses, $Y$ with a σ-algebra in which every singleton is measurable, $\rho$ a
probability mass function on $X$, $r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ a
reference policy, a map assigning to each prompt $x$ a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $\beta > 0$. For a prompt $x$ and a probability mass
function $\delta$ on $Y$, let
$J_x(\delta) = \sum_{y} \delta(y)\, r(x, y) - \beta\,
\mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))$ (`promptObjective`), and let
$J_\beta(\pi) = \sum_x \rho(x)\, J_x(\pi(\cdot \mid x))$ be the KL-regularized reward objective of
a policy $\pi$ (`objective`), where $\mathrm{KL} \in [0, \infty]$ is the Kullback–Leibler divergence
of the laws on $Y$ and the arithmetic is that of $[-\infty, \infty]$, with
$0 \cdot (\pm\infty) = 0$.
Let $Z(x) = \sum_{y} \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$ (`partitionFunction`) and
let $\pi_r(\cdot \mid x)$ (`optimalPolicy`) be the probability mass function on $Y$ with
$\pi_r(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta} / Z(x)$. Then:

1. $Z(x) > 0$ for every prompt $x$, and $\pi_r$ has the stated values;
2. for every prompt $x$ and every probability mass function $\delta$ on $Y$,
   $J_x(\delta) = \beta \log Z(x) - \beta\, \mathrm{KL}(\delta \,\|\, \pi_r(\cdot \mid x))$, where
   $\log$ is the natural logarithm; both sides are $-\infty$ exactly when $\delta$ charges a
   response $y$ with $\pi_{\mathrm{ref}}(y \mid x) = 0$;
3. $J_x(\delta) \le \beta \log Z(x)$, with equality if and only if $\delta = \pi_r(\cdot \mid x)$,
   so $\pi_r(\cdot \mid x)$ is the unique maximizer of $J_x$, with maximal value
   $\beta \log Z(x)$;
4. a policy $\pi$ maximizes $J_\beta$ over all policies if and only if
   $\pi(\cdot \mid x) = \pi_r(\cdot \mid x)$ for every prompt $x$ with $\rho(x) > 0$;
5. $\pi_r(y \mid x) > 0$ if and only if $\pi_{\mathrm{ref}}(y \mid x) > 0$.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023,
Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary material
(statements 1, 3 and 4, through Gibbs' inequality); M. Gheshlaghi Azar, M. Rowland, B. Piot,
D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand
Learning from Human Preferences*, AISTATS 2024, Appendix A.1 (the identity of statement 2 and the
maximizer of statement 3, for distributions on a finite set). The value $-\infty$ in
statement 2 and statement 5 are derived here. -/
theorem optimalPolicy_spec (ρ : PMF X) (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) :
    (∀ x, 0 < partitionFunction r πref β x) ∧
    (∀ x y, (optimalPolicy r πref β x y).toReal =
      (πref x y).toReal * Real.exp (r (x, y) / β) / partitionFunction r πref β x) ∧
    (∀ x (δ : PMF Y), promptObjective r πref β x δ =
      ((β * Real.log (partitionFunction r πref β x) : ℝ) : EReal) -
        (β : EReal) * (klDiv δ.toMeasure (optimalPolicy r πref β x).toMeasure : EReal)) ∧
    (∀ x (δ : PMF Y), promptObjective r πref β x δ = ⊥ ↔ ∃ y, πref x y = 0 ∧ δ y ≠ 0) ∧
    (∀ x (δ : PMF Y), promptObjective r πref β x δ ≤
      ((β * Real.log (partitionFunction r πref β x) : ℝ) : EReal)) ∧
    (∀ x (δ : PMF Y), promptObjective r πref β x δ =
      ((β * Real.log (partitionFunction r πref β x) : ℝ) : EReal) ↔
        δ = optimalPolicy r πref β x) ∧
    (∀ π : X → PMF Y, IsMaxOn (objective ρ r πref β) Set.univ π ↔
      ∀ x, 0 < ρ x → π x = optimalPolicy r πref β x) ∧
    ∀ x y, 0 < optimalPolicy r πref β x y ↔ 0 < πref x y :=
  ⟨partitionFunction_pos r πref β, optimalPolicy_toReal r πref β,
    promptObjective_eq_sub_klDiv r πref hβ,
    fun x δ => by
      rw [promptObjective_eq_bot_iff r πref hβ x δ, absolutelyContinuous_iff]
      simp only [not_forall, ne_eq, exists_prop],
    promptObjective_le r πref hβ, promptObjective_eq_iff r πref hβ,
    isMaxOn_objective_iff ρ r πref hβ,
    fun x y => by rw [pos_iff_ne_zero, pos_iff_ne_zero, Ne, Ne, optimalPolicy_eq_zero_iff]⟩

end Cslib.MachineLearning.KLRegularizedReward
