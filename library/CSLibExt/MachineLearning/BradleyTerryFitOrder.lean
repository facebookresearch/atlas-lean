/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import MathlibExt.Analysis.SpecialFunctions.Softplus

/-!
# What a Bradley–Terry fit ranks under arbitrary preferences

The population Bradley–Terry loss `bradleyTerryPopulationLoss ρ μ p r` of main's
`CSLibExt.MachineLearning.BradleyTerryPlackettLuce` takes real numbers `p x y y'` with
`p x y y' + p x y' y = 1`, for instance the probability that `y` is preferred to `y'` at the prompt
`x`, and nothing more: the preferences need not follow any model and may be cyclic. Write
`B x y = ∑ y', μ x y' * p x y y'` for the score of the answer `y` under the sampling law `μ x`.
When the `p x y y'` are probabilities, it is the win rate of `y` against an answer drawn from `μ x`,
a weighted Borda score.

* `forall_bradleyTerryPopulationLoss_le_iff`: a reward minimizes the loss exactly when, at every
  prompt of positive probability, the fitted model reproduces the scores:
  `∑ y', μ x y' * σ (r (x, y) - r (x, y')) = B x y` for every `y`.
* `le_iff_score_le_and_unique`: a minimizer orders the answers of each such prompt by their scores,
  and two minimizers differ by a constant at each such prompt.

So, for preference probabilities and whenever a best fit exists, a Bradley–Terry reward model ranks
the answers by their win rate against the law that sampled the comparisons, and the same preferences
can give different rankings for different sampling laws.

## Implementation notes

Since `log σ(d) = d - softplus d` (main's `Real.neg_log_sigmoid` and `Real.softplus_neg`), the
pairs `(y, y')` and `(y', y)` together contribute `μ μ' (p d - softplus d)` with
`d = r (x, y) - r (x, y')` (`sum_log_sigmoid_eq`). This is concave in the reward for every real
`p`, by main's `Real.convexOn_softplus`. The "if" direction sums its tangent inequality
(`softplus_tangent`), and the "only if" direction differentiates the loss along the reward that is
`1` at one prompt and answer and `0` elsewhere (`hasDerivAt_loss`), with main's
`Real.hasDerivAt_softplus`. In both, the linear term is a double sum of the antisymmetric
`μ μ' (p - σ(d))` against differences of rewards (`sum_mul_sub_of_antisymm`).
-/

@[expose] public section

namespace Cslib.MachineLearning

open Real Finset

variable {X Y : Type*}

-- The tangent inequality for the convex function `softplus`, whose derivative is `σ`.
private theorem softplus_tangent (t t₀ : ℝ) : softplus t₀ + sigmoid t₀ * (t - t₀) ≤ softplus t := by
  rcases lt_trichotomy t₀ t with h | rfl | h
  · have := convexOn_softplus.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h
      (hasDerivAt_softplus t₀)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := convexOn_softplus.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h
      (hasDerivAt_softplus t₀)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    nlinarith

-- The pairs `(y, y')` and `(y', y)` together: `q log σ(d) + (1 - q) log σ(-d) = q d - softplus d`.
private theorem sum_log_sigmoid_eq [Fintype Y] (w : Y → ℝ) (q : Y → Y → ℝ)
    (hq : ∀ y y', q y y' + q y' y = 1) (s : Y → ℝ) :
    ∑ y, ∑ y', w y * w y' * (q y y' * log (sigmoid (s y - s y'))) =
      (∑ y, ∑ y', w y * w y' * (q y y' * (s y - s y') - softplus (s y - s y'))) / 2 := by
  set f : Y → Y → ℝ := fun y y' => w y * w y' * (q y y' * log (sigmoid (s y - s y')))
  have hlog : ∀ d, log (sigmoid d) = d - softplus d := fun d => by
    have := neg_log_sigmoid d
    rw [softplus_neg] at this
    linarith
  have hpair : ∀ y y', f y y' + f y' y =
      w y * w y' * (q y y' * (s y - s y') - softplus (s y - s y')) := fun y y' => by
    have hq' : q y' y = 1 - q y y' := by linarith [hq y y']
    simp only [f, hq', hlog, show s y' - s y = -(s y - s y') by ring, softplus_neg]
    ring
  have hswap : ∑ y, ∑ y', f y' y = ∑ y, ∑ y', f y y' := sum_comm
  rw [eq_div_iff two_ne_zero, ← sum_congr rfl fun y _ => sum_congr rfl fun y' _ => hpair y y']
  simp only [sum_add_distrib, hswap]
  ring

-- A double sum of an antisymmetric `c` against `δ y - δ y'`.
private theorem sum_mul_sub_of_antisymm [Fintype Y] (c : Y → Y → ℝ)
    (hc : ∀ y y', c y' y = -c y y') (δ : Y → ℝ) :
    ∑ y, ∑ y', c y y' * (δ y - δ y') = 2 * ∑ y, δ y * ∑ y', c y y' := by
  have h : ∑ y, ∑ y', c y y' * δ y' = -∑ y, ∑ y', c y y' * δ y := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun y' _ => by rw [hc y y', neg_mul]
  have h2 : ∑ y, δ y * ∑ y', c y y' = ∑ y, ∑ y', c y y' * δ y :=
    sum_congr rfl fun y _ => by
      rw [mul_sum]
      exact sum_congr rfl fun y' _ => mul_comm _ _
  rw [h2]
  simp only [mul_sub, sum_sub_distrib, h]
  ring

-- The derivative at `0` of `t ↦ q d_t - softplus d_t` with `d_t = a + t b - (a' + t b')`.
private theorem hasDerivAt_pairTerm (q a a' b b' : ℝ) :
    HasDerivAt (fun t => q * (a + t * b - (a' + t * b')) - softplus (a + t * b - (a' + t * b')))
      ((q - sigmoid (a - a')) * (b - b')) 0 := by
  have h1 : HasDerivAt (fun t => a + t * b - (a' + t * b')) (b - b') 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).fun_sub
      (((hasDerivAt_id' (0 : ℝ)).mul_const b').const_add a')
  have h2 := HasDerivAt.comp_of_eq (hh₂ := hasDerivAt_softplus (a - a')) (hh := h1)
    (hy := by simp)
  exact ((h1.const_mul q).fun_sub h2).congr_deriv (by ring)

variable [Fintype X] [Fintype Y]

-- The population loss in terms of the pairs of answers.
private theorem loss_eq (ρ : PMF X) (μ : X → PMF Y) (p : X → Y → Y → ℝ)
    (hp1 : ∀ x, ρ x ≠ 0 → ∀ y y', p x y y' + p x y' y = 1) (r : X × Y → ℝ) :
    bradleyTerryPopulationLoss ρ μ p r = -∑ x, (ρ x).toReal *
      ((∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
        (p x y y' * (r (x, y) - r (x, y')) - softplus (r (x, y) - r (x, y')))) / 2) := by
  unfold bradleyTerryPopulationLoss
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : ρ x = 0
  · simp [hx]
  · rw [sum_log_sigmoid_eq (fun y => (μ x y).toReal) (p x) (hp1 x hx) (fun y => r (x, y))]

-- The derivative of the loss along the direction `δ`.
private theorem hasDerivAt_loss (ρ : PMF X) (μ : X → PMF Y) (p : X → Y → Y → ℝ)
    (hp1 : ∀ x, ρ x ≠ 0 → ∀ y y', p x y y' + p x y' y = 1) (r δ : X × Y → ℝ) :
    HasDerivAt (fun t => bradleyTerryPopulationLoss ρ μ p fun z => r z + t * δ z)
      (-∑ x, (ρ x).toReal * ((∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
        ((p x y y' - sigmoid (r (x, y) - r (x, y'))) * (δ (x, y) - δ (x, y')))) / 2)) 0 := by
  simp only [loss_eq ρ μ p hp1]
  exact HasDerivAt.neg (HasDerivAt.fun_sum fun x _ => HasDerivAt.const_mul _
    (HasDerivAt.div_const (HasDerivAt.fun_sum fun y _ => HasDerivAt.fun_sum fun y' _ =>
      HasDerivAt.const_mul _ (hasDerivAt_pairTerm _ _ _ _ _)) _))

/-- **A Bradley–Terry fit reproduces the scores of the answers.** Let $X$ be a finite set of prompts
with a probability law $\rho$, $Y$ a finite set of answers and, for each prompt $x$,
$\mu(\cdot \mid x)$ a probability law on $Y$ (the sampling law). Let $p(x, y, y')$ be real numbers
with $p(x, y, y') + p(x, y', y) = 1$, for instance the probability that $y$ is preferred to $y'$ at
the prompt $x$: at every prompt with $\rho(x) > 0$, assume this for all answers, and
$\mu(y \mid x) > 0$ for every answer; no model of the preferences is assumed, and they may be
cyclic. Prompts with $\rho(x) = 0$ are not constrained. The population Bradley–Terry loss of a
reward $r : X \times Y \to \mathbb{R}$ is
$$\mathcal L(r) = -\sum_{x} \rho(x) \sum_{y, y'} \mu(y \mid x)\, \mu(y' \mid x)\, p(x, y, y')
\log \sigma\bigl(r(x, y) - r(x, y')\bigr),$$
with $\sigma(t) = 1/(1 + e^{-t})$. The score of the answer $y$ at the prompt $x$ is
$B(x, y) = \sum_{y'} \mu(y' \mid x)\, p(x, y, y')$; when the $p(x, y, y')$ are probabilities, it is
the win rate of $y$ against an answer drawn from $\mu(\cdot \mid x)$. Then $r$ minimizes
$\mathcal L$ over all rewards if and only if, at every prompt $x$ with $\rho(x) > 0$ and for every
answer $y$,
$$\sum_{y'} \mu(y' \mid x)\, \sigma\bigl(r(x, y) - r(x, y')\bigr) = B(x, y):$$
the fitted model gives every answer its score in the data.

Source: derived here. Background: R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block
Designs: I. The Method of Paired Comparisons*, Biometrika 39(3/4), 324–345, 1952 (not read;
unverified). -/
theorem forall_bradleyTerryPopulationLoss_le_iff (ρ : PMF X) (μ : X → PMF Y)
    (p : X → Y → Y → ℝ) (hp1 : ∀ x, ρ x ≠ 0 → ∀ y y', p x y y' + p x y' y = 1)
    (hμ : ∀ x, ρ x ≠ 0 → ∀ y, μ x y ≠ 0) (r : X × Y → ℝ) :
    (∀ r' : X × Y → ℝ,
      bradleyTerryPopulationLoss ρ μ p r ≤ bradleyTerryPopulationLoss ρ μ p r') ↔
      ∀ x, ρ x ≠ 0 → ∀ y, ∑ y', (μ x y').toReal * sigmoid (r (x, y) - r (x, y')) =
        ∑ y', (μ x y').toReal * p x y y' := by
  -- the linear terms, regrouped by answer
  have hlin : ∀ x, ρ x ≠ 0 → ∀ δ : Y → ℝ, ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
      ((p x y y' - sigmoid (r (x, y) - r (x, y'))) * (δ y - δ y')) =
      2 * ∑ y, δ y * ((μ x y).toReal *
        ∑ y', (μ x y').toReal * (p x y y' - sigmoid (r (x, y) - r (x, y')))) := by
    intro x hx δ
    simp only [← mul_assoc]
    rw [sum_mul_sub_of_antisymm _ (fun y y' => by
      have hs : sigmoid (r (x, y') - r (x, y)) = 1 - sigmoid (r (x, y) - r (x, y')) := by
        rw [← sigmoid_neg, neg_sub]
      rw [hs, show p x y' y = 1 - p x y y' by linarith [hp1 x hx y y']]
      ring)]
    simp only [mul_sum, mul_assoc]
  constructor
  · intro hr x hx y
    classical
    set δ : X × Y → ℝ := fun z => if z = (x, y) then 1 else 0
    have hmin : IsLocalMin (fun t => bradleyTerryPopulationLoss ρ μ p fun z => r z + t * δ z) 0 :=
      Filter.Eventually.of_forall fun t => by simpa using hr _
    have h0 := IsLocalMin.hasDerivAt_eq_zero hmin (hasDerivAt_loss ρ μ p hp1 r δ)
    have e : ∀ x', (ρ x').toReal * ((∑ y', ∑ y'', (μ x' y').toReal * (μ x' y'').toReal *
        ((p x' y' y'' - sigmoid (r (x', y') - r (x', y''))) * (δ (x', y') - δ (x', y'')))) / 2) =
        if x' = x then (ρ x).toReal * ((μ x y).toReal *
          ∑ y'', (μ x y'').toReal * (p x y y'' - sigmoid (r (x, y) - r (x, y'')))) else 0 := by
      intro x'
      by_cases hx' : x' = x
      · subst hx'
        rw [hlin x' hx (fun y' => δ (x', y'))]
        simp [δ, Prod.mk.injEq]
      · by_cases hρ : ρ x' = 0
        · simp [hρ, hx']
        · rw [hlin x' hρ (fun y' => δ (x', y'))]
          simp [δ, Prod.mk.injEq, hx']
    simp only [e, sum_ite_eq', mem_univ, ite_true, neg_eq_zero] at h0
    have hρ : (ρ x).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hx, ρ.apply_ne_top x⟩
    have hμ' : (μ x y).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hμ x hx y, (μ x).apply_ne_top y⟩
    have h1 := (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hρ)).resolve_left hμ'
    simp only [mul_sub, sum_sub_distrib] at h1
    linarith
  · intro hb r'
    rw [loss_eq ρ μ p hp1, loss_eq ρ μ p hp1]
    refine neg_le_neg (sum_le_sum fun x _ => ?_)
    by_cases hx : ρ x = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ two_pos.le)
      ENNReal.toReal_nonneg
    -- the tangent inequality of `softplus`, summed with the weights `μ μ' ≥ 0`
    have htan : ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
        (p x y y' * (r' (x, y) - r' (x, y')) - softplus (r' (x, y) - r' (x, y'))) ≤
        ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
          (p x y y' * (r (x, y) - r (x, y')) - softplus (r (x, y) - r (x, y'))) +
        ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
          ((p x y y' - sigmoid (r (x, y) - r (x, y'))) *
            ((r' - r) (x, y) - (r' - r) (x, y'))) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun y' _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have := softplus_tangent (r' (x, y) - r' (x, y')) (r (x, y) - r (x, y'))
      simp only [Pi.sub_apply]
      nlinarith
    rw [hlin x hx (fun y => (r' - r) (x, y))] at htan
    have hzero : ∀ y, ∑ y', (μ x y').toReal * (p x y y' - sigmoid (r (x, y) - r (x, y'))) = 0 :=
      fun y => by
        simp only [mul_sub, sum_sub_distrib, hb x hx y, sub_self]
    simp only [hzero, mul_zero, sum_const_zero, add_zero] at htan
    exact htan

/-- **A Bradley–Terry fit ranks the answers by their scores.** Let $X$ be a finite set of prompts
with a probability law $\rho$, $Y$ a finite set of answers and, for each prompt $x$,
$\mu(\cdot \mid x)$ a probability law on $Y$. Let $p(x, y, y')$ be real numbers with
$p(x, y, y') + p(x, y', y) = 1$, for instance the probability that $y$ is preferred to $y'$ at the
prompt $x$. At every prompt with $\rho(x) > 0$, assume this for all answers, and
$\mu(y \mid x) > 0$ for every answer; no model of the preferences is assumed. Let $r$ minimize,
over all rewards $r : X \times Y \to \mathbb{R}$, the population Bradley–Terry loss
$$\mathcal L(r) = -\sum_{x} \rho(x) \sum_{y, y'} \mu(y \mid x)\, \mu(y' \mid x)\, p(x, y, y')
\log \sigma\bigl(r(x, y) - r(x, y')\bigr),$$
with $\sigma(t) = 1/(1 + e^{-t})$, and let $x$ be a prompt with $\rho(x) > 0$. Write
$B(x, y) = \sum_{y'} \mu(y' \mid x)\, p(x, y, y')$ for the score of the answer $y$; when the
$p(x, y, y')$ are probabilities, it is the win rate of $y$ against an answer drawn from
$\mu(\cdot \mid x)$. Then:

1. for all answers $y$ and $y'$, $r(x, y) \le r(x, y')$ if and only if $B(x, y) \le B(x, y')$;
2. every other minimizer $r'$ satisfies $r'(x, y) = r(x, y) + c$ for all answers $y$, for some
   constant $c$.

So, for preference probabilities, a fitted Bradley–Terry reward ranks the answers by their win rate
against the law that sampled the comparisons, whatever the preferences.

Source: derived here. Background: R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block
Designs: I. The Method of Paired Comparisons*, Biometrika 39(3/4), 324–345, 1952 (not read;
unverified). -/
theorem le_iff_score_le_and_unique (ρ : PMF X) (μ : X → PMF Y) (p : X → Y → Y → ℝ)
    (hp1 : ∀ x, ρ x ≠ 0 → ∀ y y', p x y y' + p x y' y = 1)
    (hμ : ∀ x, ρ x ≠ 0 → ∀ y, μ x y ≠ 0) {r : X × Y → ℝ}
    (hr : ∀ r' : X × Y → ℝ,
      bradleyTerryPopulationLoss ρ μ p r ≤ bradleyTerryPopulationLoss ρ μ p r')
    {x : X} (hx : ρ x ≠ 0) :
    (∀ y y', r (x, y) ≤ r (x, y') ↔
      ∑ y'', (μ x y'').toReal * p x y y'' ≤ ∑ y'', (μ x y'').toReal * p x y' y'') ∧
    ∀ r' : X × Y → ℝ,
      (∀ r'' : X × Y → ℝ,
        bradleyTerryPopulationLoss ρ μ p r' ≤ bradleyTerryPopulationLoss ρ μ p r'') →
      ∃ c : ℝ, ∀ y, r' (x, y) = r (x, y) + c := by
  have hbal := (forall_bradleyTerryPopulationLoss_le_iff ρ μ p hp1 hμ r).1 hr x hx
  have hw : ∀ y, 0 < (μ x y).toReal := fun y =>
    ENNReal.toReal_pos (hμ x hx y) ((μ x).apply_ne_top y)
  refine ⟨fun y y' => ?_, fun r' hr' => ?_⟩
  · -- `z ↦ ∑ μ σ(z - r(x, ·))` is strictly increasing, with values the scores
    have hmono : StrictMono fun z => ∑ y'', (μ x y'').toReal * sigmoid (z - r (x, y'')) :=
      fun z z' hzz' => sum_lt_sum_of_nonempty ⟨y, mem_univ y⟩ fun y'' _ =>
        mul_lt_mul_of_pos_left (sigmoid_strictMono (by linarith)) (hw y'')
    rw [← hbal y, ← hbal y']
    exact hmono.le_iff_le.symm
  · have hbal' := (forall_bradleyTerryPopulationLoss_le_iff ρ μ p hp1 hμ r').1 hr' x hx
    by_cases hY : Nonempty Y
    · obtain ⟨y₁, -, hy₁⟩ := exists_max_image univ (fun y => r' (x, y) - r (x, y)) univ_nonempty
      refine ⟨r' (x, y₁) - r (x, y₁), fun y => ?_⟩
      have hle : ∀ y'' ∈ univ, (μ x y'').toReal * sigmoid (r (x, y₁) - r (x, y'')) ≤
          (μ x y'').toReal * sigmoid (r' (x, y₁) - r' (x, y'')) := fun y'' _ =>
        mul_le_mul_of_nonneg_left (sigmoid_le_iff.2 (by linarith [hy₁ y'' (mem_univ _)]))
          (hw y'').le
      have heq := (sum_eq_sum_iff_of_le hle).1 ((hbal y₁).trans (hbal' y₁).symm) y (mem_univ y)
      have := sigmoid_injective (mul_left_cancel₀ (hw y).ne' heq)
      linarith
    · exact ⟨0, fun y => (hY ⟨y⟩).elim⟩

end Cslib.MachineLearning
