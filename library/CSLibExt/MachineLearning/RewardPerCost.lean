/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedSensitivity
import MathlibExt.Probability.FiniteProbability
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Reward per unit of cost: the best policy for a ratio of expectations

An answer $y$ of a model has a reward $r(y)$ and a cost $l(y) > 0$, for instance its number of
tokens. When a budget of tokens is spent over many questions, what counts is the reward per unit
of cost; with a penalty for leaving a reference policy $q$, the objective of a policy $\pi$ is
$$J(\pi) = \frac{\mathbb{E}_\pi r - \beta \mathrm{KL}(\pi \parallel q)}{\mathbb{E}_\pi l},
\qquad \beta > 0.$$
For a price $\lambda$ of a unit of cost, let
$F(\lambda) = \beta \log \sum_y q(y) e^{(r(y) - \lambda l(y))/\beta}$, the best regularized value
of the reward $r - \lambda l$.

* **The best ratio.** $F$ decreases strictly and has exactly one zero $\lambda^*$; $\lambda^*$ is
  the greatest value of $J$, attained only by $q(y) e^{(r(y) - \lambda^* l(y))/\beta}$. The best
  policy charges every unit of cost at the price $\lambda^*$, the best reward per unit of cost
  itself.
* **An algorithm.** Starting from any price, take the best policy for the current price and its
  reward per unit of cost as the next price. From the first step on, the prices do not decrease and
  converge to $\lambda^*$; each step that starts from a price at most $\lambda^*$, as every step
  after the first does, multiplies the error by at most $1 - l_{\min}/l_{\max}$; this iteration is
  that of Dinkelbach (1967).
* **Without a penalty.** The best ratio $\mathbb{E}_\pi r / \mathbb{E}_\pi l$ is that of one
  answer: every policy has a ratio at most that of some answer it charges, and the point mass at an
  answer has the ratio of that answer.

With two answers, a uniform reference, $\beta = 1$, the rewards $\log 2$ and the costs $1$ and $2$,
the numerator is the entropy of $\pi$, and $\lambda^*$ is the greatest entropy per unit of time of
a binary source whose symbols last $1$ and $2$, the logarithm of the golden ratio.

## Statements

* `regularizedValue_existsUnique_zero`: $F$ decreases strictly, is continuous and has exactly one
  zero.
* `reward_per_cost_optimal`: the greatest reward per unit of cost and the only policy that
  attains it.
* `reward_per_cost_iteration`: the iteration on the price.
* `exists_answer_ratio_ge`: without a penalty, one answer is enough.

## Proof

* **The zero.** The costs are positive, so the terms with $q(y) > 0$ decrease strictly with the
  price if $\beta > 0$ and increase strictly if $\beta < 0$, and $F$ decreases strictly in both
  cases. $F \ge 0$ at the least ratio $r/l$ and $F \le 0$ at the largest one, and the intermediate
  value theorem gives the zero.
* **Optimality.**
  $\mathbb{E}_\pi r - \beta \mathrm{KL}(\pi \parallel q) - \lambda \mathbb{E}_\pi l$ is the
  regularized objective of the reward $r - \lambda l$, at most
  $F(\lambda)$, with equality only at its optimal policy; at $\lambda^*$ the bound is $0$.
* **Iteration.** The reward per unit of cost of the optimal policy at $\lambda$ is
  $\lambda + F(\lambda)/\mathbb{E}_{\pi_\lambda} l$. For $\lambda \le \lambda^*$, comparing the
  sums term by term gives $F(\lambda) \ge (\lambda^* - \lambda) l_{\min}$, and
  $\mathbb{E}_{\pi_\lambda} l \le l_{\max}$.

## References

* W. Dinkelbach, *On Nonlinear Fractional Programming*, Management Science 13, 1967 (not read;
  unverified).
* C. E. Shannon, *A Mathematical Theory of Communication*, Bell System Technical Journal 27 (1948),
  Part I: Theorem 8 with Appendix 4 (not read; unverified).
-/

@[expose] public section

open MeasureTheory InformationTheory Finset Filter Topology
open scoped ENNReal

namespace Cslib.MachineLearning.RewardPerCost

variable {Y : Type*} [Fintype Y]

/-! ### The value of a price -/

/-- **Regularized value of a reward minus a price per unit of cost.** On a finite set of answers,
let $q$ be a probability distribution, $r(y)$ and $l(y)$ real numbers for every answer $y$, and
$\beta \in \mathbb{R}$; a division by $0$ is $0$. For a price $\lambda \in \mathbb{R}$,
$$F(\lambda) = \beta \log \sum_y q(y)\, e^{(r(y) - \lambda l(y))/\beta},$$ with $\log$ the natural
logarithm; the sum is positive, and $F = 0$ for $\beta = 0$.

Source: introduced here. -/
noncomputable def regularizedValue (q : PMF Y) (r l : Y → ℝ) (β lam : ℝ) : ℝ :=
  β * Real.log (∑ y, (q y).toReal * Real.exp ((r y - lam * l y) / β))

omit [Fintype Y] in
-- Some answer has positive probability.
private theorem exists_pos (p : PMF Y) : ∃ y, 0 < (p y).toReal := by
  obtain ⟨y, hy⟩ := p.support_nonempty
  exact ⟨y, ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hy) (p.apply_ne_top y)⟩

-- The sum inside the logarithm is positive.
private theorem sum_pos' (q : PMF Y) (r l : Y → ℝ) (β lam : ℝ) :
    0 < ∑ y, (q y).toReal * Real.exp ((r y - lam * l y) / β) :=
  KLRegularizedReward.partitionFunction_pos (fun p : Unit × Y ↦ r p.2 - lam * l p.2) (fun _ ↦ q)
    β ()

-- The value of a price is continuous in the price.
private theorem continuous_regularizedValue (q : PMF Y) (r l : Y → ℝ) (β : ℝ) :
    Continuous (regularizedValue q r l β) := by
  refine continuous_const.mul (Continuous.log ?_ fun lam ↦ (sum_pos' q r l β lam).ne')
  exact continuous_finsetSum _ fun y _ ↦ continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.sub (continuous_id.mul continuous_const)).div_const _))

-- The value of a price decreases strictly with the price.
private theorem strictAnti_regularizedValue (q : PMF Y) {r l : Y → ℝ} (hl : ∀ y, 0 < l y)
    {β : ℝ} (hβ : β ≠ 0) : StrictAnti (regularizedValue q r l β) := by
  intro a b hab
  obtain ⟨y₀, hy₀⟩ := exists_pos q
  have hS := fun lam ↦ sum_pos' q r l β lam
  simp only [regularizedValue]
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · -- `β < 0`: the sum increases with the price
    have hlt : ∑ y, (q y).toReal * Real.exp ((r y - a * l y) / β) <
        ∑ y, (q y).toReal * Real.exp ((r y - b * l y) / β) := by
      refine Finset.sum_lt_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        ENNReal.toReal_nonneg) ⟨y₀, Finset.mem_univ _, mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.2 ?_) hy₀⟩
      · rw [div_le_div_right_of_neg hneg]
        nlinarith [hl y]
      · rw [div_lt_div_right_of_neg hneg]
        nlinarith [hl y₀]
    have := Real.log_lt_log (hS a) hlt
    nlinarith
  · -- `β > 0`: the sum decreases with the price
    have hlt : ∑ y, (q y).toReal * Real.exp ((r y - b * l y) / β) <
        ∑ y, (q y).toReal * Real.exp ((r y - a * l y) / β) := by
      refine Finset.sum_lt_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        ENNReal.toReal_nonneg) ⟨y₀, Finset.mem_univ _, mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.2 ?_) hy₀⟩
      · exact div_le_div_of_nonneg_right (by nlinarith [hl y]) hpos.le
      · exact div_lt_div_of_pos_right (by nlinarith [hl y₀]) hpos
    have := Real.log_lt_log (hS b) hlt
    nlinarith

-- At a price at most every ratio `r/l` the value is nonnegative, and at a price at least every
-- ratio it is nonpositive.
private theorem regularizedValue_nonneg (q : PMF Y) {r l : Y → ℝ} {β : ℝ} (hβ : β ≠ 0) {lam : ℝ}
    (h : ∀ y, lam * l y ≤ r y) : 0 ≤ regularizedValue q r l β lam ∧
      ∀ {lam' : ℝ}, (∀ y, r y ≤ lam' * l y) → regularizedValue q r l β lam' ≤ 0 := by
  have hsum1 : ∑ y, (q y).toReal * (1 : ℝ) = 1 := by
    simp [MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one]
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · constructor
    · have hle : ∑ y, (q y).toReal * Real.exp ((r y - lam * l y) / β) ≤ 1 := by
        rw [← hsum1]
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonneg_of_nonpos (by linarith [h y]) hneg.le
      have := Real.log_nonpos (sum_pos' q r l β lam).le hle
      simp only [regularizedValue]
      nlinarith
    · intro lam' h'
      have hge : 1 ≤ ∑ y, (q y).toReal * Real.exp ((r y - lam' * l y) / β) := by
        rw [← hsum1]
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [Real.one_le_exp_iff]
        exact div_nonneg_of_nonpos (by linarith [h' y]) hneg.le
      have := Real.log_nonneg hge
      simp only [regularizedValue]
      nlinarith
  · constructor
    · have hge : 1 ≤ ∑ y, (q y).toReal * Real.exp ((r y - lam * l y) / β) := by
        rw [← hsum1]
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [Real.one_le_exp_iff]
        exact div_nonneg (by linarith [h y]) hpos.le
      have := Real.log_nonneg hge
      simp only [regularizedValue]
      positivity
    · intro lam' h'
      have hle : ∑ y, (q y).toReal * Real.exp ((r y - lam' * l y) / β) ≤ 1 := by
        rw [← hsum1]
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [h' y]) hpos.le
      have := Real.log_nonpos (sum_pos' q r l β lam').le hle
      simp only [regularizedValue]
      nlinarith

-- The value of a price has exactly one zero.
private theorem existsUnique_zero (q : PMF Y) {r l : Y → ℝ} (hl : ∀ y, 0 < l y) {β : ℝ}
    (hβ : β ≠ 0) : ∃! lam, regularizedValue q r l β lam = 0 := by
  obtain ⟨y₀, -⟩ := exists_pos q
  have hne : (univ : Finset Y).Nonempty := ⟨y₀, Finset.mem_univ _⟩
  obtain ⟨ya, -, ha⟩ := Finset.exists_min_image univ (fun y ↦ r y / l y) hne
  obtain ⟨yb, -, hb⟩ := Finset.exists_max_image univ (fun y ↦ r y / l y) hne
  set a := r ya / l ya
  set b := r yb / l yb
  have hab : a ≤ b := ha yb (Finset.mem_univ _)
  have hFa : 0 ≤ regularizedValue q r l β a := (regularizedValue_nonneg q hβ fun y ↦ by
    have := ha y (Finset.mem_univ _)
    rwa [le_div_iff₀ (hl y)] at this).1
  have hFb : regularizedValue q r l β b ≤ 0 :=
    (regularizedValue_nonneg q hβ (lam := a) fun y ↦ by
      have := ha y (Finset.mem_univ _)
      rwa [le_div_iff₀ (hl y)] at this).2 fun y ↦ by
      have := hb y (Finset.mem_univ _)
      rwa [div_le_iff₀ (hl y)] at this
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' hab
    (continuous_regularizedValue q r l β).continuousOn ⟨hFb, hFa⟩
  exact ⟨c, hc, fun c' hc' ↦ (strictAnti_regularizedValue q hl hβ).injective (hc'.trans hc.symm)⟩

/-! ### The objective with a price -/

/-- **Tilted policy at a price per unit of cost.** On a finite set of answers, let $q$ be a
probability distribution, $r(y)$ and $l(y)$ real numbers for every answer $y$, and $\beta \in
\mathbb{R}$; a division by $0$ is $0$. For a price $\lambda \in \mathbb{R}$, $$\pi_\lambda(y) =
\frac{q(y)\, e^{(r(y) - \lambda l(y))/\beta}}{\sum_{y'} q(y')\, e^{(r(y') - \lambda
l(y'))/\beta}},$$ a probability distribution; $\pi_\lambda = q$ for $\beta = 0$.

Source: introduced here as notation. -/
noncomputable def pricedPolicy (q : PMF Y) (r l : Y → ℝ) (β lam : ℝ) : PMF Y :=
  KLRegularizedReward.optimalPolicy (fun p : Unit × Y ↦ r p.2 - lam * l p.2) (fun _ ↦ q) β ()

-- The mean cost of a policy is positive.
private theorem mean_cost_pos (π : PMF Y) {l : Y → ℝ} (hl : ∀ y, 0 < l y) :
    0 < ∑ y, (π y).toReal * l y := by
  obtain ⟨y, hy⟩ := exists_pos π
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hl y).le)
    ⟨y, Finset.mem_univ _, mul_pos hy (hl y)⟩

-- The mean cost of a policy is at most every upper bound of the costs.
private theorem mean_cost_le (π : PMF Y) {l : Y → ℝ} {C : ℝ} (hC : ∀ y, l y ≤ C) :
    ∑ y, (π y).toReal * l y ≤ C := by
  calc ∑ y, (π y).toReal * l y ≤ ∑ y, (π y).toReal * C :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hC y) ENNReal.toReal_nonneg
    _ = C := by rw [← Finset.sum_mul,
        MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]

-- The value of a price is `β` times the logarithm of the partition function of the reward
-- `r - λ l`.
private theorem regularizedValue_eq (q : PMF Y) (r l : Y → ℝ) (β lam : ℝ) :
    regularizedValue q r l β lam = β * Real.log (KLRegularizedReward.partitionFunction
      (fun p : Unit × Y ↦ r p.2 - lam * l p.2) (fun _ ↦ q) β ()) := rfl

variable [MeasurableSpace Y]

/-- **Reward per unit of cost of a distribution, with a relative-entropy penalty.** On a finite set
of answers, let $q$ be a probability distribution, $r(y)$ and $l(y)$ real numbers for every answer
$y$, and $\beta \in \mathbb{R}$; a division by $0$ is $0$. For a probability distribution $\pi$,
with the relative entropy $\mathrm{KL}(\pi \parallel q) \in [0, \infty]$, infinite when $\pi$
charges an answer that $q$ never gives, $$J(\pi) = \frac{\sum_y \pi(y) r(y) - \beta\,
\mathrm{KL}(\pi \parallel q)}{\sum_y \pi(y) l(y)},$$ computed in the extended reals, with $0 \cdot
\infty = 0$. For $\beta > 0$ and positive costs it lies in $[-\infty, \infty)$ and is $-\infty$ when
the relative entropy is infinite.

Source: introduced here. -/
noncomputable def rewardPerCost (q : PMF Y) (r l : Y → ℝ) (β : ℝ) (π : PMF Y) : EReal :=
  (((∑ y, (π y).toReal * r y : ℝ) : EReal) -
    (β : EReal) * (klDiv π.toMeasure q.toMeasure : EReal)) /
      ((∑ y, (π y).toReal * l y : ℝ) : EReal)

-- With the divergence finite, the reward per cost is a real number.
private theorem rewardPerCost_eq (q : PMF Y) (r l : Y → ℝ) (β : ℝ) (π : PMF Y)
    (htop : klDiv π.toMeasure q.toMeasure ≠ ⊤) :
    rewardPerCost q r l β π = ((((∑ y, (π y).toReal * r y) -
      β * (klDiv π.toMeasure q.toMeasure).toReal) / ∑ y, (π y).toReal * l y : ℝ) : EReal) := by
  rw [rewardPerCost, ← EReal.coe_ennreal_toReal htop, ← EReal.coe_mul, ← EReal.coe_sub,
    EReal.coe_div]

-- With the divergence infinite, the reward per cost is `-∞`.
private theorem rewardPerCost_eq_bot (q : PMF Y) (r : Y → ℝ) {l : Y → ℝ} (hl : ∀ y, 0 < l y)
    {β : ℝ} (hβ : 0 < β) (π : PMF Y) (htop : klDiv π.toMeasure q.toMeasure = ⊤) :
    rewardPerCost q r l β π = ⊥ := by
  rw [rewardPerCost, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hβ, EReal.sub_top]
  exact EReal.bot_div_of_pos_ne_top (EReal.coe_pos.2 (mean_cost_pos π hl)) (EReal.coe_ne_top _)

variable [MeasurableSingletonClass Y]

-- With the divergence finite, the objective of the reward `r - λ l` at `π` is the real number
-- `E_π r - λ E_π l - β KL(π ‖ q)`.
private theorem promptObjective_price (q : PMF Y) (r l : Y → ℝ) (β lam : ℝ) (π : PMF Y)
    (htop : klDiv π.toMeasure q.toMeasure ≠ ⊤) :
    KLRegularizedReward.promptObjective (fun p : Unit × Y ↦ r p.2 - lam * l p.2) (fun _ ↦ q) β ()
        π = (((∑ y, (π y).toReal * r y) - lam * (∑ y, (π y).toReal * l y) -
          β * (klDiv π.toMeasure q.toMeasure).toReal : ℝ) : EReal) := by
  rw [KLRegularizedReward.promptObjective, ← EReal.coe_ennreal_toReal htop, ← EReal.coe_mul,
    ← EReal.coe_sub]
  congr 1
  have h : ∑ y, (π y).toReal * (r y - lam * l y) =
      ∑ y, (π y).toReal * r y - lam * ∑ y, (π y).toReal * l y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp only [] at h ⊢
  linarith

-- The divergence of a priced policy from the reference is finite.
private theorem klDiv_pricedPolicy_ne_top (q : PMF Y) (r l : Y → ℝ) (β lam : ℝ) :
    klDiv (pricedPolicy q r l β lam).toMeasure q.toMeasure ≠ ⊤ :=
  (KLRegularizedReward.klDiv_optimalPolicy (fun p : Unit × Y ↦ r p.2 - lam * l p.2) (fun _ ↦ q) ()
    β).1

-- The reward per cost of the priced policy at `λ` is `λ + F(λ) / E_{π_λ} l`.
private theorem rewardPerCost_pricedPolicy (q : PMF Y) (r : Y → ℝ) {l : Y → ℝ}
    (hl : ∀ y, 0 < l y) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    rewardPerCost q r l β (pricedPolicy q r l β t) =
      ((t + regularizedValue q r l β t / ∑ y, (pricedPolicy q r l β t y).toReal * l y : ℝ) :
        EReal) := by
  set π := pricedPolicy q r l β t with hπ
  have htop := klDiv_pricedPolicy_ne_top q r l β t
  have hopt := (KLRegularizedReward.promptObjective_eq_iff
    (fun p : Unit × Y ↦ r p.2 - t * l p.2) (fun _ ↦ q) hβ () π).2 rfl
  rw [promptObjective_price q r l β t π htop, ← regularizedValue_eq, EReal.coe_eq_coe_iff] at hopt
  rw [rewardPerCost_eq q r l β π htop, EReal.coe_eq_coe_iff]
  have hE := (mean_cost_pos π hl).ne'
  field_simp
  linarith

/-! ### The theorems -/

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **For positive costs and $\beta \ne 0$, the regularized value of the reward minus a price per
unit of cost, as a function of the price, has exactly one zero.** On a finite set of answers, let
$q$ be a reference distribution, $r(y)$ a reward and $l(y) > 0$ a cost for every answer $y$, and
$\beta \ne 0$. For a price $\lambda$, let $$F(\lambda) = \beta \log \sum_y q(y)\, e^{(r(y) - \lambda
l(y))/\beta}.$$

1. $F$ is strictly decreasing.
2. $F$ is continuous.
3. $F$ has exactly one zero.

Source: for $\beta > 0$, $F(\lambda)$ is the greatest value over distributions $\pi$ of $\sum_y
\pi(y) (r(y) - \lambda l(y)) - \beta\, \mathrm{KL}(\pi \parallel q)$, and that such a function of
the price, for a ratio with a positive denominator, is strictly decreasing and continuous with
exactly one zero is the parametric approach to fractional programming of W. Dinkelbach, *On
Nonlinear Fractional Programming*, Management Science 13, 1967 (not read; unverified). Derived here:
this statement for every $\beta \ne 0$, with its proof. -/
theorem regularizedValue_existsUnique_zero (q : PMF Y) (r l : Y → ℝ) (hl : ∀ y, 0 < l y)
    {β : ℝ} (hβ : β ≠ 0) :
    StrictAnti (regularizedValue q r l β) ∧ Continuous (regularizedValue q r l β) ∧
      ∃! lam, regularizedValue q r l β lam = 0 :=
  ⟨strictAnti_regularizedValue q hl hβ, continuous_regularizedValue q r l β,
    existsUnique_zero q hl hβ⟩

/-- **The greatest reward per unit of cost with a penalty.** On a finite set of answers, let $q$
be a reference distribution, $r(y)$ a reward and $l(y) > 0$ a cost for every answer $y$, and
$\beta > 0$. The relative entropy $\mathrm{KL}(\pi \parallel q)$ takes values in $[0, \infty]$
and is infinite when $\pi$ charges an answer that $q$ never gives. The reward per unit of cost of
a distribution $\pi$ is
$$J(\pi) = \frac{\sum_y \pi(y) r(y) - \beta \mathrm{KL}(\pi \parallel q)}{\sum_y \pi(y) l(y)}
\in [-\infty, \infty),$$
which is $-\infty$ when $\pi$ charges an answer that $q$ never gives. Let $\lambda^*$ be the zero
of $F(\lambda) = \beta \log \sum_y q(y) e^{(r(y) - \lambda l(y))/\beta}$, and let $\pi^*$ be
the distribution
$$\pi^*(y) = \frac{q(y) e^{(r(y) - \lambda^* l(y))/\beta}}
{\sum_{y'} q(y') e^{(r(y') - \lambda^* l(y'))/\beta}}.$$

1. $J(\pi) \le \lambda^*$ for every distribution $\pi$.
2. $J(\pi) = \lambda^*$ exactly when $\pi = \pi^*$.
3. $\pi^*(y) = q(y) e^{(r(y) - \lambda^* l(y))/\beta}$: the sum in the denominator is $1$.

So $\lambda^*$ is the greatest reward per unit of cost, attained only by $\pi^*$.

Source: that the greatest ratio of a function to a positive function is the zero of the parametric
function, and that the maximizers of the ratio are those of the numerator minus that zero times the
denominator, is the parametric approach to fractional programming of W. Dinkelbach, *On Nonlinear
Fractional Programming*, Management Science 13, 1967 (not read; unverified). For two answers with a
uniform reference, $\beta = 1$, rewards $\log 2$ and costs $1$ and $2$, items 1 and 2 are a known
case: C. E. Shannon, *A Mathematical Theory of Communication*, Bell System Technical Journal 27
(1948), Part I: Theorem 8 with Appendix 4 (not read; unverified). Derived here: the statement for
this ratio with a relative-entropy penalty and item 3, with their proofs. -/
theorem reward_per_cost_optimal (q : PMF Y) (r l : Y → ℝ) (hl : ∀ y, 0 < l y) {β : ℝ}
    (hβ : 0 < β) {lam : ℝ} (h0 : regularizedValue q r l β lam = 0) :
    (∀ π : PMF Y, rewardPerCost q r l β π ≤ lam) ∧
    (∀ π : PMF Y, rewardPerCost q r l β π = lam ↔ π = pricedPolicy q r l β lam) ∧
    ∀ y, (pricedPolicy q r l β lam y).toReal = (q y).toReal * Real.exp ((r y - lam * l y) / β) := by
  -- the partition function at `λ*` is `1`
  have hZ1 : KLRegularizedReward.partitionFunction (fun p : Unit × Y ↦ r p.2 - lam * l p.2)
      (fun _ ↦ q) β () = 1 := by
    have hpos := KLRegularizedReward.partitionFunction_pos (fun p : Unit × Y ↦ r p.2 - lam * l p.2)
      (fun _ ↦ q) β ()
    rw [regularizedValue_eq, mul_eq_zero, or_iff_right hβ.ne'] at h0
    exact Real.eq_one_of_pos_of_log_eq_zero hpos h0
  have hval : β * Real.log (KLRegularizedReward.partitionFunction
      (fun p : Unit × Y ↦ r p.2 - lam * l p.2) (fun _ ↦ q) β ()) = 0 := by
    rw [hZ1, Real.log_one, mul_zero]
  -- for a policy with finite divergence, the objective of the reward `r - λ* l` is at most `0`
  have hle : ∀ π : PMF Y, klDiv π.toMeasure q.toMeasure ≠ ⊤ →
      (∑ y, (π y).toReal * r y) - lam * (∑ y, (π y).toReal * l y) -
        β * (klDiv π.toMeasure q.toMeasure).toReal ≤ 0 := by
    intro π htop
    have := KLRegularizedReward.promptObjective_le (fun p : Unit × Y ↦ r p.2 - lam * l p.2)
      (fun _ ↦ q) hβ () π
    rwa [promptObjective_price q r l β lam π htop, hval, EReal.coe_le_coe_iff] at this
  have hiff : ∀ π : PMF Y, klDiv π.toMeasure q.toMeasure ≠ ⊤ →
      ((∑ y, (π y).toReal * r y) - lam * (∑ y, (π y).toReal * l y) -
        β * (klDiv π.toMeasure q.toMeasure).toReal = 0 ↔ π = pricedPolicy q r l β lam) := by
    intro π htop
    have := KLRegularizedReward.promptObjective_eq_iff (fun p : Unit × Y ↦ r p.2 - lam * l p.2)
      (fun _ ↦ q) hβ () π
    rwa [promptObjective_price q r l β lam π htop, hval, EReal.coe_eq_coe_iff] at this
  refine ⟨fun π ↦ ?_, fun π ↦ ?_, fun y ↦ ?_⟩
  · by_cases htop : klDiv π.toMeasure q.toMeasure = ⊤
    · rw [rewardPerCost_eq_bot q r hl hβ π htop]
      exact bot_le
    · rw [rewardPerCost_eq q r l β π htop, EReal.coe_le_coe_iff,
        div_le_iff₀ (mean_cost_pos π hl)]
      linarith [hle π htop]
  · by_cases htop : klDiv π.toMeasure q.toMeasure = ⊤
    · rw [rewardPerCost_eq_bot q r hl hβ π htop]
      constructor
      · intro h
        exact absurd h (EReal.bot_ne_coe lam)
      · rintro rfl
        exact absurd htop (klDiv_pricedPolicy_ne_top q r l β lam)
    · rw [rewardPerCost_eq q r l β π htop, EReal.coe_eq_coe_iff,
        div_eq_iff (mean_cost_pos π hl).ne', ← hiff π htop]
      constructor <;> intro h <;> linarith
  · rw [pricedPolicy, KLRegularizedReward.optimalPolicy_toReal, hZ1, div_one]

/-- **For positive costs and $\beta > 0$, iterating on the price converges to the greatest reward
per unit of cost.** On a finite set of answers, let $q$ be a reference distribution, $r(y)$ a reward
and $l(y) > 0$ a cost for every answer $y$, and $\beta > 0$. Let $F(\lambda) = \beta \log \sum_y
q(y) e^{(r(y) - \lambda l(y))/\beta}$, let $\lambda^*$ be its zero, and for a price $\lambda$ let
$$\pi_\lambda(y) = \frac{q(y) e^{(r(y) - \lambda l(y))/\beta}} {\sum_{y'} q(y') e^{(r(y') - \lambda
l(y'))/\beta}}.$$ The reward per unit of cost of a distribution $\pi$ is $J(\pi) = (\sum_y \pi(y)
r(y) - \beta \mathrm{KL}(\pi \parallel q)) / \sum_y \pi(y) l(y)$, in $[-\infty, \infty)$, and
$-\infty$ when $\pi$ charges an answer that $q$ never gives.

1. $J(\pi_\lambda) = \lambda + F(\lambda) / \sum_y \pi_\lambda(y) l(y)$ for every price
   $\lambda$; in particular $J(\pi_\lambda)$ is a real number.
2. From any starting point $s_0$, the prices $s_{k+1} = J(\pi_{s_k})$ satisfy:
   $s_{k+1} \le \lambda^*$ for every $k$; $s_k \le s_{k+1}$ whenever $s_k \le \lambda^*$, which
   holds from $k = 1$ on; for every lower bound $c$ and upper bound $C$ of the costs, a step from
   $s_k \le \lambda^*$ satisfies $\lambda^* - s_{k+1} \le (1 - c/C)(\lambda^* - s_k)$; and
   $s_k \to \lambda^*$.

Source: the iteration that takes as next price the ratio of a maximizer of the numerator minus the
current price times the denominator is the algorithm of W. Dinkelbach, *On Nonlinear Fractional
Programming*, Management Science 13, 1967 (not read; unverified), whose prices converge to the
greatest ratio. Derived here: item 1, the monotonicity from $k = 1$ on and the factor $1 - c/C$ for
this ratio with a relative-entropy penalty, with their proofs. -/
theorem reward_per_cost_iteration (q : PMF Y) (r l : Y → ℝ) (hl : ∀ y, 0 < l y) {β : ℝ}
    (hβ : 0 < β) {lam : ℝ} (h0 : regularizedValue q r l β lam = 0) :
    (∀ t, rewardPerCost q r l β (pricedPolicy q r l β t) =
      ((t + regularizedValue q r l β t / ∑ y, (pricedPolicy q r l β t y).toReal * l y : ℝ) :
        EReal)) ∧
    ∀ s : ℕ → ℝ, (∀ k, (s (k + 1) : EReal) = rewardPerCost q r l β (pricedPolicy q r l β (s k))) →
      (∀ k, s (k + 1) ≤ lam) ∧ (∀ k, s k ≤ lam → s k ≤ s (k + 1)) ∧
      (∀ k (c C : ℝ), (∀ y, c ≤ l y) → (∀ y, l y ≤ C) → s k ≤ lam →
        lam - s (k + 1) ≤ (1 - c / C) * (lam - s k)) ∧
      Tendsto s atTop (𝓝 lam) := by
  have hF := rewardPerCost_pricedPolicy q r hl hβ
  have hopt := reward_per_cost_optimal q r l hl hβ h0
  have hanti := strictAnti_regularizedValue q (r := r) hl hβ.ne'
  -- for a price `t ≤ λ*` and a lower bound `c` of the costs, `F(t) ≥ (λ* - t) c`
  have hlow : ∀ t c, (∀ y, c ≤ l y) → t ≤ lam → (lam - t) * c ≤ regularizedValue q r l β t := by
    intro t c hc ht
    have hZ1 : ∑ y, (q y).toReal * Real.exp ((r y - lam * l y) / β) = 1 := by
      have hpos := sum_pos' q r l β lam
      rw [regularizedValue, mul_eq_zero, or_iff_right hβ.ne'] at h0
      exact Real.eq_one_of_pos_of_log_eq_zero hpos h0
    have hge : Real.exp ((lam - t) * c / β) ≤
        ∑ y, (q y).toReal * Real.exp ((r y - t * l y) / β) := by
      calc Real.exp ((lam - t) * c / β)
          = (∑ y, (q y).toReal * Real.exp ((r y - lam * l y) / β)) *
              Real.exp ((lam - t) * c / β) := by rw [hZ1, one_mul]
        _ = ∑ y, (q y).toReal * (Real.exp ((r y - lam * l y) / β) *
              Real.exp ((lam - t) * c / β)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ ≤ ∑ y, (q y).toReal * Real.exp ((r y - t * l y) / β) := by
            refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
            exact div_le_div_of_nonneg_right (by nlinarith [hc y]) hβ.le
    have := Real.log_le_log (Real.exp_pos _) hge
    rw [Real.log_exp] at this
    simp only [regularizedValue]
    have h2 := mul_le_mul_of_nonneg_left this hβ.le
    rwa [mul_div_cancel₀ _ hβ.ne'] at h2
  refine ⟨hF, fun s hs ↦ ?_⟩
  -- the iteration as real numbers
  have hstep : ∀ k, s (k + 1) = s k + regularizedValue q r l β (s k) /
      ∑ y, (pricedPolicy q r l β (s k) y).toReal * l y := fun k ↦ by
    have := hs k
    rw [hF] at this
    exact EReal.coe_eq_coe_iff.1 this
  have hup : ∀ k, s (k + 1) ≤ lam := fun k ↦ by
    have := hopt.1 (pricedPolicy q r l β (s k))
    rw [← hs k] at this
    exact EReal.coe_le_coe_iff.1 this
  have hmono : ∀ k, s k ≤ lam → s k ≤ s (k + 1) := by
    intro k hk
    rw [hstep k]
    have hFk : 0 ≤ regularizedValue q r l β (s k) := by
      rw [← h0]
      exact hanti.antitone hk
    have := div_nonneg hFk (mean_cost_pos (pricedPolicy q r l β (s k)) hl).le
    linarith
  have hrate : ∀ k (c C : ℝ), (∀ y, c ≤ l y) → (∀ y, l y ≤ C) → s k ≤ lam →
      lam - s (k + 1) ≤ (1 - c / C) * (lam - s k) := by
    intro k c C hc hC hk
    obtain ⟨y₀, -⟩ := exists_pos q
    have hCpos : 0 < C := lt_of_lt_of_le (hl y₀) (hC y₀)
    set E := ∑ y, (pricedPolicy q r l β (s k) y).toReal * l y with hEdef
    have hE : 0 < E := mean_cost_pos _ hl
    have hEC : E ≤ C := mean_cost_le _ hC
    rcases le_or_gt c 0 with hc0 | hc0
    · have h1 : 1 ≤ 1 - c / C := by
        have : c / C ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc0 hCpos.le
        linarith
      have := hmono k hk
      nlinarith
    · have hFk := hlow (s k) c hc hk
      rw [hstep k, ← hEdef]
      have h1 : (lam - s k) * c / E ≤ regularizedValue q r l β (s k) / E :=
        div_le_div_of_nonneg_right hFk hE.le
      have h2 : c / C ≤ c / E := div_le_div_of_nonneg_left hc0.le hE hEC
      have h3 : (lam - s k) * (c / C) ≤ (lam - s k) * c / E := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h2 (by linarith)
      nlinarith
  refine ⟨hup, hmono, hrate, ?_⟩
  -- geometric convergence from step `1` on
  obtain ⟨y₀, -⟩ := exists_pos q
  have hne : (univ : Finset Y).Nonempty := ⟨y₀, Finset.mem_univ _⟩
  obtain ⟨ya, -, ha⟩ := Finset.exists_min_image univ l hne
  obtain ⟨yb, -, hb⟩ := Finset.exists_max_image univ l hne
  set ρ := 1 - l ya / l yb with hρ
  have hρ0 : 0 ≤ ρ := by
    have : l ya / l yb ≤ 1 := (div_le_one (hl yb)).2 (hb ya (Finset.mem_univ _))
    linarith
  have hρ1 : ρ < 1 := by
    have : 0 < l ya / l yb := div_pos (hl ya) (hl yb)
    linarith
  have hgeo : ∀ k, lam - s (k + 1) ≤ ρ ^ k * (lam - s 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hrate (k + 1) (l ya) (l yb) (fun y ↦ ha y (Finset.mem_univ _))
        (fun y ↦ hb y (Finset.mem_univ _)) (hup k)
      calc lam - s (k + 1 + 1) ≤ ρ * (lam - s (k + 1)) := this
        _ ≤ ρ * (ρ ^ k * (lam - s 1)) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * (lam - s 1) := by ring
  have hlim : Tendsto (fun k ↦ ρ ^ k * (lam - s 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (lam - s 1)
  have hshift : Tendsto (fun k ↦ s (k + 1)) atTop (𝓝 lam) := by
    have h0' : Tendsto (fun k ↦ lam - s (k + 1)) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ by linarith [hup k]) hgeo hlim
    have := h0'.const_sub lam
    simpa using this
  exact (tendsto_add_atTop_iff_nat 1).1 hshift

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **With positive costs and without a penalty, the best reward per unit of cost is that of one
answer.** On a finite set of answers, let $r(y)$ be a reward and $l(y) > 0$ a cost for every answer
$y$.

1. For every distribution $\pi$ there is an answer $y$ with $\pi(y) > 0$ and
   $\sum_z \pi(z) r(z) / \sum_z \pi(z) l(z) \le r(y)/l(y)$.
2. The point mass at an answer $y$ has the ratio $r(y)/l(y)$.

Source: derived here. -/
theorem exists_answer_ratio_ge (r l : Y → ℝ) (hl : ∀ y, 0 < l y) :
    (∀ π : PMF Y, ∃ y, π y ≠ 0 ∧
      (∑ y, (π y).toReal * r y) / (∑ y, (π y).toReal * l y) ≤ r y / l y) ∧
    ∀ y, (∑ z, ((PMF.pure y) z).toReal * r z) / (∑ z, ((PMF.pure y) z).toReal * l z) =
      r y / l y := by
  classical
  refine ⟨fun π ↦ ?_, fun y ↦ ?_⟩
  swap
  · have e : ∀ f : Y → ℝ, ∑ z, ((PMF.pure y) z).toReal * f z = f y := by
      intro f
      rw [Finset.sum_eq_single y (fun z _ hz ↦ by simp [PMF.pure_apply, hz]) (by simp)]
      simp [PMF.pure_apply]
    rw [e r, e l]
  obtain ⟨y₀, hy₀⟩ := exists_pos π
  have hne : (univ.filter fun y ↦ π y ≠ 0).Nonempty :=
    ⟨y₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦ by simp [h] at hy₀⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ (fun y ↦ r y / l y) hne
  have hyπ : π y ≠ 0 := (Finset.mem_filter.1 hy).2
  refine ⟨y, hyπ, ?_⟩
  rw [div_le_iff₀ (mean_cost_pos π hl), Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : π z = 0
  · simp [hz]
  · have h := hmax z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)
    rw [div_le_iff₀ (hl z)] at h
    have := mul_le_mul_of_nonneg_left h (ENNReal.toReal_nonneg (a := π z))
    linarith

end Cslib.MachineLearning.RewardPerCost
