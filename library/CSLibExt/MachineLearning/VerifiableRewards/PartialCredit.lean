/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedSensitivity
public import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
public import MathlibExt.InformationTheory.InformationMeasures
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import MathlibExt.Probability.FiniteProbability

/-!
# Partial credit for wrong answers and the accuracy of the KL-regularized optimum

A program that passes nine tests out of ten is wrong. Rewarding it with $0.9$ instead of $0$ gives a
signal when right answers are rare. Compared with the all-or-nothing reward at the same penalty,
such partial credit never raises the accuracy of the policy that maximizes the expected reward minus
a relative-entropy penalty, and it does not change its limit $1$ when the penalty vanishes, as long
as every credit is below $1$ and right answers have positive reference probability.

Let $Y$ be a finite set of answers, $\pi_0$ a reference law on $Y$ and $C \subseteq Y$ the set of
right answers, with reference accuracy $p = \pi_0(C)$. For a reward $f$ and a penalty
$\beta > 0$, the maximizer of $\mathbb{E}_\pi f - \beta\, \mathrm{KL}(\pi \,\|\, \pi_0)$ is
$\pi_f(y) \propto \pi_0(y) e^{f(y)/\beta}$. The all-or-nothing reward is $1$ on $C$ and $0$
elsewhere; a partial credit is a reward $f$ with $f = 1$ on $C$ and $f \ge 0$ on the wrong answers.

* `accuracy_mono`: for $\beta \ge 0$, if $f \le g$ on $C$ and $g \le f$ off $C$, then
  $\pi_f(C) \le \pi_g(C)$ (for $\beta = 0$ both laws are $\pi_0$).
* `accuracy_le_allOrNothing`: for $\beta > 0$ and a partial credit $f$, the accuracy $\pi_f(C)$ is
  at most that of the all-or-nothing reward, which is
  $p e^{1/\beta} / (p e^{1/\beta} + 1 - p)$; when $p > 0$, equality holds exactly when $f = 0$ on
  every wrong answer of positive reference probability.
* `accuracy_le_of_klDiv_le`: every law $\pi$ satisfies
  $d(\pi(C), p) \le \mathrm{KL}(\pi \,\|\, \pi_0)$, where $d$ is the relative entropy between
  Bernoulli laws; the all-or-nothing optimum attains this bound for every $\beta$; and for
  $\beta > 0$, every law at most as far from $\pi_0$ as the all-or-nothing optimum has at most its
  accuracy.
* `partial_credit_odds`: for $\beta \ge 0$ and $f = 1$ on $C$, if $f \le m$ on the wrong answers
  then, with $t/0$ read as $0$, the odds $\pi_f(C) / (1 - \pi_f(C))$ are at least $p / (1 - p)$
  times $e^{(1 - m)/\beta}$; if a wrong answer $y_0$ has $f(y_0) \ge 1$, then $\pi_f(C) \le p / (p +
  \pi_0(y_0))$.
* `accuracy_tendsto_one`: if $f = 1$ on $C$, $p > 0$ and $f \le m$ on the wrong answers with
  $m < 1$, then $\pi_f(C) \to 1$ as $\beta \to 0$ from above.

So partial credit never gains accuracy at a given penalty, and no law at most as far from the
reference as the all-or-nothing optimum does better. When right answers have positive reference
probability and every credit is below $1$, the accuracy still tends to one as the penalty vanishes;
full credit on a wrong answer $y_0$ of positive reference probability, as from a verifier that is
fooled, keeps it at most $p / (p + \pi_0(y_0)) < 1$ for every penalty $\beta \ge 0$. The statements
are about the optimum of the regularized objective, not about how fast it is learned.

## Implementation notes

The optimum is the KL-regularized optimal policy for one prompt. Its accuracy is $A / (A + B)$,
where $A$ and $B$ are the tilted masses $\sum \pi_0(y) e^{f(y)/\beta}$ of the right and of the
wrong answers. The lower bound by the Bernoulli relative entropy is the data-processing inequality
for the indicator of the right answers. The comparison at equal divergence comes from the
optimality of the all-or-nothing optimum for its own objective.

## References

* [L. Ouyang et al., *Training Language Models to Follow Instructions with Human Feedback*, NeurIPS
  2022 (not read; unverified)][ouyang2022training], for the maximization of a reward minus a
  relative-entropy penalty to a reference policy.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, Corollary 2.19 (p. 35), §14.3, Theorem 14.8 (p. 282), Theorem 15.11 (pp. 303–304) and
  Proposition 15.14, (15.33), p. 308 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.PartialCredit

open Finset Real MeasureTheory InformationTheory Filter Topology
open Cslib.MachineLearning.KLRegularizedReward

variable {Y : Type*} [Fintype Y]

/-- **Reference law tilted by a reward.** Let $Y$ be a finite set, $\pi_0$ a probability mass
function on $Y$, $f$ a real function on $Y$ and $\beta$ a real number. The tilted law is $\pi_f(y) =
\pi_0(y)\, e^{f(y)/\beta} / \sum_{y'} \pi_0(y')\, e^{f(y')/\beta}$, where $f(y)/\beta$ is read as
$0$ when $\beta = 0$. For $\beta > 0$ it is the law that maximizes the expected value of $f$ minus
$\beta$ times the relative entropy from $\pi_0$.

Source: introduced here as notation. -/
noncomputable def tilt (π₀ : PMF Y) (f : Y → ℝ) (β : ℝ) : PMF Y :=
  optimalPolicy (fun q : Unit × Y => f q.2) (fun _ => π₀) β ()

/-- **All-or-nothing reward.** For a finite set $C$ of right answers, the reward of an answer $y$ is
$1$ if $y \in C$ and $0$ otherwise.

Source: introduced here as notation. -/
def allOrNothing [DecidableEq Y] (C : Finset Y) (y : Y) : ℝ := if y ∈ C then 1 else 0

/-- **Accuracy of a law of answers.** For a probability mass function $\nu$ on a finite set $Y$ of
answers and a set $C \subseteq Y$ of right answers, the accuracy is $\nu(C) = \sum_{y \in C}
\nu(y)$, a number in $[0, 1]$.

Source: introduced here as notation. -/
noncomputable def accuracy (ν : PMF Y) (C : Finset Y) : unitInterval :=
  ⟨∑ y ∈ C, (ν y).toReal, sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
    (MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one ν) ▸
      sum_le_sum_of_subset_of_nonneg (subset_univ C) fun _ _ _ => ENNReal.toReal_nonneg⟩

-- The accuracy as a real number.
private lemma accuracy_coe (ν : PMF Y) (C : Finset Y) :
    (accuracy ν C : ℝ) = ∑ y ∈ C, (ν y).toReal := rfl

-- The accuracy of the tilt: the tilted mass `A` of the right answers over `A + B`, where `B` is
-- the tilted mass of the wrong ones.
private lemma accuracy_tilt [DecidableEq Y] (π₀ : PMF Y) (C : Finset Y) (f : Y → ℝ) (β : ℝ) :
    (accuracy (tilt π₀ f β) C : ℝ) =
      (∑ y ∈ C, (π₀ y).toReal * exp (f y / β)) /
        ((∑ y ∈ C, (π₀ y).toReal * exp (f y / β)) +
          ∑ y ∈ Cᶜ, (π₀ y).toReal * exp (f y / β)) := by
  rw [accuracy_coe, sum_add_sum_compl, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [tilt, optimalPolicy_toReal]
  rfl

omit [Fintype Y] in
-- The tilted masses are nonnegative.
private lemma tilted_nonneg (π₀ : PMF Y) (s : Finset Y) (f : Y → ℝ) (β : ℝ) :
    0 ≤ ∑ y ∈ s, (π₀ y).toReal * exp (f y / β) :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le

-- The total tilted mass is positive.
private lemma tilted_total_pos [DecidableEq Y] (π₀ : PMF Y) (C : Finset Y) (f : Y → ℝ) (β : ℝ) :
    0 < (∑ y ∈ C, (π₀ y).toReal * exp (f y / β)) + ∑ y ∈ Cᶜ, (π₀ y).toReal * exp (f y / β) := by
  rw [sum_add_sum_compl]
  have := partitionFunction_pos (fun q : Unit × Y => f q.2) (fun _ => π₀) β ()
  simpa [partitionFunction] using this

-- `a / (a + b)` increases with `a` and decreases with `b`.
private lemma div_add_le_div_add {a b a' b' : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b') (hab : 0 < a + b)
    (hab' : 0 < a' + b') (h1 : a ≤ a') (h2 : b' ≤ b) : a / (a + b) ≤ a' / (a' + b') := by
  rw [div_le_div_iff₀ hab hab']
  nlinarith [mul_le_mul h1 h2 hb' (ha.trans h1)]

/-- **For $\beta \ge 0$, more credit to right answers and less to wrong ones never lowers the
accuracy.** Let $Y$ be a finite set of answers, $\pi_0$ a probability mass function on $Y$ (the
reference law) and $C \subseteq Y$ the set of right answers. For a reward $f : Y \to \mathbb{R}$ and
$\beta \in \mathbb{R}$, let $\pi_f(y) = \pi_0(y) e^{f(y)/\beta} / \sum_{y'} \pi_0(y')
e^{f(y')/\beta}$, where $f(y)/\beta$ is read as $0$ when $\beta = 0$; for $\beta > 0$ this is the
law that maximizes the expected reward minus $\beta$ times the relative entropy from $\pi_0$. The
accuracy of a law $\pi$ is $\pi(C)$. Let $\beta \ge 0$ and let $f, g : Y \to \mathbb{R}$ satisfy
$f(y) \le g(y)$ for $y \in C$ and $g(y) \le f(y)$ for $y \notin C$. Then $\pi_f(C) \le \pi_g(C)$.

Source: derived here. -/
theorem accuracy_mono {π₀ : PMF Y} {C : Finset Y} {f g : Y → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hC : ∀ y ∈ C, f y ≤ g y) (hW : ∀ y ∉ C, g y ≤ f y) :
    (accuracy (tilt π₀ f β) C : ℝ) ≤ accuracy (tilt π₀ g β) C := by
  classical
  rw [accuracy_tilt, accuracy_tilt]
  refine div_add_le_div_add (tilted_nonneg π₀ C f β) (tilted_nonneg π₀ Cᶜ g β)
    (tilted_total_pos π₀ C f β) (tilted_total_pos π₀ C g β) ?_ ?_
  · exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (div_le_div_of_nonneg_right (hC y hy) hβ)) ENNReal.toReal_nonneg
  · exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (div_le_div_of_nonneg_right (hW y (mem_compl.1 hy)) hβ))
      ENNReal.toReal_nonneg

-- The real mass of the wrong answers is one minus the accuracy.
private lemma sum_compl_toReal [DecidableEq Y] (ν : PMF Y) (C : Finset Y) :
    ∑ y ∈ Cᶜ, (ν y).toReal = 1 - accuracy ν C := by
  have h := sum_add_sum_compl C (fun y => (ν y).toReal)
  rw [MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one] at h
  rw [accuracy_coe]
  linarith

-- For a reward equal to `1` on the right answers, their tilted mass is `p e^{1/β}`.
private lemma tilted_right {π₀ : PMF Y} {C : Finset Y} {f : Y → ℝ} (hf1 : ∀ y ∈ C, f y = 1)
    (β : ℝ) : ∑ y ∈ C, (π₀ y).toReal * exp (f y / β) = accuracy π₀ C * exp (1 / β) := by
  rw [accuracy_coe, sum_mul]
  exact sum_congr rfl fun y hy => by rw [hf1 y hy]

-- For the all-or-nothing reward, the tilted mass of the wrong answers is `1 - p`.
private lemma tilted_wrong_allOrNothing [DecidableEq Y] (π₀ : PMF Y) (C : Finset Y) (β : ℝ) :
    ∑ y ∈ Cᶜ, (π₀ y).toReal * exp (allOrNothing C y / β) = 1 - accuracy π₀ C := by
  rw [← sum_compl_toReal]
  refine sum_congr rfl fun y hy => ?_
  simp [allOrNothing, mem_compl.1 hy]

/-- **At the same positive penalty, partial credit never raises the accuracy; when right answers
have positive reference probability, it lowers it exactly when some wrong answer of positive
reference probability gets a nonzero credit.** Let $Y$ be a finite set of answers, $\pi_0$ a
probability mass function on $Y$ (the reference law) and $C \subseteq Y$ the set of right answers.
For a reward $f : Y \to \mathbb{R}$ and $\beta \in \mathbb{R}$, let $\pi_f(y) = \pi_0(y)
e^{f(y)/\beta} / \sum_{y'} \pi_0(y') e^{f(y')/\beta}$, where $f(y)/\beta$ is read as $0$ when
$\beta = 0$; for $\beta > 0$ this is the law that maximizes the expected reward minus $\beta$ times
the relative entropy from $\pi_0$. The accuracy of a law $\pi$ is $\pi(C)$. The all-or-nothing
reward is $1$ on $C$ and $0$ elsewhere; write $p = \pi_0(C)$ and $\pi_{\mathrm{aon}}$ for the law of
the all-or-nothing reward. Let $\beta > 0$ and let $f$ satisfy $f = 1$ on $C$ and $f \ge 0$ off $C$.
Then:

1. $\pi_f(C) \le \pi_{\mathrm{aon}}(C)$;
2. $\pi_{\mathrm{aon}}(C) = p e^{1/\beta} / (p e^{1/\beta} + 1 - p)$;
3. if $p > 0$, then $\pi_f(C) = \pi_{\mathrm{aon}}(C)$ if and only if $f(y) = 0$ for every
   $y \notin C$ with $\pi_0(y) \neq 0$.

Source: item 2, the accuracy of the optimum of the all-or-nothing reward, is also the theorem
`success_optimalPolicy` of the module `BinaryRewardTilt`, for every reward with values $0$ and $1$.
Derived here: items 1 and 3, with their proofs. -/
theorem accuracy_le_allOrNothing [DecidableEq Y] {π₀ : PMF Y} {C : Finset Y} {f : Y → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf1 : ∀ y ∈ C, f y = 1) (hf0 : ∀ y ∉ C, 0 ≤ f y) :
    (accuracy (tilt π₀ f β) C : ℝ) ≤ accuracy (tilt π₀ (allOrNothing C) β) C ∧
    (accuracy (tilt π₀ (allOrNothing C) β) C : ℝ) =
      accuracy π₀ C * exp (1 / β) / (accuracy π₀ C * exp (1 / β) + 1 - accuracy π₀ C) ∧
    (0 < (accuracy π₀ C : ℝ) → ((accuracy (tilt π₀ f β) C : ℝ) =
      accuracy (tilt π₀ (allOrNothing C) β) C ↔ ∀ y ∉ C, π₀ y ≠ 0 → f y = 0)) := by
  have hR : ∀ y ∈ C, allOrNothing C y = 1 := fun y hy => by simp [allOrNothing, hy]
  have hW : ∀ y ∉ C, allOrNothing C y = 0 := fun y hy => by simp [allOrNothing, hy]
  have hform : (accuracy (tilt π₀ (allOrNothing C) β) C : ℝ) =
      accuracy π₀ C * exp (1 / β) / (accuracy π₀ C * exp (1 / β) + 1 - accuracy π₀ C) := by
    rw [accuracy_tilt, tilted_right hR, tilted_wrong_allOrNothing]
    ring_nf
  refine ⟨accuracy_mono hβ.le (fun y hy => by rw [hf1 y hy, hR y hy])
    (fun y hy => by rw [hW y hy]; exact hf0 y hy), hform, fun hp => ?_⟩
  rw [hform, accuracy_tilt, tilted_right hf1]
  set p : ℝ := (accuracy π₀ C : ℝ)
  set B := ∑ y ∈ Cᶜ, (π₀ y).toReal * exp (f y / β) with hBdef
  have hE := exp_pos (1 / β)
  have hpE : 0 < p * exp (1 / β) := mul_pos hp hE
  have hB0 : 0 ≤ B := tilted_nonneg π₀ Cᶜ f β
  have hp1 : (p : ℝ) ≤ 1 := (accuracy π₀ C).2.2
  -- The excess of the wrong answers' tilted mass over `1 - p` is a sum of nonnegative terms.
  have hexcess : B - (1 - p) = ∑ y ∈ Cᶜ, (π₀ y).toReal * (exp (f y / β) - 1) := by
    rw [← sum_compl_toReal, hBdef, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  have hterm0 : ∀ y ∈ Cᶜ, 0 ≤ (π₀ y).toReal * (exp (f y / β) - 1) := fun y hy =>
    mul_nonneg ENNReal.toReal_nonneg
      (sub_nonneg.2 (one_le_exp (div_nonneg (hf0 y (mem_compl.1 hy)) hβ.le)))
  rw [div_eq_div_iff (by linarith) (by linarith)]
  constructor
  · intro h y hy hπ
    have hB : B = 1 - p := by
      have := mul_left_cancel₀ hpE.ne' (show p * exp (1 / β) * (p * exp (1 / β) + B) =
        p * exp (1 / β) * (p * exp (1 / β) + 1 - p) by linarith)
      linarith
    have hsum : ∑ y ∈ Cᶜ, (π₀ y).toReal * (exp (f y / β) - 1) = 0 := by
      rw [← hexcess, hB, sub_self]
    have ht := (sum_eq_zero_iff_of_nonneg hterm0).1 hsum y (mem_compl.2 hy)
    have hπ' : (π₀ y).toReal ≠ 0 := by
      rw [Ne, ENNReal.toReal_eq_zero_iff, not_or]
      exact ⟨hπ, π₀.apply_ne_top y⟩
    have he : exp (f y / β) = 1 := by
      have := (mul_eq_zero.1 ht).resolve_left hπ'
      linarith
    have := (exp_eq_one_iff _).1 he
    rwa [div_eq_zero_iff, or_iff_left hβ.ne'] at this
  · intro h
    have hsum : ∑ y ∈ Cᶜ, (π₀ y).toReal * (exp (f y / β) - 1) = 0 := by
      refine sum_eq_zero fun y hy => ?_
      by_cases hπ : π₀ y = 0
      · simp [hπ]
      · simp [h y (mem_compl.1 hy) hπ]
    have hB : B = 1 - p := by linarith [hexcess]
    rw [hB]
    ring

/-! ### The same distance from the reference -/

section Divergence

variable [MeasurableSpace Y] [MeasurableSingletonClass Y] [DecidableEq Y]

omit [DecidableEq Y] in
-- The probability of the set of right answers is the accuracy.
private lemma real_coe_eq_accuracy (ν : PMF Y) (C : Finset Y) :
    (⟨ν.toMeasure.real (C : Set Y), by simp⟩ : unitInterval) = accuracy ν C := by
  apply Subtype.ext
  change ν.toMeasure.real (C : Set Y) = _
  rw [measureReal_def, PMF.toMeasure_apply_finset, ENNReal.toReal_sum fun y _ => ν.apply_ne_top y]
  rfl

/-- **For a positive penalty, no law at most as far from the reference as the all-or-nothing
optimum has a larger accuracy; for every penalty, this optimum has the least divergence among the
laws of its accuracy.** Let $Y$ be a finite set of answers, $\pi_0$ a probability mass function on
$Y$ (the reference law) and $C \subseteq Y$ the set of right answers. For a reward
$f : Y \to \mathbb{R}$ and $\beta \in \mathbb{R}$, let
$\pi_f(y) = \pi_0(y) e^{f(y)/\beta} / \sum_{y'} \pi_0(y') e^{f(y')/\beta}$, where $f(y)/\beta$ is
read as $0$ when $\beta = 0$; for $\beta > 0$ this is the law that maximizes the expected reward
minus $\beta$ times the relative entropy from $\pi_0$. The accuracy of a law $\pi$ is $\pi(C)$. The
all-or-nothing reward is $1$ on $C$ and $0$ elsewhere; write $p = \pi_0(C)$ and
$\pi_{\mathrm{aon}}$ for the law of the all-or-nothing reward. Let $d(a, b)$ be the relative
entropy of the Bernoulli law of parameter $a$ from that of parameter $b$, and $\mathrm{KL}$ the
relative entropy, both with values in $[0, \infty]$. Then:

1. $d(\pi(C), p) \le \mathrm{KL}(\pi \,\|\, \pi_0)$ for every law $\pi$ on $Y$;
2. $\mathrm{KL}(\pi_{\mathrm{aon}} \,\|\, \pi_0) = d(\pi_{\mathrm{aon}}(C), p)$;
3. if $\beta > 0$, every law $\pi$ with
   $\mathrm{KL}(\pi \,\|\, \pi_0) \le \mathrm{KL}(\pi_{\mathrm{aon}} \,\|\, \pi_0)$ satisfies
   $\pi(C) \le \pi_{\mathrm{aon}}(C)$.

Source: items 1 and 3, and a consequence of items 1 and 2, are known: Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, author edition of August 16, 2024: Corollary 2.19, p.
35 (not read; unverified), the data-processing inequality, for item 1, which is also the case of the
indicator of the right answers as a test of §14.3, Theorem 14.8, p. 282 (not read; unverified);
Theorem 15.11, pp. 303–304 (not read; unverified), with the indicator of the right answers as the
statistic, for item 3: the tilted law is the only law of least divergence among the laws whose
accuracy is at least its own; and Proposition 15.14, (15.33), p. 308 (not read; unverified), for the
least divergence of the all-or-nothing optimum among the laws of its accuracy, which items 1 and 2
give. Derived here: the equality of item 2, with its proof. -/
theorem accuracy_le_of_klDiv_le {π₀ : PMF Y} {C : Finset Y} {β : ℝ} :
    (∀ ν : PMF Y, MathlibExt.InformationTheory.binaryRelativeEntropy (accuracy ν C)
      (accuracy π₀ C) ≤ klDiv ν.toMeasure π₀.toMeasure) ∧
    klDiv (tilt π₀ (allOrNothing C) β).toMeasure π₀.toMeasure =
      MathlibExt.InformationTheory.binaryRelativeEntropy
        (accuracy (tilt π₀ (allOrNothing C) β) C) (accuracy π₀ C) ∧
    (0 < β → ∀ ν : PMF Y, klDiv ν.toMeasure π₀.toMeasure ≤
      klDiv (tilt π₀ (allOrNothing C) β).toMeasure π₀.toMeasure →
        (accuracy ν C : ℝ) ≤ accuracy (tilt π₀ (allOrNothing C) β) C) := by
  set r : Unit × Y → ℝ := fun q => allOrNothing C q.2 with hr
  have htilt : tilt π₀ (allOrNothing C) β = optimalPolicy r (fun _ => π₀) β () := rfl
  have hKL := klDiv_optimalPolicy r (fun _ => π₀) () β
  -- The expected all-or-nothing reward of a law is its accuracy.
  have hexp : ∀ ν : PMF Y, ∑ y, (ν y).toReal * r ((), y) = accuracy ν C := by
    intro ν
    rw [accuracy_coe]
    simp [hr, allOrNothing, mul_ite, sum_ite_mem]
  have hZ : partitionFunction r (fun _ => π₀) β () =
      accuracy π₀ C * exp (1 / β) + (1 - accuracy π₀ C) := by
    have hR : ∀ y ∈ C, allOrNothing C y = 1 := fun y hy => by simp [allOrNothing, hy]
    rw [partitionFunction, ← sum_add_sum_compl C, ← tilted_right hR,
      ← tilted_wrong_allOrNothing π₀ C β]
  have hacc : (accuracy (tilt π₀ (allOrNothing C) β) C : ℝ) =
      accuracy π₀ C * exp (1 / β) / (accuracy π₀ C * exp (1 / β) + (1 - accuracy π₀ C)) := by
    have hR : ∀ y ∈ C, allOrNothing C y = 1 := fun y hy => by simp [allOrNothing, hy]
    rw [accuracy_tilt, tilted_right hR, tilted_wrong_allOrNothing]
  refine ⟨fun ν => ?_, ?_, fun hβ ν hle => ?_⟩
  · -- Data processing for the indicator of the right answers.
    have hS : MeasurableSet (C : Set Y) := C.measurableSet
    let : Zero Bool := ⟨false⟩
    rw [← real_coe_eq_accuracy ν C, ← real_coe_eq_accuracy π₀ C]
    change klDiv (ProbabilityTheory.bernoulliMeasure true (0 : Bool) _)
      (ProbabilityTheory.bernoulliMeasure true (0 : Bool) _) ≤ _
    rw [← (ProbabilityTheory.hasLaw_indicator_bernoulliMeasure true (P := ν.toMeasure)
        hS.nullMeasurableSet).map_eq,
      ← (ProbabilityTheory.hasLaw_indicator_bernoulliMeasure true (P := π₀.toMeasure)
        hS.nullMeasurableSet).map_eq]
    exact klDiv_map_le _ _ (measurable_const.indicator hS)
  · -- The all-or-nothing optimum meets the bound.
    set p : ℝ := (accuracy π₀ C : ℝ) with hpdef
    set a : ℝ := (accuracy (tilt π₀ (allOrNothing C) β) C : ℝ) with hadef
    have hp0 : 0 ≤ p := (accuracy π₀ C).2.1
    have hp1 : p ≤ 1 := (accuracy π₀ C).2.2
    have hE := exp_pos (1 / β)
    have hZpos : 0 < p * exp (1 / β) + (1 - p) := by
      rcases hp0.lt_or_eq with h | h
      · nlinarith
      · rw [← h]
        norm_num
    have h0 : accuracy π₀ C = 0 → accuracy (tilt π₀ (allOrNothing C) β) C = 0 := by
      intro h
      have hp : p = 0 := by rw [hpdef, h]; rfl
      apply Subtype.ext
      change a = 0
      rw [hacc, hp]
      simp
    have h1 : accuracy π₀ C = 1 → accuracy (tilt π₀ (allOrNothing C) β) C = 1 := by
      intro h
      have hp : p = 1 := by rw [hpdef, h]; rfl
      apply Subtype.ext
      change a = 1
      rw [hacc, hp]
      simp
    rw [MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal _ _ h0 h1]
    conv_lhs => rw [htilt, ← ENNReal.ofReal_toReal hKL.1]
    congr 1
    change _ = a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p))
    rw [hKL.2, hexp, hZ]
    change a / β - Real.log (p * exp (1 / β) + (1 - p)) =
      a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p))
    have ha : a = p * exp (1 / β) / (p * exp (1 / β) + (1 - p)) := hacc
    rcases hp0.lt_or_eq with hp | hp
    · rcases hp1.lt_or_eq with hq | hq
      · have h1a : 1 - a = (1 - p) / (p * exp (1 / β) + (1 - p)) := by
          rw [ha]
          field_simp
          ring
        have hap : a / p = exp (1 / β) / (p * exp (1 / β) + (1 - p)) := by
          rw [ha]
          field_simp
        have h1ap : (1 - a) / (1 - p) = 1 / (p * exp (1 / β) + (1 - p)) := by
          rw [h1a]
          field_simp [(sub_pos.2 hq).ne']
        rw [hap, h1ap, Real.log_div hE.ne' hZpos.ne', Real.log_exp, one_div (_ + _),
          Real.log_inv]
        ring
      · have hp' : p = 1 := hq
        have ha1 : a = 1 := by
          rw [ha, hp']
          field_simp
          ring
        rw [ha1, hp']
        simp
    · have hp' : p = 0 := hp.symm
      have ha0 : a = 0 := by
        rw [ha, hp']
        simp
      rw [ha0, hp']
      simp
  · -- Optimality of the tilt at the same divergence.
    rw [htilt] at hle ⊢
    have hfin : klDiv ν.toMeasure π₀.toMeasure ≠ ⊤ := ne_top_of_le_ne_top hKL.1 hle
    have hac : ∀ y, π₀ y = 0 → ν y = 0 := by
      intro y hy
      by_contra hν
      exact hfin (klDiv_toMeasure_eq_top_iff.2 ⟨y, hy, hν⟩)
    have hid := sub_eq_log_partitionFunction_sub_klDiv r (fun _ => π₀) hβ.ne' () hac
    rw [← toReal_klDiv_toMeasure hac, hexp] at hid
    have hk := ENNReal.toReal_mono hKL.1 hle
    have hopt := hKL.2
    rw [hexp] at hopt
    have hnn : 0 ≤ (klDiv ν.toMeasure (optimalPolicy r (fun _ => π₀) β ()).toMeasure).toReal :=
      ENNReal.toReal_nonneg
    have hopt' : (accuracy (optimalPolicy r (fun _ => π₀) β ()) C : ℝ) =
        β * (klDiv (optimalPolicy r (fun _ => π₀) β ()).toMeasure π₀.toMeasure).toReal +
          β * Real.log (partitionFunction r (fun _ => π₀) β ()) := by
      rw [hopt]
      field_simp
      ring
    nlinarith [mul_le_mul_of_nonneg_left hk hβ.le, mul_nonneg hβ.le hnn]

end Divergence

/-! ### What partial credit keeps -/

-- For a reward at most `m` on the wrong answers, their tilted mass is at most `(1 - p) e^{m/β}`.
private lemma tilted_wrong_le [DecidableEq Y] {π₀ : PMF Y} {C : Finset Y} {f : Y → ℝ} {β m : ℝ}
    (hβ : 0 ≤ β) (hfm : ∀ y ∉ C, f y ≤ m) :
    ∑ y ∈ Cᶜ, (π₀ y).toReal * exp (f y / β) ≤ (1 - accuracy π₀ C) * exp (m / β) := by
  rw [← sum_compl_toReal, sum_mul]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    (exp_le_exp.2 (div_le_div_of_nonneg_right (hfm y (mem_compl.1 hy)) hβ)) ENNReal.toReal_nonneg

/-- **With credit at most $m$ on the wrong answers and a penalty $\beta \ge 0$, the odds of a right
answer are at least $e^{(1 - m)/\beta}$ times those of the reference, with $(1 - m)/0$ read as $0$;
full credit on a wrong answer caps the accuracy at every penalty $\beta \ge 0$.** Let $Y$ be a
finite set of answers, $\pi_0$ a probability mass function on $Y$ (the reference law) and $C
\subseteq Y$ the set of right answers. For a reward $f : Y \to \mathbb{R}$ and $\beta \in
\mathbb{R}$, let $\pi_f(y) = \pi_0(y) e^{f(y)/\beta} / \sum_{y'} \pi_0(y') e^{f(y')/\beta}$, where
$f(y)/\beta$ is read as $0$ when $\beta = 0$; for $\beta > 0$ this is the law that maximizes the
expected reward minus $\beta$ times the relative entropy from $\pi_0$. The accuracy of a law $\pi$
is $\pi(C)$. Write $p = \pi_0(C)$, let $\beta \ge 0$ and let $f = 1$ on $C$. Then, with $t / 0 = 0$:

1. for every $m \in \mathbb{R}$ with $f(y) \le m$ for all $y \notin C$,
   $$\frac{p}{1 - p}\, e^{(1 - m)/\beta} \le \frac{\pi_f(C)}{1 - \pi_f(C)};$$
2. for every $y_0 \notin C$ with $f(y_0) \ge 1$, $\pi_f(C) \le p / (p + \pi_0(y_0))$.

Source: derived here. -/
theorem partial_credit_odds {π₀ : PMF Y} {C : Finset Y} {f : Y → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf1 : ∀ y ∈ C, f y = 1) :
    (∀ m : ℝ, (∀ y ∉ C, f y ≤ m) →
      (accuracy π₀ C : ℝ) / (1 - accuracy π₀ C) * exp ((1 - m) / β) ≤
        accuracy (tilt π₀ f β) C / (1 - accuracy (tilt π₀ f β) C)) ∧
    (∀ y₀ ∉ C, 1 ≤ f y₀ →
      (accuracy (tilt π₀ f β) C : ℝ) ≤ accuracy π₀ C / (accuracy π₀ C + (π₀ y₀).toReal)) := by
  classical
  set p : ℝ := (accuracy π₀ C : ℝ) with hpdef
  have hp0 : 0 ≤ p := (accuracy π₀ C).2.1
  have hp1 : p ≤ 1 := (accuracy π₀ C).2.2
  have hE := exp_pos (1 / β)
  have hacc := accuracy_tilt π₀ C f β
  rw [tilted_right hf1, ← hpdef] at hacc
  set B := ∑ y ∈ Cᶜ, (π₀ y).toReal * exp (f y / β) with hBdef
  have hB0 : 0 ≤ B := tilted_nonneg π₀ Cᶜ f β
  have htot : 0 < p * exp (1 / β) + B := by
    have := tilted_total_pos π₀ C f β
    rwa [tilted_right hf1, ← hpdef] at this
  refine ⟨fun m hfm => ?_, fun y₀ hy₀ hf => ?_⟩
  · -- The odds are `p e^{1/β} / B`.
    have hodds : (accuracy (tilt π₀ f β) C : ℝ) / (1 - accuracy (tilt π₀ f β) C) =
        p * exp (1 / β) / B := by
      rw [hacc]
      have h1 : 1 - p * exp (1 / β) / (p * exp (1 / β) + B) = B / (p * exp (1 / β) + B) := by
        field_simp
        ring
      rw [h1, div_div_div_cancel_right₀ htot.ne']
    rw [hodds]
    rcases hp1.lt_or_eq with hp1 | hp1
    · have hBle := tilted_wrong_le (π₀ := π₀) (C := C) hβ hfm
      rw [← hpdef] at hBle
      -- Some wrong answer has positive reference probability, so `B > 0`.
      have hBpos : 0 < B := by
        have hW : 0 < ∑ y ∈ Cᶜ, (π₀ y).toReal := by
          rw [sum_compl_toReal]
          linarith
        obtain ⟨y, hy, hpos⟩ := exists_lt_of_sum_lt (s := Cᶜ) (f := fun _ => (0 : ℝ))
          (by simpa using hW)
        exact sum_pos' (fun y _ => mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le)
          ⟨y, hy, mul_pos hpos (exp_pos _)⟩
      have hq : 0 < 1 - p := by linarith
      calc p / (1 - p) * exp ((1 - m) / β)
          = p * exp (1 / β) / ((1 - p) * exp (m / β)) := by
            rw [sub_div, exp_sub]
            field_simp
        _ ≤ p * exp (1 / β) / B :=
            div_le_div_of_nonneg_left (mul_nonneg hp0 hE.le) hBpos hBle
    · rw [hp1, sub_self, div_zero, zero_mul]
      exact div_nonneg (by positivity) hB0
  · -- A wrong answer with full credit keeps at least its share.
    have hB' : (π₀ y₀).toReal * exp (1 / β) ≤ B := by
      have h1 : (π₀ y₀).toReal * exp (1 / β) ≤ (π₀ y₀).toReal * exp (f y₀ / β) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (div_le_div_of_nonneg_right hf hβ))
          ENNReal.toReal_nonneg
      exact h1.trans (single_le_sum (f := fun y => (π₀ y).toReal * exp (f y / β))
        (fun y _ => mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le) (mem_compl.2 hy₀))
    rw [hacc]
    rcases hp0.lt_or_eq with hp | hp
    · have hden : 0 < p * exp (1 / β) + (π₀ y₀).toReal * exp (1 / β) := by
        have := ENNReal.toReal_nonneg (a := π₀ y₀)
        positivity
      calc p * exp (1 / β) / (p * exp (1 / β) + B)
          ≤ p * exp (1 / β) / (p * exp (1 / β) + (π₀ y₀).toReal * exp (1 / β)) :=
            div_le_div_of_nonneg_left (mul_nonneg hp0 hE.le) hden (by linarith)
        _ = p / (p + (π₀ y₀).toReal) := by
            rw [← add_mul, mul_div_mul_right _ _ hE.ne']
    · rw [← hp]
      simp

/-- **With credit below one on the wrong answers, the accuracy tends to one as the penalty
vanishes, when right answers have positive reference probability.** Let $Y$ be a finite set of
answers, $\pi_0$ a probability mass function on $Y$ (the reference law) and $C \subseteq Y$ the set
of right answers. For a reward $f : Y \to \mathbb{R}$ and $\beta \in \mathbb{R}$, let
$\pi_f(y) = \pi_0(y) e^{f(y)/\beta} / \sum_{y'} \pi_0(y') e^{f(y')/\beta}$, where $f(y)/\beta$ is
read as $0$ when $\beta = 0$; for $\beta > 0$ this is the law that maximizes the expected reward
minus $\beta$ times the relative entropy from $\pi_0$. The accuracy of a law $\pi$ is $\pi(C)$.
Assume $\pi_0(C) > 0$, $f = 1$ on $C$, and $f(y) \le m$ for all $y \notin C$, where $m < 1$. Then
$\pi_f(C) \to 1$ as $\beta \to 0$ with $\beta > 0$.

Source: derived here. -/
theorem accuracy_tendsto_one {π₀ : PMF Y} {C : Finset Y} {f : Y → ℝ} (hf1 : ∀ y ∈ C, f y = 1)
    (hp : 0 < (accuracy π₀ C : ℝ)) {m : ℝ} (hm : m < 1) (hfm : ∀ y ∉ C, f y ≤ m) :
    Tendsto (fun β => (accuracy (tilt π₀ f β) C : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  classical
  set p : ℝ := (accuracy π₀ C : ℝ) with hpdef
  -- The lower bound `1 - ((1 - p) / p) e^{(m - 1)/β}` tends to `1`.
  have hlim : Tendsto (fun β : ℝ => 1 - (1 - p) / p * exp (-((1 - m) * β⁻¹))) (𝓝[>] 0)
      (𝓝 1) := by
    have h1 : Tendsto (fun β : ℝ => (1 - m) * β⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith)
    have h2 : Tendsto (fun β : ℝ => exp (-((1 - m) * β⁻¹))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    have h3 := (h2.const_mul ((1 - p) / p)).const_sub 1
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun β => (accuracy (tilt π₀ f β) C).2.2)
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [accuracy_tilt, tilted_right hf1, ← hpdef]
  set B := ∑ y ∈ Cᶜ, (π₀ y).toReal * exp (f y / β)
  have hB0 : 0 ≤ B := tilted_nonneg π₀ Cᶜ f β
  have hBle := tilted_wrong_le (π₀ := π₀) (C := C) hβ.le hfm
  have hE := exp_pos (1 / β)
  have hA : 0 < p * exp (1 / β) := mul_pos hp hE
  -- `1 - A / (A + B) = B / (A + B) ≤ B / A ≤ ((1 - p) / p) e^{(m - 1)/β}`.
  have hkey : B / (p * exp (1 / β)) ≤ (1 - p) / p * exp (-((1 - m) * β⁻¹)) := by
    have he : exp (-((1 - m) * β⁻¹)) = exp (m / β) / exp (1 / β) := by
      rw [← exp_sub]
      congr 1
      field_simp
      ring
    rw [he, div_le_iff₀ hA]
    calc B ≤ (1 - p) * exp (m / β) := hBle
      _ = (1 - p) / p * (exp (m / β) / exp (1 / β)) * (p * exp (1 / β)) := by
          field_simp
  have hfrac : 1 - p * exp (1 / β) / (p * exp (1 / β) + B) ≤ B / (p * exp (1 / β)) := by
    rw [one_sub_div (by linarith : p * exp (1 / β) + B ≠ 0), add_sub_cancel_left]
    exact div_le_div_of_nonneg_left hB0 hA (by linarith)
  linarith

end Cslib.MachineLearning.VerifiableRewards.PartialCredit
