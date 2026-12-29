/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.ValueOfInformation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A second opinion that may copy the first

A question has the answer yes with prior probability $\pi$, and a first opinion is right with
probability $q$. A second expert is as accurate and is independent of the first given the answer,
except that with probability $\rho$ they copy the first opinion; one does not see which happened.
What is the second opinion worth?

**Setting.** The answer $\theta$ is yes with probability $\pi$. Whatever the answer, the first
opinion $y$ equals $\theta$ with probability $q$. A coin that is independent of $\theta$ and $y$ and
is not seen decides, with probability $\rho$, that the second opinion $z$ is a copy of $y$;
otherwise $z$ equals $\theta$ with probability $q$, independently of $y$ given $\theta$. So $\rho$
is the probability of a copy, not the probability that the two opinions agree. The choice between
yes and no earns $1$ for the right answer and $0$ otherwise. The value of the second opinion is the
expected value of imperfect information of the pair $(y, z)$ minus that of $y$. For
$0 \le \pi, q, \rho \le 1$ this is the setting; the definition is the same expression for all real
numbers.

* `secondOpinionValue`: this value, for real $\pi$, $q$ and $\rho$.
* `secondOpinionValue_eq`: for $1/2 \le \pi \le 1$, $1/2 \le q \le 1$ and $0 \le \rho \le 1$ it is
  $\max\bigl(0, (1 - \rho) q (1 - q) (2\pi - 1) - \max(0, \pi - q)\bigr)$.
* `secondOpinionValue_eq_zero_iff`: with the same conditions, it is $0$ exactly when
  $(1 - \rho) q (1 - q) (2\pi - 1) \le \max(0, \pi - q)$.
* `secondOpinionValue_eq_zero_iff_of_lt`: for $1/2 \le q < \pi \le 1$ and $0 \le \rho \le 1$ it is
  $0$ exactly when $\rho \ge 1 - (\pi - q) / (q (1 - q) (2\pi - 1))$.
* `antitoneOn_secondOpinionValue`: for $1/2 \le \pi \le 1$ and $1/2 \le q \le 1$ it does not
  increase with $\rho \in [0, 1]$.

**Reading.** For $1/2 \le \pi \le q \le 1$ and $0 \le \rho \le 1$ the value is
$(1 - \rho) q (1 - q) (2\pi - 1)$. So at even odds, $\pi = 1/2$, an equally accurate second opinion
is worth nothing, even when it is never a copy. For $q < \pi$ it is worth something only when copies
are rare enough: with $\pi = 3/4$ and $q = 2/3$ it is worth $1/36$ for $\rho = 0$, $1/60$ for
$\rho = 1/10$, and nothing for $1/4 \le \rho \le 1$ (tests).

## References

* H. Raiffa and R. Schlaifer, *Applied Statistical Decision Theory* (1961), ch. 4, §5.
-/

@[expose] public section

namespace MathlibExt.Probability.Decision.SecondOpinion

open Finset MathlibExt.Probability.Decision.ValueOfInformation

/-- **Value of a second opinion that may copy the first.** For real numbers $\pi$, $q$, $\rho$, the
expected value of imperfect information of a pair of opinions minus that of the first opinion alone,
both with unnormalized weights and for the choice between yes and no that earns $1$ for the right
answer and $0$ otherwise. The weights of the answer $\theta$, the first opinion $y$ and the second
opinion $z$ are
$$w(\theta, y, z) = \pi_\theta \, q_{y \theta} \,
\bigl(\rho \, [z = y] + (1 - \rho) \, q_{z \theta}\bigr),$$ and those of $\theta$ and $y$ are
$\pi_\theta q_{y \theta}$, where $\pi_\theta$ is $\pi$ for the answer yes and $1 - \pi$ for no, and
$q_{y \theta}$ is $q$ for $y = \theta$ and $1 - q$ otherwise. For $0 \le \pi, q, \rho \le 1$ these
are the probabilities in the following setting. The answer is yes with probability $\pi$. Whatever
the answer, the first opinion is right with probability $q$. A coin that is independent of both and
is not seen decides, with probability $\rho$, that the second opinion is a copy of the first;
otherwise the second opinion is right with probability $q$, independently of the first given the
answer.

Source: in substance, the value of sample information of H. Raiffa and R. Schlaifer, *Applied
Statistical Decision Theory* (1961), ch. 4, §5; written here for two opinions. -/
noncomputable def secondOpinionValue (π q ρ : ℝ) : ℝ :=
  evii univ univ_nonempty
      (fun (θ : Bool) (e : Bool × Bool) => (if θ then π else 1 - π) *
        (if e.1 = θ then q else 1 - q) *
        (ρ * (if e.2 = e.1 then 1 else 0) + (1 - ρ) * (if e.2 = θ then q else 1 - q)))
      (fun (c θ : Bool) => if c = θ then (1 : ℝ) else 0) -
    evii univ univ_nonempty
      (fun (θ : Bool) (y : Bool) => (if θ then π else 1 - π) * (if y = θ then q else 1 - q))
      (fun (c θ : Bool) => if c = θ then (1 : ℝ) else 0)

-- The maximum over the two choices.
private theorem sup'_univ_bool (g : Bool → ℝ) :
    (Finset.univ : Finset Bool).sup' Finset.univ_nonempty g = max (g true) (g false) := by
  refine le_antisymm (Finset.sup'_le _ _ fun c _ => ?_)
    (max_le (Finset.le_sup' g (Finset.mem_univ _)) (Finset.le_sup' g (Finset.mem_univ _)))
  cases c
  · exact le_max_right _ _
  · exact le_max_left _ _

-- The value as an explicit expression.
private theorem secondOpinionValue_eq_max (π q ρ : ℝ) :
    secondOpinionValue π q ρ =
      max (π * q * (ρ + (1 - ρ) * q)) ((1 - π) * (1 - q) * (ρ + (1 - ρ) * (1 - q))) +
        max (π * q * ((1 - ρ) * (1 - q))) ((1 - π) * (1 - q) * ((1 - ρ) * q)) +
        max (π * (1 - q) * ((1 - ρ) * q)) ((1 - π) * q * ((1 - ρ) * (1 - q))) +
        max (π * (1 - q) * (ρ + (1 - ρ) * (1 - q))) ((1 - π) * q * (ρ + (1 - ρ) * q)) -
      (max (π * q) ((1 - π) * (1 - q)) + max (π * (1 - q)) ((1 - π) * q)) := by
  unfold secondOpinionValue evii informedValue commitValue
  simp only [sup'_univ_bool, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  ring_nf

-- The value when `π ≤ q`.
private theorem secondOpinionValue_of_le {π q ρ : ℝ} (hπ : 1 / 2 ≤ π) (hπq : π ≤ q) (hq : q ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    secondOpinionValue π q ρ = (1 - ρ) * q * (1 - q) * (2 * π - 1) := by
  rw [secondOpinionValue_eq_max]
  have hq' : 0 ≤ 1 - q := by linarith
  have hπ' : 0 ≤ 1 - π := by linarith
  have hρ' : 0 ≤ 1 - ρ := by linarith
  have hqq : 1 - q ≤ q := by linarith
  have hππ : 1 - π ≤ π := by linarith
  have hr : ρ + (1 - ρ) * (1 - q) ≤ ρ + (1 - ρ) * q := by nlinarith
  have hr0 : 0 ≤ ρ + (1 - ρ) * (1 - q) := add_nonneg hρ0 (mul_nonneg (by linarith) hq')
  have key : 0 ≤ (1 - ρ) * q * (1 - q) * (2 * π - 1) := by
    have : 0 ≤ 2 * π - 1 := by linarith
    have : 0 ≤ q := by linarith
    positivity
  have h1 : (1 - π) * (1 - q) * (ρ + (1 - ρ) * (1 - q)) ≤ π * q * (ρ + (1 - ρ) * q) :=
    mul_le_mul (mul_le_mul hππ hqq hq' (by linarith)) hr hr0 (by nlinarith)
  have h2 : (1 - π) * (1 - q) * ((1 - ρ) * q) ≤ π * q * ((1 - ρ) * (1 - q)) := by nlinarith
  have h3 : (1 - π) * q * ((1 - ρ) * (1 - q)) ≤ π * (1 - q) * ((1 - ρ) * q) := by nlinarith
  have h4 : π * (1 - q) * (ρ + (1 - ρ) * (1 - q)) ≤ (1 - π) * q * (ρ + (1 - ρ) * q) := by
    have h : π * (1 - q) ≤ (1 - π) * q := by nlinarith
    exact mul_le_mul h hr hr0 (mul_nonneg hπ' (by linarith))
  have h5 : (1 - π) * (1 - q) ≤ π * q := mul_le_mul hππ hqq hq' (by linarith)
  have h6 : π * (1 - q) ≤ (1 - π) * q := by nlinarith
  rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_right h4, max_eq_left h5,
    max_eq_right h6]
  ring

-- The value when `q < π`.
private theorem secondOpinionValue_of_lt {π q ρ : ℝ} (hq : 1 / 2 ≤ q) (hqπ : q < π) (hπ : π ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    secondOpinionValue π q ρ =
      max 0 ((1 - ρ) * ((1 - π) * q ^ 2 - π * (1 - q) ^ 2) - ρ * (π - q)) := by
  rw [secondOpinionValue_eq_max]
  have hq' : 0 ≤ 1 - q := by linarith
  have hπ' : 0 ≤ 1 - π := by linarith
  have hqq : 1 - q ≤ q := by linarith
  have hππ : 1 - π ≤ π := by linarith
  have hr : ρ + (1 - ρ) * (1 - q) ≤ ρ + (1 - ρ) * q := by nlinarith
  have hr0 : 0 ≤ ρ + (1 - ρ) * (1 - q) := add_nonneg hρ0 (mul_nonneg (by linarith) hq')
  have h1 : (1 - π) * (1 - q) * (ρ + (1 - ρ) * (1 - q)) ≤ π * q * (ρ + (1 - ρ) * q) :=
    mul_le_mul (mul_le_mul hππ hqq hq' (by linarith)) hr hr0 (by nlinarith)
  have key : 0 ≤ (1 - ρ) * q * (1 - q) * (2 * π - 1) := by
    have : 0 ≤ 2 * π - 1 := by linarith
    have : 0 ≤ q := by linarith
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  have h2 : (1 - π) * (1 - q) * ((1 - ρ) * q) ≤ π * q * ((1 - ρ) * (1 - q)) := by nlinarith
  have h3 : (1 - π) * q * ((1 - ρ) * (1 - q)) ≤ π * (1 - q) * ((1 - ρ) * q) := by nlinarith
  have h5 : (1 - π) * (1 - q) ≤ π * q := mul_le_mul hππ hqq hq' (by linarith)
  have h6 : (1 - π) * q ≤ π * (1 - q) := by nlinarith
  rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h5, max_eq_left h6]
  set A := π * (1 - q) * (ρ + (1 - ρ) * (1 - q)) with hA
  set B := (1 - π) * q * (ρ + (1 - ρ) * q) with hB
  have e : π * q * (ρ + (1 - ρ) * q) + π * q * ((1 - ρ) * (1 - q)) +
      π * (1 - q) * ((1 - ρ) * q) + max A B - (π * q + π * (1 - q)) = max A B - A := by
    rw [hA]
    ring
  rw [e, ← max_sub_sub_right, sub_self]
  congr 1
  rw [hA, hB]
  ring

/-- **For a prior probability $1/2 \le \pi \le 1$ of yes and an accuracy $1/2 \le q \le 1$, a second
opinion that is a copy of the first with probability $0 \le \rho \le 1$ is worth
$\max\bigl(0, (1 - \rho) q (1 - q) (2\pi - 1) - \max(0, \pi - q)\bigr)$.** The answer is yes with
probability $\pi$. Whatever the answer, the first opinion is right with probability $q$. A coin that
is independent of both and is not seen decides, with probability $\rho$, that the second opinion is
a copy of the first; otherwise the second opinion is right with probability $q$, independently of
the first given the answer. The value is the expected value of imperfect information of both
opinions minus that of the first, for the choice between yes and no that earns $1$ for the right
answer and $0$ otherwise. For $\pi \le q$ the value is $(1 - \rho) q (1 - q) (2\pi - 1)$, which is
$0$ at $\pi = 1/2$, at $q = 1$ and at $\rho = 1$.

Source: derived here. -/
theorem secondOpinionValue_eq {π q ρ : ℝ} (hπ : 1 / 2 ≤ π) (hπ1 : π ≤ 1) (hq : 1 / 2 ≤ q)
    (hq1 : q ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    secondOpinionValue π q ρ = max 0 ((1 - ρ) * q * (1 - q) * (2 * π - 1) - max 0 (π - q)) := by
  rcases le_or_gt π q with hπq | hqπ
  · rw [secondOpinionValue_of_le hπ hπq hq1 hρ0 hρ1, max_eq_left (by linarith : π - q ≤ 0),
      sub_zero, max_eq_right]
    have : 0 ≤ 2 * π - 1 := by linarith
    have : 0 ≤ 1 - ρ := by linarith
    have : 0 ≤ 1 - q := by linarith
    have : 0 ≤ q := by linarith
    positivity
  · rw [secondOpinionValue_of_lt hq hqπ hπ1 hρ0 hρ1, max_eq_right (by linarith : 0 ≤ π - q)]
    congr 1
    ring

/-- **For a prior probability $1/2 \le \pi \le 1$ of yes and an accuracy $1/2 \le q \le 1$, a second
opinion that is a copy of the first with probability $0 \le \rho \le 1$ is worth nothing exactly
when $(1 - \rho) q (1 - q) (2\pi - 1) \le \max(0, \pi - q)$.** The answer is yes with probability
$\pi$. Whatever the answer, the first opinion is right with probability $q$. A coin that is
independent of both and is not seen decides, with probability $\rho$, that the second opinion is a
copy of the first; otherwise the second opinion is right with probability $q$, independently of the
first given the answer. The value is the expected value of imperfect information of both opinions
minus that of the first, for the choice between yes and no that earns $1$ for the right answer and
$0$ otherwise.

Source: derived here. -/
theorem secondOpinionValue_eq_zero_iff {π q ρ : ℝ} (hπ : 1 / 2 ≤ π) (hπ1 : π ≤ 1)
    (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    secondOpinionValue π q ρ = 0 ↔ (1 - ρ) * q * (1 - q) * (2 * π - 1) ≤ max 0 (π - q) := by
  rw [secondOpinionValue_eq hπ hπ1 hq hq1 hρ0 hρ1, max_eq_left_iff, sub_nonpos]

/-- **For an accuracy $q$ and a prior probability $\pi$ of yes with $1/2 \le q < \pi \le 1$, a
second opinion that is a copy of the first with probability $0 \le \rho \le 1$ is worth nothing
exactly when $\rho \ge 1 - (\pi - q) / (q (1 - q) (2\pi - 1))$.** The answer is yes with probability
$\pi$. Whatever the answer, the first opinion is right with probability $q$. A coin that is
independent of both and is not seen decides, with probability $\rho$, that the second opinion is a
copy of the first; otherwise the second opinion is right with probability $q$, independently of the
first given the answer. The value is the expected value of imperfect information of both opinions
minus that of the first, for the choice between yes and no that earns $1$ for the right answer and
$0$ otherwise. The denominator $q (1 - q) (2\pi - 1)$ is positive under these conditions.

Source: derived here. -/
theorem secondOpinionValue_eq_zero_iff_of_lt {π q ρ : ℝ} (hq : 1 / 2 ≤ q) (hqπ : q < π)
    (hπ1 : π ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    secondOpinionValue π q ρ = 0 ↔ 1 - (π - q) / (q * (1 - q) * (2 * π - 1)) ≤ ρ := by
  have hK : 0 < q * (1 - q) * (2 * π - 1) := by
    have : 0 < 1 - q := by linarith
    have : 0 < 2 * π - 1 := by linarith
    have : 0 < q := by linarith
    positivity
  rw [secondOpinionValue_eq_zero_iff (by linarith) hπ1 hq (by linarith) hρ0 hρ1,
    max_eq_right (by linarith : 0 ≤ π - q), sub_le_iff_le_add, ← sub_le_iff_le_add',
    le_div_iff₀ hK]
  constructor <;> intro h <;> nlinarith

/-- **For a prior probability $1/2 \le \pi \le 1$ of yes and an accuracy $1/2 \le q \le 1$, the
value of a second opinion does not increase with the probability $\rho \in [0, 1]$ that it is a copy
of the first.** The answer is yes with probability $\pi$. Whatever the answer, the first opinion is
right with probability $q$. A coin that is independent of both and is not seen decides, with
probability $\rho$, that the second opinion is a copy of the first; otherwise the second opinion is
right with probability $q$, independently of the first given the answer. The value is the expected
value of imperfect information of both opinions minus that of the first, for the choice between yes
and no that earns $1$ for the right answer and $0$ otherwise.

Source: derived here. -/
theorem antitoneOn_secondOpinionValue {π q : ℝ} (hπ : 1 / 2 ≤ π) (hπ1 : π ≤ 1) (hq : 1 / 2 ≤ q)
    (hq1 : q ≤ 1) : AntitoneOn (secondOpinionValue π q) (Set.Icc 0 1) := by
  intro ρ hρ ρ' hρ' hle
  rw [secondOpinionValue_eq hπ hπ1 hq hq1 hρ'.1 hρ'.2,
    secondOpinionValue_eq hπ hπ1 hq hq1 hρ.1 hρ.2]
  refine max_le_max le_rfl (sub_le_sub_right ?_ _)
  have hK : 0 ≤ q * (1 - q) * (2 * π - 1) := by
    have : 0 ≤ 1 - q := by linarith
    have : 0 ≤ 2 * π - 1 := by linarith
    have : 0 ≤ q := by linarith
    positivity
  nlinarith

end MathlibExt.Probability.Decision.SecondOpinion
