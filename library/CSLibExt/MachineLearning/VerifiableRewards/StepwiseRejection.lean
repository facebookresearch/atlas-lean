/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.Rejection
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.Probability.Distributions.NegativeBinomialTrials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Checking each step or the whole solution: two rejection samplers with different laws

A solution has $H$ steps with values in a finite set. Step $t$ is drawn from weights $q_t(h, \cdot)$
after the prefix $h$ of the earlier steps, and a step verifier accepts it with probability
$a_t(h, s)$, its answers independent of each other and of the draws. The passing probability of step
$t$ after $h$ is $Z_t(h) = \sum_s q_t(h, s)\, a_t(h, s)$, assumed positive after every prefix, so
that both procedures below end.

Checking whole solutions draws the $H$ steps to the end, asks the verifier about every step, keeps
the solution if all checks pass and otherwise draws a whole new solution. This is rejection sampling
with proposal $Q = \prod_t q_t$ and acceptance probability $A = \prod_t a_t$; its output law is
proportional to $\prod_t q_t a_t$, and its mean number of step draws is $H$ divided by
$\sum_y \prod_t q_t a_t$. Checking each step redraws step $t$ until it passes, never touching the
earlier steps; its output law is $\prod_t q_t a_t / Z_t$, and its mean number of step draws is the
mean of $\sum_t 1/Z_t$. The two laws are equal if and only if the product of the passing
probabilities along a solution is the same for every solution of positive weight, as for independent
steps.

* `prefixOf`, `passProb`: the prefix of the first $t$ steps of a solution and the passing
  probability $Z_t(h)$.
* `wholeLaw`, `stepLaw`: the output laws of the two procedures.
* `rejection_outputs`: a round that draws $x$ with weight $Q(x)$ and accepts it with probability
  $A(x) \le 1$, repeated until one accepts, outputs the law proportional to $Q A$.
* `sum_stepLaw`: for passing probabilities positive after every prefix, the stepwise weights have
  total $1$.
* `stepLaw_eq_wholeLaw_iff`: for passing probabilities positive after every prefix, the two laws are
  equal if and only if the product of the passing probabilities along a solution is the same for
  every solution of positive weight.
* `independent_steps`: for steps whose weights and verifier do not depend on the prefix and positive
  passing probabilities, the two laws are equal, the mean of $\sum_t 1/Z_t$ under the stepwise law
  is $\sum_t 1/Z_t$, and the whole solutions pass with probability $\prod_t Z_t$.
* `whole_draws`, `step_draws`: when all draws and all answers of the verifier are independent,
  checking whole solutions takes $H/\sum_y \prod_t q_t a_t$ step draws on average, and step $t$
  after the prefix $h$ takes $1/Z_t(h)$ draws.

**Reading.** For $10$ independent steps that each pass with probability $1/2$, checking whole
solutions takes $10 \cdot 2^{10} = 10240$ step draws on average, checking each step $20$. For two
first steps $A$ and $B$ of probability $1/2$, accepted with probability $1$, and a second step that
passes with probability $1/10$ after $A$ and $1$ after $B$, checking whole solutions gives $A$ the
probability $1/11$ with $40/11$ step draws on average, checking each step gives it $1/2$ with $13/2$
step draws (tests).

## References

* J. Lafferty, A. McCallum and F. Pereira, *Conditional Random Fields: Probabilistic Models for
  Segmenting and Labeling Sequence Data*, ICML, 2001.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.StepwiseRejection

open Finset Cslib.MachineLearning.Sampling
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-- **The prefix of the first $t$ steps of a solution.** For a solution $y$ of $H$ steps with values
in a set $S$ and $t < H$, the sequence $(y_0, \dots, y_{t-1})$.

Source: introduced here, as notation. -/
def prefixOf {H : ℕ} (y : Fin H → S) (t : Fin H) : Fin t → S :=
  fun i => y (Fin.castLE t.isLt.le i)

/-- **The passing probability $Z_t(h)$ of step $t$ after the prefix $h$.** For weights $q_t(h, s)$
and acceptance probabilities $a_t(h, s)$ of the steps $s$ of a finite set after a prefix $h$ of $t$
steps, the sum $Z_t(h) = \sum_s q_t(h, s)\, a_t(h, s)$. When $q_t(h, \cdot)$ is a probability law
and $a_t(h, s) \in [0, 1]$, it is the probability that a drawn step passes the check.

Source: introduced here, as notation. -/
noncomputable def passProb (q a : (t : ℕ) → (Fin t → S) → S → ℝ) (t : ℕ) (h : Fin t → S) : ℝ :=
  ∑ s, q t h s * a t h s

/-- **The output law of checking whole solutions.** For weights $q_t$ and acceptance probabilities
$a_t$ of the steps and $H$ steps, the weight of a solution $y$ is
$\prod_t q_t(h_t, y_t)\, a_t(h_t, y_t)$ divided by the sum of these products over all solutions,
where $h_t$ is the prefix of the first $t$ steps of $y$, with Lean's convention $x/0 = 0$.

Source: introduced here, as notation, for the output law of rejection sampling. -/
noncomputable def wholeLaw (q a : (t : ℕ) → (Fin t → S) → S → ℝ) (H : ℕ) (y : Fin H → S) : ℝ :=
  (∏ t : Fin H, q t (prefixOf y t) (y t) * a t (prefixOf y t) (y t)) /
    ∑ y' : Fin H → S, ∏ t : Fin H, q t (prefixOf y' t) (y' t) * a t (prefixOf y' t) (y' t)

/-- **The output law of checking each step.** For weights $q_t$ and acceptance probabilities $a_t$
of the steps and $H$ steps, the weight of a solution $y$ is
$\prod_t q_t(h_t, y_t)\, a_t(h_t, y_t) / Z_t(h_t)$, where $h_t$ is the prefix of the first $t$ steps
of $y$ and $Z_t$ the passing probability, with Lean's convention $x/0 = 0$.

Source: introduced here, as notation, for the stepwise normalization of J. Lafferty, A. McCallum and
F. Pereira, *Conditional Random Fields: Probabilistic Models for Segmenting and Labeling Sequence
Data*, ICML, 2001, in substance. -/
noncomputable def stepLaw (q a : (t : ℕ) → (Fin t → S) → S → ℝ) (H : ℕ) (y : Fin H → S) : ℝ :=
  ∏ t : Fin H, q t (prefixOf y t) (y t) * a t (prefixOf y t) (y t) / passProb q a t (prefixOf y t)

/-- **A round that draws $x$ with weight $Q(x)$ and accepts it with probability $A(x) \le 1$,
repeated until one accepts, outputs the law proportional to $Q A$.** Let $Q \ge 0$ and $A \le 1$ be
real functions on a finite set with $\sum_x Q(x) A(x) > 0$, let $q$ be the probability mass function
with $q(x) = Q(x)$ and $p$ the one with $p(x) = Q(x) A(x) / \sum_{x'} Q(x') A(x')$. For the envelope
$M = 1/\sum_{x'} Q(x') A(x')$: $p \le M q$; a round of the rejection sampler draws $x$ from $q$ and
accepts it with probability $A(x)$ when $Q(x) \ne 0$; and the output of the rounds repeated until
one accepts has the law $p$.

Source: the rejection sampler and its output law are those of C. P. Robert and G. Casella, *Monte
Carlo Statistical Methods*, 2nd ed., Springer, 2004; the choice of envelope is derived here. -/
theorem rejection_outputs {α : Type*} [Fintype α] {Q A : α → ℝ} (hQ : ∀ x, 0 ≤ Q x)
    (hA1 : ∀ x, A x ≤ 1) (hZ : 0 < ∑ x, Q x * A x) (q p : PMF α)
    (hq : ∀ x, q x = ENNReal.ofReal (Q x))
    (hp : ∀ x, p x = ENNReal.ofReal (Q x * A x / ∑ x', Q x' * A x')) :
    ∃ hM : ∀ x, p x ≤ ENNReal.ofReal (∑ x', Q x' * A x')⁻¹ * q x,
      (∀ x, Q x ≠ 0 → acceptProb p q (ENNReal.ofReal (∑ x', Q x' * A x')⁻¹) x =
        ENNReal.ofReal (A x)) ∧
      ∀ x, ∑' k, (∑' x', trial p q _ hM (x', false)) ^ k * trial p q _ hM (x, true) = p x := by
  set Z := ∑ x', Q x' * A x' with hZdef
  have hZi : 0 < Z⁻¹ := inv_pos.2 hZ
  have hM : ∀ x, p x ≤ ENNReal.ofReal Z⁻¹ * q x := fun x => by
    rw [hp, hq, ← ENNReal.ofReal_mul hZi.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [hQ x, hA1 x]) hZi.le
  refine ⟨hM, fun x hx => ?_, fun x => tsum_rejections_mul_trial hM
    (by simpa using hZi) ENNReal.ofReal_ne_top x⟩
  have hQx : 0 < Q x := lt_of_le_of_ne (hQ x) (Ne.symm hx)
  rw [acceptProb, hp, hq, ← ENNReal.ofReal_mul hZi.le,
    ← ENNReal.ofReal_div_of_pos (mul_pos hZi hQx)]
  congr 1
  field_simp

omit [Fintype S] in
-- the prefixes of a solution extended by one step
private theorem prefixOf_snoc_castSucc {H : ℕ} (y : Fin H → S) (s : S) (t : Fin H) :
    prefixOf (Fin.snoc (α := fun _ => S) y s) t.castSucc = prefixOf y t := by
  funext i
  simp only [prefixOf]
  have : (Fin.castLE t.castSucc.isLt.le i : Fin (H + 1)) = (Fin.castLE t.isLt.le i).castSucc := by
    ext; simp
  rw [this, Fin.snoc_castSucc]

omit [Fintype S] in
-- the prefix of length H of a solution extended by one step
private theorem prefixOf_snoc_last {H : ℕ} (y : Fin H → S) (s : S) :
    prefixOf (Fin.snoc (α := fun _ => S) y s) (Fin.last H) = y := by
  funext i
  simp only [prefixOf]
  have : (Fin.castLE (Fin.last H).isLt.le i : Fin (H + 1)) = i.castSucc := by ext; simp
  rw [this, Fin.snoc_castSucc]

-- summing a product of step weights over the solutions, one step at a time
private theorem sum_prod_prefix (F : (t : ℕ) → (Fin t → S) → S → ℝ) (H : ℕ) :
    ∑ y : Fin (H + 1) → S, ∏ t : Fin (H + 1), F t (prefixOf y t) (y t) =
      ∑ y : Fin H → S, (∏ t : Fin H, F t (prefixOf y t) (y t)) * ∑ s, F H y s := by
  rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_castSucc]
  simp only [prefixOf_snoc_castSucc, prefixOf_snoc_last, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_last, Fin.val_castSucc]

/-- **For passing probabilities positive after every prefix, the stepwise weights have total $1$.**
For weights $q_t$ and acceptance probabilities $a_t$ of the steps with $Z_t(h) > 0$ for every prefix
$h$, and $H$ steps, the weights of all solutions under the law of checking each step sum to $1$.

Source: derived here. -/
theorem sum_stepLaw (q a : (t : ℕ) → (Fin t → S) → S → ℝ) (H : ℕ)
    (hpass : ∀ t h, 0 < passProb q a t h) :
    ∑ y : Fin H → S, stepLaw q a H y = 1 := by
  induction H with
  | zero => simp [stepLaw]
  | succ H ih =>
    unfold stepLaw at ih ⊢
    rw [sum_prod_prefix (fun t h s => q t h s * a t h s / passProb q a t h)]
    have : ∀ y : Fin H → S, ∑ s, q H y s * a H y s / passProb q a H y = 1 := fun y => by
      rw [← Finset.sum_div]; exact div_self (hpass H y).ne'
    simp only [this, mul_one, ih]

/-- **For passing probabilities positive after every prefix, the two laws are equal if and only if
the product of the passing probabilities along a solution is the same for every solution of nonzero
weight.** For weights $q_t$ and acceptance probabilities $a_t$ of the steps with $Z_t(h) > 0$ for
every prefix $h$, and $H$ steps, the output laws of checking each step and of checking whole
solutions are equal if and only if $\prod_t Z_t(h_t(y)) = \prod_t Z_t(h_t(y'))$ for all solutions
$y$, $y'$ with $\prod_t q_t a_t \ne 0$ along both, where $h_t(y)$ is the prefix of the first $t$
steps of $y$.

Source: derived here. -/
theorem stepLaw_eq_wholeLaw_iff (q a : (t : ℕ) → (Fin t → S) → S → ℝ) (H : ℕ)
    (hpass : ∀ t h, 0 < passProb q a t h) :
    stepLaw q a H = wholeLaw q a H ↔ ∀ y y' : Fin H → S,
      (∏ t : Fin H, q t (prefixOf y t) (y t) * a t (prefixOf y t) (y t)) ≠ 0 →
      (∏ t : Fin H, q t (prefixOf y' t) (y' t) * a t (prefixOf y' t) (y' t)) ≠ 0 →
      ∏ t : Fin H, passProb q a t (prefixOf y t) = ∏ t : Fin H, passProb q a t (prefixOf y' t) := by
  set P : (Fin H → S) → ℝ :=
    fun y => ∏ t : Fin H, q t (prefixOf y t) (y t) * a t (prefixOf y t) (y t) with hP
  set R : (Fin H → S) → ℝ := fun y => ∏ t : Fin H, passProb q a t (prefixOf y t) with hR
  have hRpos : ∀ y, 0 < R y := fun y => Finset.prod_pos fun t _ => hpass _ _
  have hstep : ∀ y, stepLaw q a H y = P y / R y := fun y => by
    rw [stepLaw, Finset.prod_div_distrib]
  have hwhole : ∀ y, wholeLaw q a H y = P y / ∑ y', P y' := fun _ => rfl
  have hsum := sum_stepLaw q a H hpass
  change stepLaw q a H = wholeLaw q a H ↔ ∀ y y', P y ≠ 0 → P y' ≠ 0 → R y = R y'
  constructor
  · intro h
    have key : ∀ y, P y ≠ 0 → R y = ∑ y', P y' := by
      intro y hy
      have e := congrFun h y
      rw [hstep, hwhole] at e
      by_cases hT : ∑ y', P y' = 0
      · rw [hT, div_zero, div_eq_zero_iff] at e
        exact absurd e (not_or.2 ⟨hy, (hRpos y).ne'⟩)
      · rw [div_eq_div_iff (hRpos y).ne' hT] at e
        exact (mul_left_cancel₀ hy e).symm
    intro y y' hy hy'
    rw [key y hy, key y' hy']
  · intro hc
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, P y₀ ≠ 0 := by
      by_contra hne
      push Not at hne
      simp only [hstep, hne, zero_div, Finset.sum_const_zero] at hsum
      exact zero_ne_one hsum
    have hall : ∀ y, stepLaw q a H y = P y / R y₀ := fun y => by
      rw [hstep]
      by_cases hy : P y = 0
      · rw [hy, zero_div, zero_div]
      · rw [hc y y₀ hy hy₀]
    have hT : ∑ y', P y' = R y₀ := by
      simp only [hall, ← Finset.sum_div] at hsum
      exact (div_eq_one_iff_eq (hRpos y₀).ne').1 hsum
    funext y
    rw [hall, hwhole, hT]

-- a loop that ends with probability `Z` at each round makes `1 / Z` rounds on average: the mean of
-- the geometric law on the numbers of rounds
private theorem mean_rounds {Z : ℝ} (h0 : 0 < Z) (h1 : Z ≤ 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * (1 - Z) ^ k * Z) Z⁻¹ := by
  have h := (hasSum_nat_add_iff' 1).2 (ProbabilityTheory.hasSum_mul_geometricTrialsPMF h0 h1)
  simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero, one_div] at h
  exact h.congr_fun fun k => by
    simp only [ProbabilityTheory.geometricTrialsPMF, Nat.cast_add, Nat.cast_one]; ring

/-- **For steps whose weights and verifier do not depend on the prefix and positive passing
probabilities, the two laws are equal, the mean of $\sum_t 1/Z_t$ under the stepwise law is
$\sum_t 1/Z_t$, and the sum of the products of the step weights is $\prod_t Z_t$.** For weights
$q_t(s)$ and acceptance probabilities $a_t(s)$ of the steps, the same after every prefix, with
$Z_t = \sum_s q_t(s) a_t(s) > 0$, and $H$ steps: the output laws of checking each step and of
checking whole solutions are equal; the mean of $\sum_t 1/Z_t$ under the stepwise law is
$\sum_t 1/Z_t$; and $\sum_y \prod_t q_t(y_t) a_t(y_t) = \prod_t Z_t$.

Source: derived here. -/
theorem independent_steps (q a : (t : ℕ) → S → ℝ) (H : ℕ) (hpass : ∀ t, 0 < ∑ s, q t s * a t s) :
    stepLaw (fun t _ => q t) (fun t _ => a t) H = wholeLaw (fun t _ => q t) (fun t _ => a t) H ∧
    ∑ y : Fin H → S, stepLaw (fun t _ => q t) (fun t _ => a t) H y *
        ∑ t : Fin H, (passProb (fun t _ => q t) (fun t _ => a t) t (prefixOf y t))⁻¹ =
      ∑ t : Fin H, (∑ s, q t s * a t s)⁻¹ ∧
    ∑ y : Fin H → S, ∏ t : Fin H, q t (y t) * a t (y t) = ∏ t : Fin H, ∑ s, q t s * a t s := by
  have hpass' : ∀ (t : ℕ) (h : Fin t → S),
      0 < passProb (fun t _ => q t) (fun t _ => a t) t h := fun t _ => hpass t
  have hconst : ∀ (t : ℕ) (h : Fin t → S),
      passProb (fun t _ => q t) (fun t _ => a t) t h = ∑ s, q t s * a t s := fun _ _ => rfl
  refine ⟨(stepLaw_eq_wholeLaw_iff _ _ H hpass').2 fun y y' _ _ => by simp only [hconst], ?_,
    (Fintype.prod_sum (fun (t : Fin H) (s : S) => q t s * a t s)).symm⟩
  simp only [hconst, ← Finset.sum_mul, sum_stepLaw _ _ H hpass', one_mul]

/-- **When all draws and all answers of the verifier are independent, checking whole solutions takes
$H$ divided by $\sum_y \prod_t q_t a_t$ step draws on average.** For weights $q_t$ and acceptance
probabilities $a_t$ of the steps, $H$ steps and $T = \sum_y \prod_t q_t(h_t, y_t)\, a_t(h_t, y_t)$
with $0 < T \le 1$, where $h_t$ is the prefix of the first $t$ steps of $y$:
$\sum_{k \ge 0} H (k + 1)(1 - T)^k T = H/T$. When the whole solutions pass with probability $T$ and
all draws and answers are independent, the term $k$ is the number $H(k + 1)$ of step draws times the
probability that the first passing solution is the number $k + 1$.

Source: derived here, as a corollary of the mean of the geometric law of the number of trials up to
the first success, multiplied by $H$. -/
theorem whole_draws (q a : (t : ℕ) → (Fin t → S) → S → ℝ) (H : ℕ)
    (h0 : 0 < ∑ y : Fin H → S, ∏ t : Fin H, q t (prefixOf y t) (y t) * a t (prefixOf y t) (y t))
    (h1 : ∑ y : Fin H → S, ∏ t : Fin H, q t (prefixOf y t) (y t) * a t (prefixOf y t) (y t) ≤ 1) :
    HasSum (fun k : ℕ => (H : ℝ) * (((k : ℝ) + 1) *
        (1 - ∑ y : Fin H → S,
          ∏ t : Fin H, q t (prefixOf y t) (y t) * a t (prefixOf y t) (y t)) ^ k *
        ∑ y : Fin H → S, ∏ t : Fin H, q t (prefixOf y t) (y t) * a t (prefixOf y t) (y t)))
      (H / ∑ y : Fin H → S, ∏ t : Fin H, q t (prefixOf y t) (y t) * a t (prefixOf y t) (y t)) := by
  rw [div_eq_mul_inv]
  exact (mean_rounds h0 h1).mul_left _

/-- **When all draws and all answers of the verifier are independent, step $t$ after the prefix $h$
takes $1/Z_t(h)$ draws on average.** For weights $q_t$ and acceptance probabilities $a_t$ of the
steps, a step number $t$ and a prefix $h$ with $0 < Z_t(h) \le 1$:
$\sum_{k \ge 0} (k + 1)(1 - Z_t(h))^k Z_t(h) = 1/Z_t(h)$. When each draw passes with probability
$Z_t(h)$ and all draws and answers are independent, the term $k$ is $k + 1$ times the probability
that the first passing draw is the number $k + 1$.

Source: derived here, as a corollary of the mean of the geometric law of the number of trials up to
the first success. -/
theorem step_draws (q a : (t : ℕ) → (Fin t → S) → S → ℝ) (t : ℕ) (h : Fin t → S)
    (h0 : 0 < passProb q a t h) (h1 : passProb q a t h ≤ 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * (1 - passProb q a t h) ^ k * passProb q a t h)
      (passProb q a t h)⁻¹ :=
  mean_rounds h0 h1

end Cslib.MachineLearning.VerifiableRewards.StepwiseRejection
