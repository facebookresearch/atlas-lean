/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.DeletionStability
public import MathlibExt.Probability.IndianBuffet
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Leave-one-out error of the majority vote on balanced labels

A data set has $N = n + 1 \ge 1$ binary labels, $a$ of them positive and $b = N - a$ negative. The
majority predictor, trained on a list of labels, predicts the more frequent one, with ties and the
empty list sent to positive. Leave-one-out trains it on the other $n$ labels for each label in turn
and averages the errors, the 0-1 loss of the prediction against the left-out label.

* `majority`: the majority predictor on $n$ labels.
* `leaveOneOutRisk_majority`: for $N \ge 1$ labels, $a$ positive and $b$ negative, the leave-one-out
  error is $1$ if $a = b$ or $b = a + 1$, it is $b/N$ if $a \ge b + 1$, and it is $a/N$ if
  $b \ge a + 2$.
* `fair_coins`: for $N \ge 1$, the mean of the leave-one-out error over the $2^N$ label vectors, its
  mean for the labels of $N$ independent fair coins, is $1/2$, and the error is $1$ for exactly
  $\binom{N}{\lfloor N/2 \rfloor}$ of them.

**Reading.** On a balanced data set the leave-one-out estimate of the error of the majority
predictor is $1$. For the labels of $N$ independent fair coins the estimate has the mean $1/2$, yet
it equals $1$ with probability $\binom{N}{\lfloor N/2 \rfloor}/2^N$: $63/256 \approx 0.246$ for
$N = 10$ (tests).

## References

* R. Kohavi, *A Study of Cross-Validation and Bootstrap for Accuracy Estimation and Model
  Selection*, International Joint Conference on Artificial Intelligence (IJCAI), 1995.
-/

@[expose] public section

namespace Cslib.MachineLearning.MajorityLeaveOneOut

open Finset CSLibExt.MachineLearning.GeneralizationBounds MathlibExt.Probability.IndianBuffet
open MathlibExt.Probability.FiniteProbability

/-- **The majority predictor on $n$ labels.** For $n$ binary labels $y$, it predicts positive when
the positive labels are at least as many as the negative ones, which is
$n \le 2 \cdot \#\{k : y_k = \mathrm{true}\}$, and negative otherwise. Ties and the empty list give
positive.

Source: in substance, the majority inducer of R. Kohavi, *A Study of Cross-Validation and Bootstrap
for Accuracy Estimation and Model Selection*, IJCAI, 1995; introduced here, as notation. -/
def majority {n : ℕ} (y : Fin n → Bool) : Bool :=
  decide (n ≤ 2 * onesCount y)

-- The number of positive labels as a sum of indicators.
private lemma onesCount_eq_sum {m : ℕ} (y : Fin m → Bool) :
    onesCount y = ∑ k, if y k = true then 1 else 0 := by
  rw [onesCount, card_filter]

-- Leaving out the label `i` removes it from the count of positive labels.
private lemma onesCount_removeNth {n : ℕ} (S : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    onesCount (i.removeNth S) + (if S i = true then 1 else 0) = onesCount S := by
  rw [onesCount_eq_sum, onesCount_eq_sum, Fin.sum_univ_succAbove _ i, add_comm]
  rfl

-- The error at the left-out label `i`, by its value.
private lemma error_at {n : ℕ} (S : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    (if majority (i.removeNth S) = S i then (0 : ℝ) else 1) =
      if S i = true then (if onesCount S ≤ n + 1 - onesCount S then 1 else 0)
      else (if n + 1 - onesCount S ≤ onesCount S + 1 then 1 else 0) := by
  have h := onesCount_removeNth S i
  have hle : onesCount S ≤ n + 1 := by
    rw [onesCount]
    exact (card_filter_le _ _).trans (by simp)
  unfold majority
  cases hS : S i
  · simp only [hS, Bool.false_eq_true, ite_false, add_zero] at h ⊢
    rw [h]
    by_cases hc : n ≤ 2 * onesCount S
    · have hc' : n + 1 - onesCount S ≤ onesCount S + 1 := by omega
      simp [hc, hc']
    · have hc' : ¬ (n + 1 - onesCount S ≤ onesCount S + 1) := by omega
      simp [hc, hc']
  · simp only [hS, ite_true] at h ⊢
    by_cases hc : n ≤ 2 * onesCount (i.removeNth S)
    · have hc' : ¬ (onesCount S ≤ n + 1 - onesCount S) := by omega
      simp [hc, hc']
    · have hc' : onesCount S ≤ n + 1 - onesCount S := by omega
      simp [hc, hc']

-- The leave-one-out error in closed form, with `a` positive and `b` negative labels.
private lemma risk_eq {n : ℕ} (S : Fin (n + 1) → Bool) :
    leaveOneOutRisk (fun h z : Bool => if h = z then (0 : ℝ) else 1) majority S =
      ((onesCount S : ℝ) * (if onesCount S ≤ n + 1 - onesCount S then 1 else 0) +
        ((n + 1 - onesCount S : ℕ) : ℝ) *
          (if n + 1 - onesCount S ≤ onesCount S + 1 then 1 else 0)) / (n + 1) := by
  have hle : onesCount S ≤ n + 1 := by
    rw [onesCount]
    exact (card_filter_le _ _).trans (by simp)
  unfold leaveOneOutRisk
  simp only [error_at]
  set X : ℝ := if onesCount S ≤ n + 1 - onesCount S then 1 else 0
  set Y : ℝ := if n + 1 - onesCount S ≤ onesCount S + 1 then 1 else 0
  rw [← sum_filter_add_sum_filter_not univ (fun i => S i = true)]
  have h1 : ∑ i ∈ univ.filter (fun i => S i = true), (if S i = true then X else Y) =
      ∑ _i ∈ univ.filter (fun i => S i = true), X :=
    sum_congr rfl fun i hi => ite_eq_left (mem_filter.1 hi).2
  have h2 : ∑ i ∈ univ.filter (fun i => ¬ S i = true), (if S i = true then X else Y) =
      ∑ _i ∈ univ.filter (fun i => ¬ S i = true), Y :=
    sum_congr rfl fun i hi => ite_eq_right (mem_filter.1 hi).2
  rw [h1, h2]
  simp only [sum_const, nsmul_eq_mul]
  have hT : #(univ.filter fun i => S i = true) = onesCount S := rfl
  have hF : #(univ.filter fun i => ¬ S i = true) = n + 1 - onesCount S := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin, hT]
  rw [hT, hF]
  push_cast
  field_simp

/-- **The leave-one-out error of the majority predictor, ties and the empty list to positive, is $1$
on a balanced data set.** Let $S$ be $N = n + 1$ binary labels, $a$ of them positive and $b = N - a$
negative. Train the majority predictor on the other $n$ labels for each label in turn and average
the 0-1 losses of its predictions against the left-out labels. This leave-one-out error is

1. $1$ if $a = b$;
2. $1$ if $b = a + 1$;
3. $b/N$ if $a \ge b + 1$;
4. $a/N$ if $b \ge a + 2$.

Source: in substance, the example of the majority inducer in R. Kohavi, *A Study of Cross-Validation
and Bootstrap for Accuracy Estimation and Model Selection*, IJCAI, 1995. Derived here: the 4
cases. -/
theorem leaveOneOutRisk_majority {n : ℕ} (S : Fin (n + 1) → Bool) :
    let r := leaveOneOutRisk (fun h z : Bool => if h = z then (0 : ℝ) else 1) majority S
    let a := onesCount S
    let b := n + 1 - onesCount S
    (a = b → r = 1) ∧ (b = a + 1 → r = 1) ∧ (b + 1 ≤ a → r = b / (n + 1)) ∧
      (a + 2 ≤ b → r = a / (n + 1)) := by
  intro r a b
  have hle : a ≤ n + 1 := by
    simp only [a, onesCount]
    exact (card_filter_le _ _).trans (by simp)
  have hr := risk_eq S
  have hN : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [r, hr, ← show a = onesCount S from rfl]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), div_eq_one_iff_eq hN.ne']
    have : (a : ℝ) + b = n + 1 := by
      have : a + b = n + 1 := by omega
      exact_mod_cast this
    linarith
  · simp only [r, hr, ← show a = onesCount S from rfl]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), div_eq_one_iff_eq hN.ne']
    have : (a : ℝ) + b = n + 1 := by
      have : a + b = n + 1 := by omega
      exact_mod_cast this
    linarith
  · simp only [r, hr, ← show a = onesCount S from rfl]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    ring
  · simp only [r, hr, ← show a = onesCount S from rfl]
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    ring

-- Flipping the left-out label does not change the training labels and changes the error to its
-- complement, so each label errs on exactly half of the label vectors.
private lemma sum_error {n : ℕ} (i : Fin (n + 1)) :
    ∑ y : Fin (n + 1) → Bool, (if majority (i.removeNth y) = y i then (0 : ℝ) else 1) =
      2 ^ n := by
  set E : (Fin (n + 1) → Bool) → ℝ := fun y => if majority (i.removeNth y) = y i then 0 else 1
  let φ : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun y => Function.update y i (!y i)
      invFun := fun y => Function.update y i (!y i)
      left_inv := fun y => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      right_inv := fun y => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj] }
  have hflip : ∀ y, E y + E (φ y) = 1 := by
    intro y
    simp only [E, φ, Equiv.coe_fn_mk, Fin.removeNth_update, Function.update_self]
    cases majority (i.removeNth y) <;> cases y i <;> simp
  have hsum : ∑ y, E (φ y) = ∑ y, E y := Equiv.sum_comp φ E
  have htotal : ∑ y, (E y + E (φ y)) = 2 ^ (n + 1) := by
    simp only [hflip, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [sum_add_distrib, hsum] at htotal
  have : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  linarith

/-- **For $N = n + 1 \ge 1$ labels, the leave-one-out error of the majority predictor, ties and the
empty list to positive, has the mean $1/2$ over the $2^N$ label vectors and equals $1$ for exactly
$\binom{N}{\lfloor N/2 \rfloor}$ of them.** Let $N = n + 1$. Then

1. the mean of the leave-one-out error over the $2^N$ label vectors is $1/2$;
2. the leave-one-out error is $1$ for exactly $\binom{N}{\lfloor N/2 \rfloor}$ label vectors.

For the labels of $N$ independent fair coins every label vector has the probability $2^{-N}$, so the
mean over the label vectors is the expectation, and the error is $1$ with probability
$\binom{N}{\lfloor N/2 \rfloor}/2^N$.

Source: derived here, for the majority inducer of R. Kohavi, *A Study of Cross-Validation and
Bootstrap for Accuracy Estimation and Model Selection*, IJCAI, 1995. -/
theorem fair_coins (n : ℕ) :
    sampleMean (fun y : Fin (n + 1) → Bool =>
        leaveOneOutRisk (fun h z : Bool => if h = z then (0 : ℝ) else 1) majority y) = 1 / 2 ∧
      #{y : Fin (n + 1) → Bool |
          leaveOneOutRisk (fun h z : Bool => if h = z then (0 : ℝ) else 1) majority y = 1} =
        (n + 1).choose ((n + 1) / 2) := by
  constructor
  · rw [sampleMean_eq_sum_div]
    unfold leaveOneOutRisk
    rw [← mul_sum, sum_comm]
    simp only [sum_error, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool]
    push_cast
    field_simp
    ring
  · -- the error is `1` exactly when `a = ⌊N/2⌋`
    have hiff : ∀ y : Fin (n + 1) → Bool,
        leaveOneOutRisk (fun h z : Bool => if h = z then (0 : ℝ) else 1) majority y = 1 ↔
          onesCount y = (n + 1) / 2 := by
      intro y
      obtain ⟨h1, h2, h3, h4⟩ := leaveOneOutRisk_majority y
      have hle : onesCount y ≤ n + 1 := by
        rw [onesCount]
        exact (card_filter_le _ _).trans (by simp)
      have hN : (0 : ℝ) < n + 1 := by positivity
      constructor
      · intro hr
        by_contra hne
        rcases Nat.lt_or_ge (n + 1 - onesCount y + 1) (onesCount y + 1) with hlt | hge
        · rw [h3 (by omega), div_eq_one_iff_eq hN.ne'] at hr
          have : ((n + 1 - onesCount y : ℕ) : ℝ) < n + 1 := by
            have : n + 1 - onesCount y < n + 1 := by omega
            exact_mod_cast this
          linarith
        · rw [h4 (by omega), div_eq_one_iff_eq hN.ne'] at hr
          have : (onesCount y : ℝ) < n + 1 := by
            have : onesCount y < n + 1 := by omega
            exact_mod_cast this
          linarith
      · intro h
        rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact h1 (by omega)
        · exact h2 (by omega)
    rw [filter_congr fun y _ => hiff y, card_filter_onesCount_eq]

end Cslib.MachineLearning.MajorityLeaveOneOut
