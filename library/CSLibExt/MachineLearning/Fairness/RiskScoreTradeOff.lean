/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibrated and balanced risk scores need perfect prediction or equal base rates

A risk score assigns each person a score in $[0, 1]$, for instance the probability that a model's
answer is right, or that a defendant reoffends. Three properties are often asked of it across two
groups: calibration within groups (among the people of a group who receive score $v$, a share $v$ is
positive), and balance for the positive and for the negative class (the positives of both groups
receive the same mean score, and so do the negatives). Can a score have all three?

Take two groups with frequencies $a_t(\sigma) \ge 0$ of finitely many feature vectors $\sigma$, each
occurring in some group, a probability $p_\sigma \in [0, 1]$ of the positive class for each feature,
the same in both groups, and base rates $\mu_t = \sum_\sigma a_t(\sigma) p_\sigma \in (0, 1)$. A
risk assignment sends feature $\sigma$ to bin $b$ with probability $q_\sigma(b)$, and bin $b$ has
the score $v_b \in [0, 1]$. Then calibration within groups and balance for both classes force
perfect prediction, $p_\sigma \in \{0, 1\}$ for every feature, or equal base rates $\mu_1 = \mu_2$;
conversely, in either case some assignment has all three properties.

* `baseRate`, `cellMass`, `cellPositive`, `meanScorePositive`, `meanScoreNegative`: the base rates,
  the mass and the positive mass of a group in a bin, and the class-conditional mean scores.
* `IsCalibratedWithinGroups`, `IsBalanced`: the three properties.
* `perfect_or_eq_of_calibrated_balanced`: the trade-off.
* `exists_calibrated_balanced`: the converse.

Calibration makes $\sum_b v_b(1 - v_b) N_t(b)$, with $N_t(b)$ the mass of group $t$ in bin $b$,
equal both to $(1 - \mu_t)x$ and to $\mu_t(1 - y)$, where $x$ and $y$ are the mean scores of the
negatives and the positives, common to both groups by balance; different base rates then force
$x = 0$ and $y = 1$.

## References

* J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair Determination of
  Risk Scores*, ITCS, 2017.
-/

@[expose] public section

namespace Cslib.MachineLearning.Fairness.RiskScoreTradeOff

open Finset

variable {Φ B : Type*} [Fintype Φ] [Fintype B]

/-- **Base rate of a group.** For two groups $t$, indexed by the booleans, with frequencies
$a_t(\sigma)$ of finitely many features $\sigma$, and probabilities $p_\sigma$ of the positive
class, the number $\mu_t = \sum_\sigma a_t(\sigma) p_\sigma$.

Source: J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair
Determination of Risk Scores*, ITCS 2017, §1.1, in substance. -/
noncomputable def baseRate (a : Bool → Φ → ℝ) (p : Φ → ℝ) (t : Bool) : ℝ := ∑ σ, a t σ * p σ

/-- **Mass of a group in a bin.** For frequencies $a_t(\sigma)$ and a risk assignment that sends
feature $\sigma$ to bin $b$ with probability $q_\sigma(b)$, the number
$N_t(b) = \sum_\sigma a_t(\sigma) q_\sigma(b)$.

Source: introduced here, as notation. -/
noncomputable def cellMass (a : Bool → Φ → ℝ) (q : Φ → B → ℝ) (t : Bool) (b : B) : ℝ :=
  ∑ σ, a t σ * q σ b

/-- **Positive mass of a group in a bin.** For frequencies $a_t(\sigma)$, probabilities $p_\sigma$
of the positive class and a risk assignment $q_\sigma(b)$, the number
$\sum_\sigma a_t(\sigma) q_\sigma(b) p_\sigma$.

Source: introduced here, as notation. -/
noncomputable def cellPositive (a : Bool → Φ → ℝ) (p : Φ → ℝ) (q : Φ → B → ℝ) (t : Bool) (b : B) :
    ℝ :=
  ∑ σ, a t σ * q σ b * p σ

/-- **Calibration within groups.** For frequencies $a_t(\sigma)$, probabilities $p_\sigma$, scores
$v_b$ of the bins and a risk assignment $q_\sigma(b)$: in every bin $b$ in which group $t$ has
positive mass $N_t(b) > 0$, a share $v_b$ of that mass is positive,
$\sum_\sigma a_t(\sigma) q_\sigma(b) p_\sigma = v_b N_t(b)$.

Source: J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair
Determination of Risk Scores*, ITCS 2017, §1.1, in substance. -/
def IsCalibratedWithinGroups (a : Bool → Φ → ℝ) (p : Φ → ℝ) (v : B → ℝ) (q : Φ → B → ℝ) : Prop :=
  ∀ t b, 0 < cellMass a q t b → cellPositive a p q t b = v b * cellMass a q t b

/-- **Mean score of the positives of a group.** For frequencies $a_t(\sigma)$, probabilities
$p_\sigma$, scores $v_b$ and a risk assignment $q_\sigma(b)$, the number
$\bigl(\sum_\sigma a_t(\sigma) p_\sigma \sum_b q_\sigma(b) v_b\bigr)/\mu_t$.

Source: J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair
Determination of Risk Scores*, ITCS 2017, §1.1, in substance. -/
noncomputable def meanScorePositive (a : Bool → Φ → ℝ) (p : Φ → ℝ) (v : B → ℝ) (q : Φ → B → ℝ)
    (t : Bool) : ℝ :=
  (∑ σ, a t σ * p σ * ∑ b, q σ b * v b) / baseRate a p t

/-- **Mean score of the negatives of a group.** For frequencies $a_t(\sigma)$, probabilities
$p_\sigma$, scores $v_b$ and a risk assignment $q_\sigma(b)$, the number
$\bigl(\sum_\sigma a_t(\sigma) (1 - p_\sigma) \sum_b q_\sigma(b) v_b\bigr)/(1 - \mu_t)$.

Source: J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair
Determination of Risk Scores*, ITCS 2017, §1.1, in substance. -/
noncomputable def meanScoreNegative (a : Bool → Φ → ℝ) (p : Φ → ℝ) (v : B → ℝ) (q : Φ → B → ℝ)
    (t : Bool) : ℝ :=
  (∑ σ, a t σ * (1 - p σ) * ∑ b, q σ b * v b) / (1 - baseRate a p t)

/-- **Balance for both classes.** For frequencies $a_t(\sigma)$, probabilities $p_\sigma$, scores
$v_b$ and a risk assignment $q_\sigma(b)$: the positives of both groups have the same mean score,
and so do the negatives.

Source: J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair
Determination of Risk Scores*, ITCS 2017, §1.1, in substance. -/
def IsBalanced (a : Bool → Φ → ℝ) (p : Φ → ℝ) (v : B → ℝ) (q : Φ → B → ℝ) : Prop :=
  meanScorePositive a p v q true = meanScorePositive a p v q false ∧
    meanScoreNegative a p v q true = meanScoreNegative a p v q false

section Proof

variable {a : Bool → Φ → ℝ} {p : Φ → ℝ} {v : B → ℝ} {q : Φ → B → ℝ}

omit [Fintype B] in
-- under calibration on the cells of positive mass, every cell is calibrated
private theorem cellPositive_eq (ha0 : ∀ t σ, 0 ≤ a t σ)
    (hq0 : ∀ σ b, 0 ≤ q σ b) (hcal : IsCalibratedWithinGroups a p v q) (t : Bool) (b : B) :
    cellPositive a p q t b = v b * cellMass a q t b := by
  by_cases hpos : 0 < cellMass a q t b
  · exact hcal t b hpos
  have hN : cellMass a q t b = 0 :=
    le_antisymm (not_lt.1 hpos) (sum_nonneg fun σ _ => mul_nonneg (ha0 t σ) (hq0 σ b))
  have hz := (sum_eq_zero_iff_of_nonneg fun σ _ => mul_nonneg (ha0 t σ) (hq0 σ b)).1 hN
  rw [hN, mul_zero, cellPositive]
  exact sum_eq_zero fun σ hσ => by rw [hz σ hσ, zero_mul]

-- the total score of the negatives of a group is `∑ b, v b (1 - v b) N t b`
private theorem sum_neg_score (ha0 : ∀ t σ, 0 ≤ a t σ)
    (hq0 : ∀ σ b, 0 ≤ q σ b) (hcal : IsCalibratedWithinGroups a p v q) (t : Bool) :
    ∑ σ, a t σ * (1 - p σ) * ∑ b, q σ b * v b = ∑ b, v b * (1 - v b) * cellMass a q t b := by
  have h : ∀ b, v b * (1 - v b) * cellMass a q t b =
      v b * (cellMass a q t b - cellPositive a p q t b) := fun b => by
    rw [cellPositive_eq ha0 hq0 hcal]; ring
  rw [sum_congr rfl fun b _ => h b]
  simp only [cellMass, cellPositive, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun σ _ => by ring

-- the base rate minus the total score of the positives of a group is the same sum
private theorem baseRate_sub_sum_pos_score (ha0 : ∀ t σ, 0 ≤ a t σ)
    (hq0 : ∀ σ b, 0 ≤ q σ b) (hq1 : ∀ σ, ∑ b, q σ b = 1) (hcal : IsCalibratedWithinGroups a p v q)
    (t : Bool) :
    baseRate a p t - ∑ σ, a t σ * p σ * ∑ b, q σ b * v b =
      ∑ b, v b * (1 - v b) * cellMass a q t b := by
  have hμ : baseRate a p t = ∑ b, cellPositive a p q t b := by
    simp only [baseRate, cellPositive]
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => by rw [← sum_mul, ← mul_sum, hq1, mul_one]
  have hs : ∑ σ, a t σ * p σ * ∑ b, q σ b * v b = ∑ b, v b * cellPositive a p q t b := by
    simp only [cellPositive, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun σ _ => by ring
  rw [hμ, hs, ← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by rw [cellPositive_eq ha0 hq0 hcal]; ring

-- with nonnegative weights and `v ∈ [0, 1]`, the sum `∑ b, v b (1 - v b) N t b` is nonnegative
private theorem sum_var_nonneg (ha0 : ∀ t σ, 0 ≤ a t σ) (hv : ∀ b, v b ∈ Set.Icc (0 : ℝ) 1)
    (hq0 : ∀ σ b, 0 ≤ q σ b) (t : Bool) : 0 ≤ ∑ b, v b * (1 - v b) * cellMass a q t b :=
  sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hv b).1 (by linarith [(hv b).2]))
    (sum_nonneg fun σ _ => mul_nonneg (ha0 t σ) (hq0 σ b))

/-- **For two groups with nonnegative frequencies, every feature occurring in some group,
probabilities $p_\sigma \in [0, 1]$ and base rates in $(0, 1)$, a risk assignment with scores in
$[0, 1]$, calibrated within groups and balanced for both classes, forces perfect prediction or equal
base rates.** If a risk assignment $q_\sigma(b) \ge 0$ with $\sum_b q_\sigma(b) = 1$ and scores
$v_b \in [0, 1]$ satisfies calibration within groups and balance for the positive and the negative
class, then $p_\sigma \in \{0, 1\}$ for every feature $\sigma$, or $\mu_1 = \mu_2$.

Source: J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair
Determination of Risk Scores*, ITCS, 2017, Theorem 1.1, in substance; derived here. -/
theorem perfect_or_eq_of_calibrated_balanced (ha0 : ∀ t σ, 0 ≤ a t σ)
    (hocc : ∀ σ, ∃ t, 0 < a t σ) (hp : ∀ σ, p σ ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ t, 0 < baseRate a p t ∧ baseRate a p t < 1) (hv : ∀ b, v b ∈ Set.Icc (0 : ℝ) 1)
    (hq0 : ∀ σ b, 0 ≤ q σ b) (hq1 : ∀ σ, ∑ b, q σ b = 1) (hcal : IsCalibratedWithinGroups a p v q)
    (hbal : IsBalanced a p v q) :
    (∀ σ, p σ = 0 ∨ p σ = 1) ∨ baseRate a p true = baseRate a p false := by
  by_cases heq : baseRate a p true = baseRate a p false
  · exact Or.inr heq
  left
  set K : Bool → ℝ := fun t => ∑ b, v b * (1 - v b) * cellMass a q t b
  have hK0 : ∀ t, 0 ≤ K t := sum_var_nonneg ha0 hv hq0
  -- the two mean scores of a group through `K`
  have hneg : ∀ t, meanScoreNegative a p v q t = K t / (1 - baseRate a p t) := fun t => by
    rw [meanScoreNegative, sum_neg_score ha0 hq0 hcal]
  have hpos : ∀ t, meanScorePositive a p v q t = 1 - K t / baseRate a p t := fun t => by
    have h := baseRate_sub_sum_pos_score ha0 hq0 hq1 hcal t
    have h' : ∑ σ, a t σ * p σ * ∑ b, q σ b * v b + K t = baseRate a p t := by
      simp only [K]; linarith
    rw [meanScorePositive, eq_sub_iff_add_eq, ← add_div, h', div_self (hμ t).1.ne']
  obtain ⟨h1, h2⟩ := hbal
  rw [hpos, hpos] at h1
  rw [hneg, hneg] at h2
  -- `K t = x (1 - μ t) = z μ t` with common `x, z ≥ 0`, so `x = z = 0` when the base rates differ
  set x := K true / (1 - baseRate a p true)
  set z := K true / baseRate a p true
  have hT1 : K true = x * (1 - baseRate a p true) := by
    rw [div_mul_cancel₀ _ (by linarith [(hμ true).2])]
  have hT2 : K true = z * baseRate a p true := by rw [div_mul_cancel₀ _ (hμ true).1.ne']
  have hF1 : K false = x * (1 - baseRate a p false) := by
    rw [h2, div_mul_cancel₀ _ (by linarith [(hμ false).2])]
  have hF2 : K false = z * baseRate a p false := by
    have : z = K false / baseRate a p false := by linarith
    rw [this, div_mul_cancel₀ _ (hμ false).1.ne']
  have hx : 0 ≤ x := div_nonneg (hK0 true) (by linarith [(hμ true).2])
  have hz : 0 ≤ z := div_nonneg (hK0 true) (hμ true).1.le
  have hsum : (x + z) * (baseRate a p true - baseRate a p false) = 0 := by nlinarith
  have hxz : x + z = 0 := (mul_eq_zero.1 hsum).resolve_right (sub_ne_zero.2 heq)
  have hx0 : x = 0 := by linarith
  have hKz : ∀ t, K t = 0 := fun t => by
    cases t
    · rw [hF1, hx0, zero_mul]
    · rw [hT1, hx0, zero_mul]
  -- every occupied bin has score `0` or `1`, and calibration gives `p σ ∈ {0, 1}`
  intro σ
  obtain ⟨t, ht⟩ := hocc σ
  obtain ⟨b, hb⟩ : ∃ b, 0 < q σ b := by
    by_contra hne
    simp only [not_exists, not_lt] at hne
    have : ∑ b, q σ b ≤ 0 := sum_nonpos fun b _ => hne b
    linarith [hq1 σ]
  have hNpos : 0 < cellMass a q t b :=
    lt_of_lt_of_le (mul_pos ht hb) (single_le_sum (f := fun σ' => a t σ' * q σ' b)
      (fun σ' _ => mul_nonneg (ha0 t σ') (hq0 σ' b)) (mem_univ σ))
  have hvb : v b * (1 - v b) = 0 := by
    have hterm := (sum_eq_zero_iff_of_nonneg fun b' _ => mul_nonneg (mul_nonneg (hv b').1
      (by linarith [(hv b').2])) (sum_nonneg fun σ' _ => mul_nonneg (ha0 t σ') (hq0 σ' b'))).1
      (hKz t) b (mem_univ b)
    exact (mul_eq_zero.1 hterm).resolve_right hNpos.ne'
  have hcell := cellPositive_eq ha0 hq0 hcal t b
  rcases mul_eq_zero.1 hvb with h0 | h1
  · -- a bin of score `0` holds no positive
    left
    rw [h0, zero_mul, cellPositive] at hcell
    have := (sum_eq_zero_iff_of_nonneg fun σ' _ => mul_nonneg (mul_nonneg (ha0 t σ') (hq0 σ' b))
      (hp σ').1).1 hcell σ (mem_univ σ)
    exact (mul_eq_zero.1 this).resolve_left (mul_pos ht hb).ne'
  · -- a bin of score `1` holds no negative
    right
    have hv1 : v b = 1 := by linarith
    rw [hv1, one_mul] at hcell
    have hd : ∑ σ', (a t σ' * q σ' b - a t σ' * q σ' b * p σ') = 0 := by
      rw [sum_sub_distrib]
      simp only [cellPositive, cellMass] at hcell
      linarith
    have := (sum_eq_zero_iff_of_nonneg fun σ' _ => by
      nlinarith [mul_nonneg (ha0 t σ') (hq0 σ' b), (hp σ').2]).1 hd σ (mem_univ σ)
    have h' : a t σ * q σ b * (1 - p σ) = 0 := by linarith
    have := (mul_eq_zero.1 h').resolve_left (mul_pos ht hb).ne'
    linarith

end Proof

/-- **For two groups with frequencies of sum $1$, probabilities $p_\sigma \in [0, 1]$ and base rates
in $(0, 1)$, perfect prediction or equal base rates allow a risk assignment calibrated within groups
and balanced for both classes.** In either case there are finitely many bins with distinct scores
$v_b \in [0, 1]$ and a risk assignment $q_\sigma(b) \ge 0$ with $\sum_b q_\sigma(b) = 1$, calibrated
within groups and balanced for both classes: the score $p_\sigma$ itself in the first case, the
constant score $\mu_1$ in the second.

Source: J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair
Determination of Risk Scores*, ITCS, 2017, §1, the two special cases, in substance; derived here. -/
theorem exists_calibrated_balanced {a : Bool → Φ → ℝ} {p : Φ → ℝ} (ha1 : ∀ t, ∑ σ, a t σ = 1)
    (hp : ∀ σ, p σ ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ t, 0 < baseRate a p t ∧ baseRate a p t < 1)
    (h : (∀ σ, p σ = 0 ∨ p σ = 1) ∨ baseRate a p true = baseRate a p false) :
    ∃ (B : Type) (_ : Fintype B) (v : B → ℝ) (q : Φ → B → ℝ), Function.Injective v ∧
      (∀ b, v b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ σ b, 0 ≤ q σ b) ∧ (∀ σ, ∑ b, q σ b = 1) ∧
      IsCalibratedWithinGroups a p v q ∧ IsBalanced a p v q := by
  rcases h with hperf | heq
  · -- perfect prediction: the score is the label
    have hsq : ∀ σ, p σ * p σ = p σ := fun σ => by rcases hperf σ with h | h <;> rw [h] <;> norm_num
    have hpos : ∀ t, ∑ σ, a t σ * p σ * p σ = baseRate a p t := fun t =>
      sum_congr rfl fun σ _ => by rw [mul_assoc, hsq]
    have hneg : ∀ t, ∑ σ, a t σ * (1 - p σ) * p σ = 0 := fun t =>
      sum_eq_zero fun σ _ => by rw [mul_assoc, sub_mul, one_mul, hsq, sub_self, mul_zero]
    refine ⟨Bool, inferInstance, fun b => if b then 1 else 0, fun σ b => if b then p σ else 1 - p σ,
      fun b c hbc => ?_, fun b => ?_, fun σ b => ?_, fun σ => ?_, fun t b _ => ?_, ?_, ?_⟩
    · cases b <;> cases c <;> simp_all
    · cases b <;> simp
    · cases b <;> simp [(hp σ).1, (hp σ).2]
    · simp
    · cases b
      · simp only [cellPositive, cellMass, Bool.false_eq_true, ↓reduceIte, zero_mul]
        rw [← hneg t]
      · simp only [cellPositive, cellMass, ↓reduceIte, one_mul]
        rw [hpos t, baseRate]
    · simp only [meanScorePositive, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one,
        mul_zero, add_zero, hpos, div_self (hμ _).1.ne']
    · simp only [meanScoreNegative, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one,
        mul_zero, add_zero, hneg, zero_div]
  · -- equal base rates: the constant score μ
    set m := baseRate a p true
    refine ⟨Unit, inferInstance, fun _ => m, fun _ _ => 1, fun _ _ _ => rfl,
      fun _ => ⟨(hμ true).1.le, (hμ true).2.le⟩, fun _ _ => zero_le_one, fun _ => by simp,
      fun t _ _ => ?_, ?_, ?_⟩
    · have hm : baseRate a p t = m := by cases t <;> simp [m, heq]
      simp only [cellPositive, cellMass, mul_one, ha1]
      rw [← hm, baseRate]
    · have hm : ∀ t, baseRate a p t = m := fun t => by cases t <;> simp [m, heq]
      have e : ∀ t, ∑ σ, a t σ * p σ * ∑ _b : Unit, 1 * m = m * baseRate a p t := fun t => by
        simp only [Finset.univ_unique, sum_singleton, one_mul, baseRate, mul_sum]
        exact sum_congr rfl fun σ _ => by ring
      simp only [meanScorePositive, e, mul_div_assoc, div_self (hμ _).1.ne']
    · have e : ∀ t, ∑ σ, a t σ * (1 - p σ) * ∑ _b : Unit, 1 * m = m * (1 - baseRate a p t) :=
        fun t => by
          simp only [Finset.univ_unique, sum_singleton, one_mul]
          rw [baseRate, show (1 : ℝ) - ∑ σ, a t σ * p σ = ∑ σ, a t σ - ∑ σ, a t σ * p σ by
            rw [ha1], mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun σ _ => by ring
      simp only [meanScoreNegative]
      rw [e, e, mul_div_assoc, mul_div_assoc, div_self (sub_ne_zero.2 (hμ true).2.ne'),
        div_self (sub_ne_zero.2 (hμ false).2.ne')]

end Cslib.MachineLearning.Fairness.RiskScoreTradeOff
