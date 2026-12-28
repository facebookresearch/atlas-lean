/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field
import MathlibExt.Analysis.MonotonePowerSumInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Keeping an arm until it fails m times in a row

The simplest rule for $K$ arms with success probabilities $p_1, \dots, p_K < 1$: keep pulling the
present arm until it has failed $m$ times in a row, then go to the next arm, cyclically. For $m = 1$
the rule keeps what works and changes what fails. How good is its success rate, and what does a
larger $m$ change?

The setting: the rewards of each arm are independent, with success probability $p_i$, and nothing is
assumed about the joint law of different arms; a stay on an arm keeps pulling it until $m$ failures
in a row. The mean length of a stay on arm $i$ is $E_m(p_i) = \sum_{j=1}^{m} (1 - p_i)^{-j}$, and
the success rate of the first cycle through the arms is the ratio
$R_m = \sum_i ((1 - p_i)^{-m} - 1) / \sum_i E_m(p_i)$ of its mean number of successes to its mean
length. This interpretation needs $0 \le p_i < 1$, at least one arm and $m \ge 1$; the formulas for
$E_m$ and $R_m$ also make sense for other real numbers, which some statements below allow.

* `failureRun x t`: the number of failures in a row that end the first $t$ rewards $x$.
* `stayLength m x`: the number of pulls of the stay that keeps pulling an arm with the rewards $x$
  until $m$ failures in a row.
* `staySuccesses m x`: the number of successes of that stay.
* `stayMean m p`: the expression $E_m(p) = \sum_{j=1}^{m} (1 - p)^{-j}$, for $0 \le p < 1$ the mean
  length of a stay.
* `cycleRate p m`: the expression $R_m$, for $0 \le p_i < 1$, $m \ge 1$ and at least one arm the
  success rate of a cycle.
* `stay_length_mean`: for independent rewards with success probability $p < 1$ and every $m$, a stay
  is finite almost surely, its mean length is $E_m(p)$, which is $(1 - (1 - p)^m)/(p (1 - p)^m)$ for
  $p > 0$, and its mean number of successes is $p E_m(p) = (1 - p)^{-m} - 1$.
* `first_cycle`: for arms with independent rewards with success probabilities $p_i < 1$ and every
  $m$, the first cycle has the mean length $\sum_i E_m(p_i)$ and the mean number of successes
  $\sum_i ((1 - p_i)^{-m} - 1)$, and $R_m = \sum_i p_i E_m(p_i) / \sum_i E_m(p_i)$, a quotient by
  $0$ being read as $0$; for $m \ge 1$ and at least one arm this is the mean of the $p_i$ weighted
  by the $E_m(p_i)$.
* `stay_ratio`: for real numbers $p_1 < 1$ and $0 \le p_2 < 1$ and every $m$,
  $E_m(p_1)/E_m(p_2) \ge ((1 - p_2)/(1 - p_1))^m/m$, with equality for $m = 1$, and the ratio tends
  to infinity when $p_2 < p_1$.
* `one_failure`: for $K \ge 1$ arms with real numbers $p_i < 1$ and $m = 1$, the weights
  $E_1(p_i)/\sum_j E_1(p_j)$ are $(1 - p_i)^{-1}/\sum_j (1 - p_j)^{-1}$,
  $R_1 = 1 - K/\sum_i (1 - p_i)^{-1}$, and $R_1$ is at least the mean of the $p_i$, with equality
  exactly when all the $p_i$ are equal; for $0 \le p_i < 1$ the weights are the shares of the stays
  in the mean length of a cycle.
* `cycle_rate_grows`: for at least one arm and success probabilities $0 \le p_i < 1$, $R_m$ does not
  decrease with $m$, is at most $\max_i p_i$ for $m \ge 1$, with equality exactly when all the $p_i$
  are equal, and tends to $\max_i p_i$.

**Reading.** Let $0 \le p_i < 1$, with at least one arm. For one failure, $m = 1$, the ratio $R_1$
of the mean number of successes to the mean length of a cycle is at least the mean reward per pull
of an arm chosen uniformly at random, and larger unless all the $p_i$ are equal: with the success
probabilities $3/5$ and $1/2$ it is $5/9$, against $11/20$ for the uniform choice and $3/5$ for the
best arm. This compares ratios of means; it is not a statement on the realized share of successes in
a cycle, on the mean of that share, or on a finite number of pulls. For a fixed $m \ge 1$ every arm
keeps the positive share $E_m(p_i)/\sum_j E_m(p_j)$ of the mean length of a cycle, so $R_m$ stays
below $p_* = \max_i p_i$ unless all the $p_i$ are equal: against $p_*$ on every pull, the first
cycle loses on average $\sum_i (p_* - p_i) E_m(p_i) = (p_* - R_m) \sum_i E_m(p_i)$. A larger $m$
helps: $R_m$ does not decrease and tends to $p_*$, from $5/9$ for $m = 1$ to $33/59$ for $m = 2$ in
the example, and for $p_2 < p_1$ the ratio $E_m(p_1)/E_m(p_2)$ of the mean stays is at least $a^m/m$
with $a = (1 - p_2)/(1 - p_1) > 1$; but each visit to a worse arm then costs at least $m$ pulls. If
the rewards of different arms are also independent of each other, then for a fixed $m \ge 1$ the
successive cycles are independent with the same law, and by the renewal–reward theorem $R_m$ is
almost surely the success rate in the long run (not formalized).

Not claimed: a number $m$ that grows with time, a regret bound, rewards other than $0$ and $1$, arms
with success probability $1$, which for $m \ge 1$ are never left, and the cycles after the first.

## References

* H. Robbins, *Some aspects of the sequential design of experiments*, Bull. Amer. Math. Soc. 58
  (1952), 527–535 (not read; unverified).
* S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and
  signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008),
  e1000213, Background, "Duration modeling" (not read; unverified).
* M. Zelen, *Play the winner rule and the controlled clinical trial*, J. Amer. Statist. Assoc. 64
  (1969), 131–146 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.KeepUntilFailures

open MeasureTheory Finset Filter
open scoped Topology ENNReal

/-- **The failures in a row at the end of the first rewards.** For rewards
$x_0, x_1, \dots \in \{0, 1\}$ of the successive pulls of an arm, $1$ for a success and $0$ for a
failure, the number $f_t$ of failures in a row that end the first $t$ rewards is given by $f_0 = 0$,
$f_{t+1} = 0$ if $x_t = 1$ and $f_{t+1} = f_t + 1$ if $x_t = 0$.

Source: introduced here. -/
def failureRun (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if x t then 0 else failureRun x t + 1

/-- **The length of a stay on an arm.** A stay keeps pulling an arm until it has failed $m$ times in
a row. For a natural number $m$ and rewards $x_0, x_1, \dots \in \{0, 1\}$ of the successive pulls,
with $f_s$ the number of failures in a row that end the first $s$ rewards, the pull $t$, counted
from $0$, happens when $f_s < m$ for every $s \le t$. The length of the stay is the number of pulls
that happen, $N = \sum_{t \ge 0} \mathbf{1}[f_s < m \text{ for every } s \le t]$, in
$\{0, 1, 2, \dots\} \cup \{\infty\}$; for $m = 0$ no pull happens.

Source: introduced here. -/
noncomputable def stayLength (m : ℕ) (x : ℕ → Bool) : ℝ≥0∞ :=
  ∑' t, if ∀ s ≤ t, failureRun x s < m then 1 else 0

/-- **The successes of a stay on an arm.** For a natural number $m$ and rewards
$x_0, x_1, \dots \in \{0, 1\}$ of the successive pulls, with $f_s$ the number of failures in a row
that end the first $s$ rewards, the number of successes of the stay that keeps pulling until $m$
failures in a row is
$S = \sum_{t \ge 0} \mathbf{1}[f_s < m \text{ for every } s \le t \text{ and } x_t = 1]$, in
$\{0, 1, 2, \dots\} \cup \{\infty\}$.

Source: introduced here. -/
noncomputable def staySuccesses (m : ℕ) (x : ℕ → Bool) : ℝ≥0∞ :=
  ∑' t, if (∀ s ≤ t, failureRun x s < m) ∧ x t = true then 1 else 0

/-- **The mean-length expression of a stay.** For a natural number $m$ and a real number $p$,
$E_m(p) = \sum_{j=1}^{m} (1 - p)^{-j}$, where $(1 - p)^{-1}$ is read as $0$ for $p = 1$. For
$0 \le p < 1$ and independent rewards with success probability $p$ this is the mean length of a
stay; outside that range it is only the algebraic expression.

Source: introduced here. -/
noncomputable def stayMean (m : ℕ) (p : ℝ) : ℝ := ∑ j ∈ range m, (1 - p)⁻¹ ^ (j + 1)

/-- **The success-rate expression of a cycle through the arms.** For a finite set of arms with real
numbers $p_i$ and a natural number $m$, $R_m = \sum_i ((1 - p_i)^{-m} - 1) / \sum_i E_m(p_i)$ with
$E_m(p) = \sum_{j=1}^{m} (1 - p)^{-j}$, where $(1 - p_i)^{-1}$ is read as $0$ for $p_i = 1$ and a
quotient by $0$ as $0$. For $0 \le p_i < 1$, $m \ge 1$ and at least one arm it is the ratio of the
mean number of successes to the mean length of a cycle; otherwise it is only the algebraic
expression.

Source: introduced here. -/
noncomputable def cycleRate {ι : Type*} [Fintype ι] (p : ι → ℝ) (m : ℕ) : ℝ :=
  (∑ i, ((1 - p i)⁻¹ ^ m - 1)) / ∑ i, stayMean m (p i)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The runs of failures and the survival weights -/

-- The failures in a row after `t` rewards, starting with `k` failures in a row.
private def runFrom (k : ℕ) (x : ℕ → Bool) : ℕ → ℕ
  | 0 => k
  | t + 1 => if x t then 0 else runFrom k x t + 1

private theorem failureRun_eq (x : ℕ → Bool) : failureRun x = runFrom 0 x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [failureRun, runFrom, ih]

-- The run after `s` rewards depends only on the first `s` rewards.
private theorem runFrom_congr {x y : ℕ → Bool} (k : ℕ) {s : ℕ} (h : ∀ r < s, x r = y r) :
    runFrom k x s = runFrom k y s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [runFrom, h s (Nat.lt_succ_self s), ih fun r hr => h r (Nat.lt_succ_of_lt hr)]

-- The run state after the first reward.
private def nextRun (k : ℕ) (b : Bool) : ℕ := if b then 0 else k + 1

private theorem runFrom_succ (k : ℕ) (x : ℕ → Bool) (s : ℕ) :
    runFrom k x (s + 1) = runFrom (nextRun k (x 0)) (fun r => x (r + 1)) s := by
  induction s with
  | zero => simp [runFrom, nextRun]
  | succ s ih =>
    rw [runFrom, ih]
    simp only [runFrom]

-- The pull `t` of the stay happens: no run of `m` failures ended among the first `t` rewards.
private def Alive (m k : ℕ) (x : ℕ → Bool) (t : ℕ) : Prop := ∀ s ≤ t, runFrom k x s < m

private instance (m k : ℕ) (x : ℕ → Bool) (t : ℕ) : Decidable (Alive m k x t) := by
  unfold Alive
  infer_instance

private theorem alive_congr {m k : ℕ} {x y : ℕ → Bool} {t : ℕ} (h : ∀ r < t, x r = y r) :
    Alive m k x t ↔ Alive m k y t := by
  have key : ∀ s ≤ t, runFrom k x s = runFrom k y s := fun s hs =>
    runFrom_congr k fun r hr => h r (lt_of_lt_of_le hr hs)
  constructor
  · intro ha s hs
    rw [← key s hs]
    exact ha s hs
  · intro ha s hs
    rw [key s hs]
    exact ha s hs

private theorem alive_zero {m k : ℕ} {x : ℕ → Bool} : Alive m k x 0 ↔ k < m := by
  constructor
  · intro h
    exact h 0 le_rfl
  · intro h s hs
    rw [Nat.le_zero.1 hs]
    exact h

private theorem alive_succ {m k : ℕ} {x : ℕ → Bool} {t : ℕ} :
    Alive m k x (t + 1) ↔ k < m ∧ Alive m (nextRun k (x 0)) (fun r => x (r + 1)) t := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _), fun s hs => ?_⟩
    rw [← runFrom_succ]
    exact h (s + 1) (Nat.succ_le_succ hs)
  · rintro ⟨hk, h⟩ s hs
    rcases s with _ | s
    · exact hk
    · rw [runFrom_succ]
      exact h s (Nat.le_of_succ_le_succ hs)

-- A finite list of rewards, extended by failures.
private def extend {t : ℕ} (g : Fin t → Bool) : ℕ → Bool :=
  fun r => if h : r < t then g ⟨r, h⟩ else false

-- The weight of one reward.
private def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

-- The total weight of the reward lists of length `t` along which the stay is still running.
private noncomputable def survival (m : ℕ) (p : ℝ) (k t : ℕ) : ℝ :=
  ∑ g : Fin t → Bool, if Alive m k (extend g) t then ∏ s, coin p (g s) else 0

private theorem survival_zero (m : ℕ) (p : ℝ) (k : ℕ) :
    survival m p k 0 = if k < m then 1 else 0 := by
  simp only [survival, Fintype.sum_unique, univ_eq_empty, prod_empty]
  by_cases hk : k < m
  · simp [hk, alive_zero.2 hk]
  · simp only [hk, ↓reduceIte]
    split_ifs with h
    · exact absurd (alive_zero.1 h) hk
    · rfl

private theorem extend_cons {t : ℕ} (b : Bool) (g : Fin t → Bool) :
    extend (Fin.cons b g : Fin (t + 1) → Bool) 0 = b ∧
      (fun r => extend (Fin.cons b g : Fin (t + 1) → Bool) (r + 1)) = extend g := by
  refine ⟨by simp [extend], funext fun r => ?_⟩
  by_cases hr : r < t
  · have : r + 1 < t + 1 := Nat.succ_lt_succ hr
    simp only [extend, this, hr, ↓reduceDIte]
    exact Fin.cons_succ (α := fun _ => Bool) b g ⟨r, hr⟩
  · have : ¬ r + 1 < t + 1 := fun h => hr (Nat.lt_of_succ_lt_succ h)
    simp [extend, this, hr]

private theorem survival_succ (m : ℕ) (p : ℝ) (k t : ℕ) :
    survival m p k (t + 1) =
      if k < m then p * survival m p 0 t + (1 - p) * survival m p (k + 1) t else 0 := by
  rw [survival, ← (Fin.consEquiv fun _ : Fin (t + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hA : ∀ (b : Bool) (g : Fin t → Bool),
      Alive m k (extend (Fin.cons b g : Fin (t + 1) → Bool)) (t + 1) ↔
        k < m ∧ Alive m (nextRun k b) (extend g) t := by
    intro b g
    rw [alive_succ, (extend_cons b g).1, (extend_cons b g).2]
  simp only [hA]
  by_cases hk : k < m
  · simp only [hk, true_and, ↓reduceIte, survival, nextRun, coin, Bool.false_eq_true, mul_sum]
    congr 1 <;> refine sum_congr rfl fun g _ => ?_ <;> split_ifs <;> simp
  · simp [hk]

private theorem survival_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k t : ℕ) :
    0 ≤ survival m p k t :=
  sum_nonneg fun g _ => by
    split_ifs
    · exact prod_nonneg fun s _ => by unfold coin; split_ifs <;> linarith
    · exact le_rfl

-- The candidate means of the rest of the stay: `∑_{j = k+1}^{m} q^{-j}`.
private noncomputable def restMean (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (m - k), (1 - p)⁻¹ ^ (k + 1 + i)

private theorem restMean_zero (m : ℕ) (p : ℝ) : restMean m p 0 = stayMean m p := by
  simp [restMean, stayMean, add_comm]

private theorem restMean_of_le {m : ℕ} (p : ℝ) {k : ℕ} (hk : m ≤ k) :
    restMean m p k = 0 := by
  simp [restMean, Nat.sub_eq_zero_of_le hk]

-- One more step of the mean: `p * E = q^{-m} - 1`.
private theorem mul_stayMean {p : ℝ} (hp : p < 1) (m : ℕ) :
    p * stayMean m p = (1 - p)⁻¹ ^ m - 1 := by
  have hq : (1 - p) ≠ 0 := by linarith
  have h : ∀ j : ℕ, p * (1 - p)⁻¹ ^ (j + 1) = (1 - p)⁻¹ ^ (j + 1) - (1 - p)⁻¹ ^ j := by
    intro j
    rw [pow_succ]
    field_simp
    ring
  rw [stayMean, mul_sum, sum_congr rfl fun j _ => h j, sum_range_sub (fun j => (1 - p)⁻¹ ^ j),
    pow_zero]

private theorem restMean_rec {m : ℕ} {p : ℝ} (hp : p < 1) {k : ℕ} (hk : k < m) :
    restMean m p k = 1 + p * restMean m p 0 + (1 - p) * restMean m p (k + 1) := by
  have hq : (1 - p) ≠ 0 := by linarith
  have hsplit : m - k = (m - (k + 1)) + 1 := by omega
  rw [restMean_zero, mul_stayMean hp, restMean, restMean, hsplit, sum_range_succ,
    mul_sum]
  have h1 : ∀ i ∈ range (m - (k + 1)),
      (1 - p) * (1 - p)⁻¹ ^ (k + 1 + 1 + i) = (1 - p)⁻¹ ^ (k + 1 + i) := by
    intro i _
    rw [show k + 1 + 1 + i = (k + 1 + i) + 1 by ring, pow_succ]
    field_simp
  rw [sum_congr rfl h1, show k + 1 + (m - (k + 1)) = m by omega]
  ring

private theorem restMean_nonneg {m : ℕ} {p : ℝ} (hp : p < 1) (k : ℕ) :
    0 ≤ restMean m p k :=
  sum_nonneg fun i _ => pow_nonneg (inv_nonneg.2 (by linarith)) _

-- The partial sums of the survival weights are at most the candidate means.
private theorem sum_survival_le {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (T : ℕ) :
    ∀ k, ∑ t ∈ range T, survival m p k t ≤ restMean m p k := by
  induction T with
  | zero => intro k; simpa using restMean_nonneg hp1 k
  | succ T ih =>
    intro k
    rw [sum_range_succ', survival_zero]
    simp only [survival_succ]
    by_cases hk : k < m
    · simp only [hk, ↓reduceIte, sum_add_distrib, ← mul_sum]
      rw [restMean_rec hp1 hk]
      have h0 := ih 0
      have h1 := ih (k + 1)
      have hq : 0 ≤ 1 - p := by linarith
      nlinarith
    · simp only [hk, ↓reduceIte, sum_const_zero, add_zero]
      exact restMean_nonneg hp1 k

private theorem summable_survival {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) :
    Summable (survival m p k) :=
  summable_of_sum_range_le (survival_nonneg hp0 hp1.le k) fun T => sum_survival_le hp0 hp1 T k

-- The sum of the survival weights is the mean of the stay.
private theorem tsum_survival {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∑' t, survival m p 0 t = stayMean m p := by
  set L : ℕ → ℝ := fun k => ∑' t, survival m p k t with hL
  have hle : ∀ k, L k ≤ restMean m p k := fun k =>
    Real.tsum_le_of_sum_range_le (survival_nonneg hp0 hp1.le k) fun T =>
      sum_survival_le hp0 hp1 T k
  have hrec : ∀ k, k < m → L k = 1 + p * L 0 + (1 - p) * L (k + 1) := by
    intro k hk
    simp only [hL]
    rw [(summable_survival hp0 hp1 k).tsum_eq_zero_add, survival_zero]
    simp only [survival_succ, hk, ↓reduceIte]
    rw [((summable_survival hp0 hp1 0).mul_left p).tsum_add
      ((summable_survival hp0 hp1 (k + 1)).mul_left (1 - p)), tsum_mul_left, tsum_mul_left]
    ring
  have hm : L m = 0 := by
    simp only [hL]
    have : ∀ t, survival m p m t = 0 := by
      intro t
      rcases t with _ | t
      · simp [survival_zero]
      · simp [survival_succ]
    simp [this]
  -- The gaps to the candidate means.
  set D : ℕ → ℝ := fun k => restMean m p k - L k with hD
  have hDrec : ∀ k, k < m → D k = p * D 0 + (1 - p) * D (k + 1) := by
    intro k hk
    simp only [hD]
    rw [restMean_rec hp1 hk, hrec k hk]
    ring
  have hDm : D m = 0 := by simp [hD, hm, restMean_of_le p le_rfl]
  have hdown : ∀ i, i ≤ m → D (m - i) = p * D 0 * ∑ l ∈ range i, (1 - p) ^ l := by
    intro i
    induction i with
    | zero => intro _; simp [hDm]
    | succ i ih =>
      intro hi
      have hk : m - (i + 1) < m := by omega
      have hs : ∑ l ∈ range (i + 1), (1 - p) ^ l = 1 + (1 - p) * ∑ l ∈ range i, (1 - p) ^ l := by
        rw [sum_range_succ', mul_sum]
        simp only [pow_succ', pow_zero]
        ring
      rw [hDrec _ hk, show m - (i + 1) + 1 = m - i by omega, ih (by omega), hs]
      ring
  have h0 := hdown m le_rfl
  rw [Nat.sub_self] at h0
  have hgeom : p * ∑ l ∈ range m, (1 - p) ^ l = 1 - (1 - p) ^ m := by
    have h := geom_sum_mul (1 - p) m
    linarith
  have hq : 0 < (1 - p) ^ m := pow_pos (by linarith) m
  have hD0 : D 0 = 0 := by
    have : D 0 * (1 - p) ^ m = 0 := by
      have h1 : D 0 = D 0 * (1 - (1 - p) ^ m) := by rw [← hgeom]; linarith [h0]
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hq.ne'
  have : L 0 = restMean m p 0 := by
    have := hD0
    simp only [hD] at this
    linarith
  change L 0 = stayMean m p
  rw [this, restMean_zero]

/-! ### The process -/

-- Under the law of independent rewards, the weight of a set of reward lists is its probability.
private theorem measureReal_firsts [IsFiniteMeasure P] {X : ℕ → Ω → Bool}
    (hX : ∀ t, Measurable (X t)) {p : ℝ}
    {t : ℕ} (hlaw : ∀ g : Fin t → Bool,
      P.real {ω | ∀ s : Fin t, X s ω = g s} = ∏ s, if g s then p else 1 - p)
    (B : (Fin t → Bool) → Prop) [DecidablePred B] :
    P.real {ω | B fun s : Fin t => X s ω} =
      ∑ g : Fin t → Bool, if B g then ∏ s, coin p (g s) else 0 := by
  have hφ : Measurable fun ω (s : Fin t) => X s ω := Measurable.of_eval fun s => hX s
  have hset : {ω | B fun s : Fin t => X s ω} =
      (fun ω (s : Fin t) => X s ω) ⁻¹' ↑(univ.filter B) := by
    ext ω
    simp
  rw [hset, ← sum_measureReal_preimage_singleton _ fun g _ =>
    hφ (Set.toFinite {g}).measurableSet, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  split_ifs
  · have : (fun ω (s : Fin t) => X s ω) ⁻¹' {g} = {ω | ∀ s : Fin t, X s ω = g s} := by
      ext ω
      simp [funext_iff]
    rw [this, hlaw g]
    rfl
  · rfl

-- The event that the pull `t` of the stay happens.
private theorem alive_iff_extend (m : ℕ) (x : ℕ → Bool) (t : ℕ) :
    (∀ s ≤ t, failureRun x s < m) ↔ Alive m 0 (extend fun s : Fin t => x s) t := by
  rw [failureRun_eq]
  exact alive_congr fun r hr => by simp [extend, hr]

-- The event that the pull `t` of the stay happens and is a success.
private theorem alive_success_iff_extend (m : ℕ) (x : ℕ → Bool) (t : ℕ) :
    ((∀ s ≤ t, failureRun x s < m) ∧ x t = true) ↔
      (Alive m 0 (extend fun s : Fin (t + 1) => x s) t ∧
        (fun s : Fin (t + 1) => x s) (Fin.last t) = true) := by
  rw [failureRun_eq]
  exact and_congr (alive_congr fun r hr => by simp [extend, Nat.lt_succ_of_lt hr]) Iff.rfl

-- The weight of the lists along which the pull `t` happens and is a success.
private theorem sum_success (m : ℕ) (p : ℝ) (t : ℕ) :
    (∑ g : Fin (t + 1) → Bool, if Alive m 0 (extend g) t ∧ g (Fin.last t) = true then
      ∏ s, coin p (g s) else 0) = p * survival m p 0 t := by
  rw [← (Fin.snocEquiv fun _ : Fin (t + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  have hext : ∀ (b : Bool) (g : Fin t → Bool),
      Alive m 0 (extend (Fin.snoc g b : Fin (t + 1) → Bool)) t ↔ Alive m 0 (extend g) t := by
    intro b g
    refine alive_congr fun r hr => ?_
    have h1 : r < t + 1 := Nat.lt_succ_of_lt hr
    simp only [extend, h1, hr, ↓reduceDIte]
    exact Fin.snoc_castSucc (α := fun _ => Bool) b g ⟨r, hr⟩
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.prod_univ_castSucc, Fin.snoc_castSucc, hext,
    and_true, Bool.false_eq_true, and_false, ↓reduceIte, sum_const_zero, add_zero, survival,
    mul_sum, coin]
  refine sum_congr rfl fun g _ => ?_
  split_ifs <;> ring

-- The stay length as a sum of indicators.
omit [MeasurableSpace Ω] in
private theorem stayLength_eq (m : ℕ) (X : ℕ → Ω → Bool) (ω : Ω) :
    stayLength m (fun t => X t ω) =
      ∑' t, {ω | ∀ s ≤ t, failureRun (fun r => X r ω) s < m}.indicator 1 ω := by
  simp only [stayLength, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

omit [MeasurableSpace Ω] in
private theorem staySuccesses_eq (m : ℕ) (X : ℕ → Ω → Bool) (ω : Ω) :
    staySuccesses m (fun t => X t ω) =
      ∑' t, {ω | (∀ s ≤ t, failureRun (fun r => X r ω) s < m) ∧ X t ω = true}.indicator 1 ω := by
  simp only [staySuccesses, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

private theorem measurableSet_alive {X : ℕ → Ω → Bool} (hX : ∀ t, Measurable (X t)) (m t : ℕ) :
    MeasurableSet {ω | ∀ s ≤ t, failureRun (fun r => X r ω) s < m} := by
  have hφ : Measurable fun ω (s : Fin t) => X s ω := Measurable.of_eval fun s => hX s
  simp only [alive_iff_extend]
  exact hφ (Set.toFinite {g : Fin t → Bool | Alive m 0 (extend g) t}).measurableSet

private theorem measurableSet_alive_success {X : ℕ → Ω → Bool} (hX : ∀ t, Measurable (X t))
    (m t : ℕ) :
    MeasurableSet {ω | (∀ s ≤ t, failureRun (fun r => X r ω) s < m) ∧ X t ω = true} :=
  (measurableSet_alive hX m t).inter (hX t (measurableSet_singleton true))

private theorem measurable_stayLength {X : ℕ → Ω → Bool} (hX : ∀ t, Measurable (X t)) (m : ℕ) :
    Measurable fun ω => stayLength m (fun t => X t ω) := by
  simp only [stayLength_eq]
  exact Measurable.tsum fun t => measurable_one.indicator (measurableSet_alive hX m t)

private theorem measurable_staySuccesses {X : ℕ → Ω → Bool} (hX : ∀ t, Measurable (X t))
    (m : ℕ) : Measurable fun ω => staySuccesses m (fun t => X t ω) := by
  simp only [staySuccesses_eq]
  exact Measurable.tsum fun t =>
    measurable_one.indicator (measurableSet_alive_success hX m t)

-- The law of the first reward gives `0 ≤ p`.
private theorem nonneg_of_law {X : ℕ → Ω → Bool} {p : ℝ}
    (hlaw : ∀ (t : ℕ) (g : Fin t → Bool),
      P.real {ω | ∀ s : Fin t, X s ω = g s} = ∏ s, if g s then p else 1 - p) : 0 ≤ p := by
  have h := hlaw 1 fun _ => true
  simp only [Fin.prod_univ_one, ↓reduceIte] at h
  rw [← h]
  exact measureReal_nonneg

/-- **When the rewards of an arm are independent with success probability $p < 1$, the stay that
keeps pulling the arm until $m$ failures in a row is finite almost surely, has the mean length
$E_m(p) = \sum_{j=1}^{m} (1 - p)^{-j}$, which is $(1 - (1 - p)^m)/(p (1 - p)^m)$ for $p > 0$, and
brings on average $p E_m(p) = (1 - p)^{-m} - 1$ successes, for every natural number $m$.** Let $P$
be a measure on a measurable space $\Omega$ and let $X_0, X_1, \dots$ be measurable functions from
$\Omega$ to $\{0, 1\}$, the rewards of the successive pulls of an arm. Let $p < 1$ be a real number
and assume that for every natural number $t$ and all $g_0, \dots, g_{t-1} \in \{0, 1\}$,
$P(X_0 = g_0, \dots, X_{t-1} = g_{t-1}) = \prod_{s < t} c_s$, with $c_s = p$ if $g_s = 1$ and
$c_s = 1 - p$ if $g_s = 0$; for $t = 0$ this says $P(\Omega) = 1$. Let $m$ be a natural number, and
let $N$ and $S$, with values in $[0, \infty]$, be the length and the number of successes of the stay
that keeps pulling the arm until $m$ failures in a row, for the rewards $X_0, X_1, \dots$. Then:

1. $\int N \, dP = E_m(p)$;
2. $N < \infty$ $P$-almost surely;
3. $\int S \, dP = (1 - p)^{-m} - 1$;
4. $p E_m(p) = (1 - p)^{-m} - 1$;
5. if $p > 0$, then $E_m(p) = (1 - (1 - p)^m)/(p (1 - p)^m)$.

Source: derived here, except that for $m = 1$ the mean length in item 1 is the mean of the geometric
number of trials with exit probability $1 - p$, and that for every $m \ge 1$ the mean number of
successes in item 3 follows from that mean for $S + 1$, the number of blocks of pulls that end at a
success or at $m$ failures in a row, with exit probability $(1 - p)^m$: S. M. Reynolds, L. Käll, M.
E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using
dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration
modeling" (not read; unverified). Background: H. Robbins, *Some aspects of the sequential design of
experiments*, Bull. Amer. Math. Soc. 58 (1952), 527–535 (not read; unverified). -/
theorem stay_length_mean {X : ℕ → Ω → Bool} (hX : ∀ t, Measurable (X t)) {p : ℝ} (hp : p < 1)
    (hlaw : ∀ (t : ℕ) (g : Fin t → Bool),
      P.real {ω | ∀ s : Fin t, X s ω = g s} = ∏ s, if g s then p else 1 - p) (m : ℕ) :
    ∫⁻ ω, stayLength m (fun t => X t ω) ∂P = ENNReal.ofReal (stayMean m p) ∧
    (∀ᵐ ω ∂P, stayLength m (fun t => X t ω) < ∞) ∧
    ∫⁻ ω, staySuccesses m (fun t => X t ω) ∂P = ENNReal.ofReal ((1 - p)⁻¹ ^ m - 1) ∧
    p * stayMean m p = (1 - p)⁻¹ ^ m - 1 ∧
    (0 < p → stayMean m p = (1 - (1 - p) ^ m) / (p * (1 - p) ^ m)) := by
  have hp0 : 0 ≤ p := nonneg_of_law hlaw
  have : IsProbabilityMeasure P := by
    have h := hlaw 0 Fin.elim0
    simp only [IsEmpty.forall_iff, Set.ofPred_true, univ_eq_empty, prod_empty] at h
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 h⟩
  have hmul := mul_stayMean hp m
  have hA : ∀ t, P {ω | ∀ s ≤ t, failureRun (fun r => X r ω) s < m} =
      ENNReal.ofReal (survival m p 0 t) := by
    intro t
    rw [← ofReal_measureReal]
    congr 1
    simp only [alive_iff_extend]
    exact measureReal_firsts hX (hlaw t) fun g => Alive m 0 (extend g) t
  have hB : ∀ t, P {ω | (∀ s ≤ t, failureRun (fun r => X r ω) s < m) ∧ X t ω = true} =
      ENNReal.ofReal (p * survival m p 0 t) := by
    intro t
    rw [← ofReal_measureReal]
    congr 1
    simp only [alive_success_iff_extend]
    rw [measureReal_firsts hX (hlaw (t + 1))
      fun g => Alive m 0 (extend g) t ∧ g (Fin.last t) = true]
    exact sum_success m p t
  have hlen : ∫⁻ ω, stayLength m (fun t => X t ω) ∂P = ENNReal.ofReal (stayMean m p) := by
    simp only [stayLength_eq]
    rw [lintegral_tsum fun t =>
      (measurable_one.indicator (measurableSet_alive hX m t)).aemeasurable]
    simp only [lintegral_indicator_one (measurableSet_alive hX m _), hA]
    rw [← ENNReal.ofReal_tsum_of_nonneg (survival_nonneg hp0 hp.le 0)
      (summable_survival hp0 hp 0), tsum_survival hp0 hp]
  refine ⟨hlen, ae_lt_top (measurable_stayLength hX m) (by rw [hlen]; exact ENNReal.ofReal_ne_top),
    ?_, hmul, fun hpos => ?_⟩
  · simp only [staySuccesses_eq]
    rw [lintegral_tsum fun t =>
      (measurable_one.indicator (measurableSet_alive_success hX m t)).aemeasurable]
    simp only [lintegral_indicator_one (measurableSet_alive_success hX m _), hB]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg hp0 (survival_nonneg hp0 hp.le 0 t))
      ((summable_survival hp0 hp 0).mul_left p), tsum_mul_left, tsum_survival hp0 hp, hmul]
  · have hq : 0 < 1 - p := by linarith
    have hqm : 0 < (1 - p) ^ m := pow_pos hq m
    rw [eq_div_iff (mul_pos hpos hqm).ne', ← mul_assoc, mul_comm (stayMean m p) p, hmul, sub_mul,
      ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul]

/-! ### Algebra of the means -/

private theorem stayMean_zero (p : ℝ) : stayMean 0 p = 0 := by simp [stayMean]

private theorem stayMean_one (p : ℝ) : stayMean 1 p = (1 - p)⁻¹ := by simp [stayMean]

private theorem stayMean_succ (m : ℕ) (p : ℝ) :
    stayMean (m + 1) p = stayMean m p + (1 - p)⁻¹ ^ (m + 1) := by
  simp [stayMean, sum_range_succ]

private theorem stayMean_nonneg {p : ℝ} (hp : p < 1) (m : ℕ) : 0 ≤ stayMean m p :=
  sum_nonneg fun j _ => pow_nonneg (inv_nonneg.2 (by linarith)) _

private theorem stayMean_pos {p : ℝ} (hp : p < 1) {m : ℕ} (hm : 1 ≤ m) : 0 < stayMean m p := by
  have hr : 0 < (1 - p)⁻¹ := inv_pos.2 (by linarith)
  exact sum_pos (fun j _ => pow_pos hr _) (nonempty_range_iff.2 (by omega))

-- The success rate of a cycle as the mean of the success probabilities weighted by the stays.
private theorem cycleRate_eq {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, p i < 1) (m : ℕ) :
    cycleRate p m = (∑ i, p i * stayMean m (p i)) / ∑ i, stayMean m (p i) := by
  simp only [cycleRate, fun i => mul_stayMean (hp i) m]

/-- **When each arm $i$ of a finite set has independent rewards with success probability $p_i < 1$,
the first cycle that stays on each arm in turn until $m$ failures in a row has the mean length
$\sum_i E_m(p_i)$ and brings on average $\sum_i ((1 - p_i)^{-m} - 1)$ successes, and the ratio $R_m$
of these means, for $m \ge 1$ and at least one arm the success rate of the cycle, is
$\sum_i p_i E_m(p_i) / \sum_i E_m(p_i)$ with $E_m(p) = \sum_{j=1}^{m} (1 - p)^{-j}$, for every
natural number $m$.** Let $P$ be a measure on a measurable space $\Omega$. For each arm $i$ of a
finite set, let $X_{i,0}, X_{i,1}, \dots$ be measurable functions from $\Omega$ to $\{0, 1\}$, the
rewards of the successive pulls of arm $i$, let $p_i < 1$ be a real number, and assume that for
every natural number $t$ and all $g_0, \dots, g_{t-1} \in \{0, 1\}$,
$P(X_{i,0} = g_0, \dots, X_{i,t-1} = g_{t-1}) = \prod_{s < t} c_s$, with $c_s = p_i$ if $g_s = 1$
and $c_s = 1 - p_i$ if $g_s = 0$; nothing is assumed about the joint law of different arms. The
first cycle stays on each arm in turn until it has failed $m$ times in a row; the stay on arm $i$
uses the first rewards of arm $i$, so its length $N_i$ and its number of successes $S_i$ are those
of the stay for the rewards $X_{i,0}, X_{i,1}, \dots$. With
$R_m = \sum_i ((1 - p_i)^{-m} - 1) / \sum_i E_m(p_i)$, a quotient by $0$ being read as $0$:

1. $\int \sum_i N_i \, dP = \sum_i E_m(p_i)$;
2. $\int \sum_i S_i \, dP = \sum_i ((1 - p_i)^{-m} - 1)$;
3. $R_m = \sum_i p_i E_m(p_i) / \sum_i E_m(p_i)$.

Source: derived here, except that for $m = 1$ the mean length of each stay in item 1 is the mean of
the geometric number of trials with exit probability $1 - p_i$, and that for every $m \ge 1$ the
mean number of successes of each stay in item 2 follows from that mean for this number plus $1$, the
number of blocks of pulls that end at a success or at $m$ failures in a row, with exit probability
$(1 - p_i)^m$: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling" (not read; unverified). Background: H. Robbins,
*Some aspects of the sequential design of experiments*, Bull. Amer. Math. Soc. 58 (1952), 527–535
(not read; unverified). -/
theorem first_cycle {ι : Type*} [Fintype ι] {X : ι → ℕ → Ω → Bool}
    (hX : ∀ i t, Measurable (X i t)) {p : ι → ℝ} (hp : ∀ i, p i < 1)
    (hlaw : ∀ i (t : ℕ) (g : Fin t → Bool),
      P.real {ω | ∀ s : Fin t, X i s ω = g s} = ∏ s, if g s then p i else 1 - p i) (m : ℕ) :
    ∫⁻ ω, ∑ i, stayLength m (fun t => X i t ω) ∂P = ENNReal.ofReal (∑ i, stayMean m (p i)) ∧
    ∫⁻ ω, ∑ i, staySuccesses m (fun t => X i t ω) ∂P =
      ENNReal.ofReal (∑ i, ((1 - p i)⁻¹ ^ m - 1)) ∧
    cycleRate p m = (∑ i, p i * stayMean m (p i)) / ∑ i, stayMean m (p i) := by
  have h := fun i => stay_length_mean (hX i) (hp i) (hlaw i) m
  have hp0 : ∀ i, 0 ≤ p i := fun i => nonneg_of_law (hlaw i)
  refine ⟨?_, ?_, cycleRate_eq hp m⟩
  · rw [lintegral_finsetSum _ fun i _ => measurable_stayLength (hX i) m,
      ENNReal.ofReal_sum_of_nonneg fun i _ => stayMean_nonneg (hp i) m]
    exact sum_congr rfl fun i _ => (h i).1
  · rw [lintegral_finsetSum _ fun i _ => measurable_staySuccesses (hX i) m,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by
        rw [← mul_stayMean (hp i)]
        exact mul_nonneg (hp0 i) (stayMean_nonneg (hp i) m)]
    exact sum_congr rfl fun i _ => (h i).2.2.1

/-- **For real numbers $p_1 < 1$ and $0 \le p_2 < 1$ and every natural number $m$, the expressions
$E_m(p) = \sum_{j=1}^{m} (1 - p)^{-j}$, for $0 \le p < 1$ the mean lengths of the stays, satisfy
$E_m(p_1)/E_m(p_2) \ge ((1 - p_2)/(1 - p_1))^m/m$, with equality for $m = 1$, and the ratio
$E_m(p_1)/E_m(p_2)$ tends to infinity as $m \to \infty$ when $p_2 < p_1$.** Let $p_1 < 1$ and
$0 \le p_2 < 1$ be real numbers and let $E_m(p) = \sum_{j=1}^{m} (1 - p)^{-j}$, a quotient by $0$
being read as $0$. Then:

1. $((1 - p_2)/(1 - p_1))^m / m \le E_m(p_1)/E_m(p_2)$ for every natural number $m$;
2. $E_1(p_1)/E_1(p_2) = (1 - p_2)/(1 - p_1)$;
3. if $p_2 < p_1$, then $E_m(p_1)/E_m(p_2) \to \infty$ as $m \to \infty$.

Source: derived here. Background: H. Robbins, *Some aspects of the sequential design of
experiments*, Bull. Amer. Math. Soc. 58 (1952), 527–535 (not read; unverified). -/
theorem stay_ratio {p₁ p₂ : ℝ} (hp₁ : p₁ < 1) (hp₂ : 0 ≤ p₂) (hp₂' : p₂ < 1) :
    (∀ m : ℕ, ((1 - p₂) / (1 - p₁)) ^ m / m ≤ stayMean m p₁ / stayMean m p₂) ∧
    stayMean 1 p₁ / stayMean 1 p₂ = (1 - p₂) / (1 - p₁) ∧
    (p₂ < p₁ → Tendsto (fun m => stayMean m p₁ / stayMean m p₂) atTop atTop) := by
  have hq₁ : 0 < 1 - p₁ := by linarith
  have hq₂ : 0 < 1 - p₂ := by linarith
  have hbound : ∀ m : ℕ, ((1 - p₂) / (1 - p₁)) ^ m / m ≤ stayMean m p₁ / stayMean m p₂ := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [stayMean_zero]
    have hr₂ : 1 ≤ (1 - p₂)⁻¹ := one_le_inv₀ hq₂ |>.2 (by linarith)
    have h1 : (1 - p₁)⁻¹ ^ m ≤ stayMean m p₁ := by
      calc (1 - p₁)⁻¹ ^ m = (1 - p₁)⁻¹ ^ (m - 1 + 1) := by rw [Nat.sub_add_cancel hm]
        _ ≤ stayMean m p₁ := single_le_sum (f := fun j => (1 - p₁)⁻¹ ^ (j + 1))
          (fun j _ => pow_nonneg (inv_nonneg.2 hq₁.le) _) (mem_range.2 (Nat.sub_lt hm one_pos))
    have h2 : stayMean m p₂ ≤ m * (1 - p₂)⁻¹ ^ m := by
      calc stayMean m p₂ ≤ ∑ _j ∈ range m, (1 - p₂)⁻¹ ^ m :=
            sum_le_sum fun j hj => pow_le_pow_right₀ hr₂ (mem_range.1 hj)
        _ = m * (1 - p₂)⁻¹ ^ m := by simp
    have heq : ((1 - p₂) / (1 - p₁)) ^ m / m = (1 - p₁)⁻¹ ^ m / (m * (1 - p₂)⁻¹ ^ m) := by
      rw [div_pow, inv_pow, inv_pow]
      field_simp
    rw [heq]
    exact div_le_div₀ (stayMean_nonneg hp₁ m) h1 (stayMean_pos hp₂' hm) h2
  refine ⟨hbound, by rw [stayMean_one, stayMean_one, inv_div_inv], fun hlt => ?_⟩
  have ha : 1 < (1 - p₂) / (1 - p₁) := (one_lt_div hq₁).2 (by linarith)
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) / ((1 - p₂) / (1 - p₁)) ^ m) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 ha,
      ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact Set.mem_Ioi.2 (div_pos (Nat.cast_pos.2 hm) (pow_pos (by linarith) m))
  have hinv := hlim.inv_tendsto_nhdsGT_zero
  refine tendsto_atTop_mono (fun m => ?_) hinv
  simp only [Pi.inv_apply, inv_div]
  exact hbound m

/-- **For finitely many arms, at least one, with real numbers $p_i < 1$ and $m = 1$, the weights
$E_1(p_i)/\sum_j E_1(p_j)$ are $(1 - p_i)^{-1}/\sum_j (1 - p_j)^{-1}$, the expression $R_1$ is
$1 - K/\sum_i (1 - p_i)^{-1}$ for $K$ arms, one minus the harmonic mean of the $1 - p_i$, and it is
at least the mean of the $p_i$, with equality exactly when all the $p_i$ are equal.** Let $K \ge 1$
arms have real numbers $p_i < 1$, let $E_1(p) = (1 - p)^{-1}$ and let
$R_1 = \sum_i ((1 - p_i)^{-1} - 1) / \sum_i E_1(p_i)$. When $0 \le p_i < 1$, the weights are the
shares of the stays in the mean length of a cycle whose stays end at the first failure, and $R_1$ is
the ratio of its mean number of successes to its mean length. Then:

1. $E_1(p_i)/\sum_j E_1(p_j) = (1 - p_i)^{-1}/\sum_j (1 - p_j)^{-1}$ for every arm $i$;
2. $R_1 = 1 - K/\sum_i (1 - p_i)^{-1}$;
3. $\frac{1}{K} \sum_i p_i \le R_1$;
4. $\frac{1}{K} \sum_i p_i = R_1$ if and only if $p_i = p_j$ for all arms $i$ and $j$.

Source: derived here. Background for this rule with two arms: M. Zelen, *Play the winner rule and
the controlled clinical trial*, J. Amer. Statist. Assoc. 64 (1969), 131–146 (not read; unverified);
H. Robbins, *Some aspects of the sequential design of experiments*, Bull. Amer. Math. Soc. 58
(1952), 527–535 (not read; unverified). -/
theorem one_failure {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp1 : ∀ i, p i < 1) :
    (∀ i, stayMean 1 (p i) / ∑ j, stayMean 1 (p j) = (1 - p i)⁻¹ / ∑ j, (1 - p j)⁻¹) ∧
    cycleRate p 1 = 1 - Fintype.card ι / ∑ i, (1 - p i)⁻¹ ∧
    (∑ i, p i) / Fintype.card ι ≤ cycleRate p 1 ∧
    ((∑ i, p i) / Fintype.card ι = cycleRate p 1 ↔ ∀ i j, p i = p j) := by
  have hq : ∀ i, 0 < 1 - p i := fun i => by linarith [hp1 i]
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; exact_mod_cast Fintype.card_pos
  set S := ∑ i, (1 - p i)⁻¹ with hS
  have hSpos : 0 < S := sum_pos (fun i _ => inv_pos.2 (hq i)) univ_nonempty
  set Q := ∑ i, (1 - p i) with hQ
  have hQ' : Q = K - ∑ i, p i := by simp [hQ, hK, sum_sub_distrib]
  -- Lagrange's identity for the square roots of the failure probabilities and their inverses.
  have hfg : ∀ i, √(1 - p i) * √((1 - p i)⁻¹) = 1 := fun i => by
    rw [← Real.sqrt_mul (hq i).le, mul_inv_cancel₀ (hq i).ne', Real.sqrt_one]
  have hlag := MetaMathlibExt.Finset.sum_sum_mul_sub_mul_sq univ (fun i => √(1 - p i))
    (fun i => √((1 - p i)⁻¹))
  simp only [Real.sq_sqrt (hq _).le, Real.sq_sqrt (inv_nonneg.2 (hq _).le), hfg, sum_const,
    card_univ, nsmul_eq_mul, mul_one] at hlag
  have hnn : ∀ i j, 0 ≤ (√(1 - p i) * √((1 - p j)⁻¹) - √(1 - p j) * √((1 - p i)⁻¹)) ^ 2 :=
    fun i j => sq_nonneg _
  have hle : K ^ 2 ≤ Q * S := by
    have := sum_nonneg fun i (_ : i ∈ univ) => sum_nonneg fun j (_ : j ∈ univ) => hnn i j
    linarith
  have hrate : cycleRate p 1 = 1 - K / S := by
    simp only [cycleRate, stayMean_one, pow_one, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_one, ← hS, ← hK]
    field_simp
  -- The mean of the success probabilities against the rate.
  have hiff : ∀ c : ℝ, (∑ i, p i) / K ≤ 1 - K / S ∧
      ((∑ i, p i) / K = 1 - K / S ↔ K ^ 2 = Q * S) := by
    intro _
    have e1 : 1 - K / S - (∑ i, p i) / K = (Q * S - K ^ 2) / (K * S) := by
      rw [hQ']
      field_simp
      ring
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (Q * S - K ^ 2) / (K * S) := div_nonneg (by linarith) (by positivity)
      linarith
    · constructor
      · intro h
        have : (Q * S - K ^ 2) / (K * S) = 0 := by linarith
        rcases div_eq_zero_iff.1 this with h' | h'
        · linarith
        · exact absurd h' (by positivity)
      · intro h
        have : (Q * S - K ^ 2) / (K * S) = 0 := by rw [h]; simp
        linarith
  refine ⟨fun i => by simp only [stayMean_one, hS], hrate, ?_, ?_⟩
  · rw [hrate]
    exact (hiff 0).1
  · rw [hrate, (hiff 0).2]
    constructor
    · intro h i j
      have hz : ∑ i, ∑ j,
          (√(1 - p i) * √((1 - p j)⁻¹) - √(1 - p j) * √((1 - p i)⁻¹)) ^ 2 = 0 := by
        rw [hlag, h]
        ring
      have hij := (sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1
        ((sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => hnn i j).1 hz i
          (mem_univ i)) j (mem_univ j)
      -- Equal products of square roots force equal failure probabilities.
      have h1 : √(1 - p i) * √((1 - p j)⁻¹) = √(1 - p j) * √((1 - p i)⁻¹) := by
        have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hij
        linarith
      have h2 : (1 - p i) * (1 - p j)⁻¹ = (1 - p j) * (1 - p i)⁻¹ := by
        have := congrArg (· ^ 2) h1
        simp only [mul_pow, Real.sq_sqrt (hq _).le, Real.sq_sqrt (inv_nonneg.2 (hq _).le)]
          at this
        exact this
      have hi := (hq i).ne'
      have hj := (hq j).ne'
      field_simp at h2
      nlinarith [hq i, hq j]
    · intro h
      have hz : ∑ i, ∑ j,
          (√(1 - p i) * √((1 - p j)⁻¹) - √(1 - p j) * √((1 - p i)⁻¹)) ^ 2 = 0 :=
        sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [h i j]; ring
      linarith

/-- **For finitely many arms, at least one, with success probabilities $0 \le p_i < 1$, the success
rate $R_m$ of a cycle with stays until $m$ failures in a row does not decrease with $m$, is at most
$\max_i p_i$ for $m \ge 1$, with equality exactly when all the $p_i$ are equal, and tends to
$\max_i p_i$ as $m \to \infty$.** Let finitely many arms, at least one, have real numbers
$0 \le p_i < 1$, let $E_m(p) = \sum_{j=1}^{m} (1 - p)^{-j}$ and let
$R_m = \sum_i ((1 - p_i)^{-m} - 1) / \sum_i E_m(p_i)$ for every natural number $m$, a quotient by
$0$ being read as $0$, so that $R_0 = 0$. Then:

1. $R_m \le R_{m+1}$ for every natural number $m$;
2. for every $m \ge 1$, $R_m \le \max_i p_i$, with equality if and only if $p_i = p_j$ for all arms
   $i$ and $j$;
3. $R_m \to \max_i p_i$ as $m \to \infty$.

Source: derived here. Background: H. Robbins, *Some aspects of the sequential design of
experiments*, Bull. Amer. Math. Soc. 58 (1952), 527–535 (not read; unverified). -/
theorem cycle_rate_grows {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i < 1) :
    Monotone (cycleRate p) ∧
    (∀ m : ℕ, 1 ≤ m → cycleRate p m ≤ univ.sup' univ_nonempty p ∧
      (cycleRate p m = univ.sup' univ_nonempty p ↔ ∀ i j, p i = p j)) ∧
    Tendsto (cycleRate p) atTop (𝓝 (univ.sup' univ_nonempty p)) := by
  have hq : ∀ i, 0 < 1 - p i := fun i => by linarith [hp1 i]
  set M := univ.sup' univ_nonempty p with hM
  have hpM : ∀ i, p i ≤ M := fun i => le_sup' p (mem_univ i)
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup' univ_nonempty p
  rw [← hM] at hi₀
  have hB : ∀ m : ℕ, 1 ≤ m → 0 < ∑ i, stayMean m (p i) := fun m hm =>
    sum_pos (fun i _ => stayMean_pos (hp1 i) hm) univ_nonempty
  -- The rate is a mean of the success probabilities with positive weights.
  have hmax : ∀ m : ℕ, 1 ≤ m → cycleRate p m ≤ M ∧ (cycleRate p m = M ↔ ∀ i j, p i = p j) := by
    intro m hm
    rw [cycleRate_eq hp1 m]
    have hgap : M * ∑ i, stayMean m (p i) - ∑ i, p i * stayMean m (p i) =
        ∑ i, (M - p i) * stayMean m (p i) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hnn : ∀ i, 0 ≤ (M - p i) * stayMean m (p i) := fun i =>
      mul_nonneg (by linarith [hpM i]) (stayMean_nonneg (hp1 i) m)
    refine ⟨(div_le_iff₀ (hB m hm)).2 (by linarith [sum_nonneg fun i (_ : i ∈ univ) => hnn i]),
      ?_⟩
    rw [div_eq_iff (hB m hm).ne']
    constructor
    · intro h
      have hz : ∑ i, (M - p i) * stayMean m (p i) = 0 := by rw [← hgap, h]; ring
      have hall : ∀ i, p i = M := fun i => by
        have := (sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hz i (mem_univ i)
        rcases mul_eq_zero.1 this with h1 | h1
        · linarith
        · exact absurd h1 (stayMean_pos (hp1 i) hm).ne'
      exact fun i j => by rw [hall i, hall j]
    · intro h
      have hz : ∑ i, (M - p i) * stayMean m (p i) = 0 :=
        sum_eq_zero fun i _ => by rw [← h i₀ i, ← hi₀]; ring
      linarith
  refine ⟨monotone_nat_of_le_succ fun m => ?_, hmax, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [cycleRate_eq hp1, cycleRate_eq hp1]
      simp only [stayMean_zero, mul_zero, sum_const_zero, div_zero, zero_add]
      exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (hp0 i) (stayMean_nonneg (hp1 i) 1))
        (sum_nonneg fun i _ => stayMean_nonneg (hp1 i) 1)
    -- The weights of the next step lean towards the better arms.
    set E := fun i => stayMean m (p i) with hE
    set u := fun i => (1 - p i)⁻¹ ^ (m + 1) with hu
    have hcross : ∀ i j, p i ≤ p j → u i * E j ≤ u j * E i := by
      intro i j hij
      have hsplit : u j * E i - u i * E j = ∑ l ∈ range m, ((1 - p i)⁻¹ * (1 - p j)⁻¹) ^ (l + 1) *
          ((1 - p j)⁻¹ ^ (m - l) - (1 - p i)⁻¹ ^ (m - l)) := by
        simp only [hu, hE, stayMean, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun l hl => ?_
        have hl' : m + 1 = (l + 1) + (m - l) := by have := mem_range.1 hl; omega
        rw [hl', pow_add, pow_add, mul_pow]
        ring
      have hr : (1 - p i)⁻¹ ≤ (1 - p j)⁻¹ := inv_anti₀ (hq j) (by linarith)
      have : 0 ≤ u j * E i - u i * E j := by
        rw [hsplit]
        exact sum_nonneg fun l _ => mul_nonneg
          (pow_nonneg (mul_nonneg (inv_nonneg.2 (hq i).le) (inv_nonneg.2 (hq j).le)) _)
          (sub_nonneg.2 (pow_le_pow_left₀ (inv_nonneg.2 (hq i).le) hr _))
      linarith
    -- Chebyshev's sum inequality with the weights of the stays.
    have hEpos : ∀ i, 0 < E i := fun i => stayMean_pos (hp1 i) hm
    have hmono : MonovaryOn (fun i => u i / E i) p (univ : Finset ι) := by
      intro i _ j _ hij
      rw [div_le_div_iff₀ (hEpos i) (hEpos j)]
      exact hcross i j hij.le
    have hcheb := MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul hmono
      (fun i _ => (hEpos i).le)
    have hEu : ∀ i, E i * (u i / E i) = u i := fun i => mul_div_cancel₀ _ (hEpos i).ne'
    simp only [hEu] at hcheb
    have hineq : (∑ i, p i * E i) * ∑ j, u j ≤ (∑ i, p i * u i) * ∑ j, E j := by
      have e1 : ∑ i, E i * p i = ∑ i, p i * E i := sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, u i * p i = ∑ i, p i * u i := sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2] at hcheb
      linarith
    have hU : 0 ≤ ∑ j, u j := sum_nonneg fun j _ => pow_nonneg (inv_nonneg.2 (hq j).le) _
    rw [cycleRate_eq hp1, cycleRate_eq hp1]
    simp only [stayMean_succ, mul_add, sum_add_distrib]
    change (∑ i, p i * E i) / ∑ i, E i ≤ (∑ i, p i * E i + ∑ i, p i * u i) / (∑ i, E i + ∑ i, u i)
    rw [div_le_div_iff₀ (hB m hm) (by linarith [hB m hm])]
    nlinarith
  · -- The weights of the worse arms vanish against the weight of a best arm.
    have hlim : Tendsto (fun m => ∑ i, (M - p i) * (stayMean m (p i) / stayMean m (p i₀)))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _i : ι, (0 : ℝ) by simp]
      refine tendsto_finsetSum _ fun i _ => ?_
      rcases (hpM i).lt_or_eq with h | h
      · have hinf := ((stay_ratio (hp1 i₀) (hp0 i) (hp1 i)).2.2 (hi₀ ▸ h))
        have := (tendsto_const_nhds (x := M - p i)).mul hinf.inv_tendsto_atTop
        simp only [mul_zero] at this
        refine this.congr fun m => ?_
        simp only [Pi.inv_apply, inv_div]
      · simp only [h, sub_self, zero_mul, tendsto_const_nhds]
    have hgap : Tendsto (fun m => M - cycleRate p m) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards [eventually_ge_atTop 1] with m hm
        linarith [(hmax m hm).1]
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have hE0 := stayMean_pos (hp1 i₀) hm
        rw [cycleRate_eq hp1, sub_div' (hB m hm).ne']
        have hnum : M * ∑ i, stayMean m (p i) - ∑ i, p i * stayMean m (p i) =
            ∑ i, (M - p i) * stayMean m (p i) := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        rw [hnum]
        calc (∑ i, (M - p i) * stayMean m (p i)) / ∑ i, stayMean m (p i)
            ≤ (∑ i, (M - p i) * stayMean m (p i)) / stayMean m (p i₀) :=
              div_le_div_of_nonneg_left
                (sum_nonneg fun i _ => mul_nonneg (by linarith [hpM i])
                  (stayMean_nonneg (hp1 i) m)) hE0
                (single_le_sum (f := fun i => stayMean m (p i))
                  (fun i _ => stayMean_nonneg (hp1 i) m) (mem_univ i₀))
          _ = ∑ i, (M - p i) * (stayMean m (p i) / stayMean m (p i₀)) := by
              rw [Finset.sum_div]
              exact sum_congr rfl fun i _ => by ring
    have := (tendsto_const_nhds (x := M)).sub hgap
    simp only [sub_zero, sub_sub_cancel] at this
    exact this

end Cslib.MachineLearning.Bandit.KeepUntilFailures
