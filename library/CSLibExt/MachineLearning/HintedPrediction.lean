/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The exact value of a hint

A forecaster predicts binary outcomes with the absolute loss, against the better of the two constant
forecasts. Before each prediction it sees a hint that equals the coming outcome with probability $p
\ge 1/2$. What is the exact least worst-case regret, and does it stay bounded? It is at most $p(1 -
p)/(2p - 1)$ for every number of rounds when $p > 1/2$.

In each of the rounds $t = 0, \dots, T - 1$ the forecaster sees the earlier outcomes and a hint, and
predicts a real number $x$; the outcome $y_t \in \{0, 1\}$ then costs $|x - y_t|$. Only whether each
hint is right is random: the hint is $y_t$ with probability $p$ and $1 - y_t$ otherwise,
independently in each round, and the loss of a round is its expected loss over the hint. The outcome
sequence is fixed in advance. The regret is the total expected loss minus the smaller of the numbers
of ones and of zeros, the loss of the better constant forecast. Let $L_0(m) = 0$, $L_{k+1}(0) = 1 +
L_k(1)$ and $L_{k+1}(m + 1) = p L_k(m + 2) + (1 - p) L_k(m)$; for $0 \le p \le 1$, $L_k(m)$ stands
for the expected number of visits to $0$ at the times $0, \dots, k - 1$ of the walk on the distances
$0, 1, 2, \dots$ started at $m$ that goes from $0$ to $1$ and otherwise moves away from $0$ with
probability $p$ and towards $0$ with probability $1 - p$. Let $V_T = (1 - p) L_T(0)$.

* `Forecaster`: a deterministic forecaster, from the earlier outcomes and the hint to a prediction.
* `roundLoss`: the expected loss of a round.
* `regret`: the regret against the better of the two constant forecasts.
* `visits`: the numbers $L_k(m)$, by their recursion.
* `hintValue`: the value $V_T$.
* `lead`: the number of ones minus the number of zeros of a history.
* `hintForecaster`: the forecaster that follows the hint when the outcomes are tied, and otherwise
  predicts the leading outcome after a hint that agrees with it, and a number at a distance given by
  $L$ from the leading outcome after a hint that disagrees.
* `regret_hintForecaster`: for $0 \le p \le 1$ its predictions lie in $[0, 1]$, and its regret is
  $V_T$ on every one of the $2^T$ outcome sequences.
* `isLeast_guaranteedRegret`: for $1/2 \le p \le 1$ the least regret that a deterministic forecaster
  can guarantee is exactly $V_T$.
* `hintValue_facts`: for $1/2 < p \le 1$, $V_T \le p(1 - p)/(2p - 1)$ for every $T$; for
  $0 \le p \le 1$, $V_T$ does not decrease with $T$; for $p = 3/4$ the values $1/4$, $1/4$, $5/16$,
  $5/16$, $87/256$, $87/256$, $725/2048$ for $T = 1, \dots, 7$; for $p = 1/2$ the values $1/2$,
  $1/2$, $3/4$, $3/4$ for $T = 1, \dots, 4$; for $p = 1$ the value $0$.

**Reading.** A hint that is right more often than not keeps the regret bounded: with hints right
with probability $3/4$, the least guaranteed regret, which the equalizing forecaster has on every
sequence, never exceeds $3/8$, for every number of rounds. A hint that is right with probability
$1/2$ gives the values $1/2$, $1/2$, $3/4$, $3/4$ for one to four rounds.

## References

* T. M. Cover, *Behavior of sequential predictors of binary sequences*, Transactions of the 4th
  Prague Conference on Information Theory, Statistical Decision Functions, Random Processes, 1965.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.HintedPrediction

/-- **Deterministic forecaster with a hint.** A map that sends each $t \ge 0$, each list of the $t$
earlier outcomes in $\{0, 1\}$ and the current hint in $\{0, 1\}$ to the prediction of round $t$, a
real number.

Source: introduced here as notation. -/
abbrev Forecaster := (t : ℕ) → (Fin t → Bool) → Bool → ℝ

/-- **Expected absolute loss of a round with a hint.** For a real number $p$, predictions $x_1$ and
$x_0$ after the hints $1$ and $0$, and an outcome $y \in \{0, 1\}$, the number $p\,|x_y - y| + (1 -
p)\,|x_{1 - y} - y|$: for $0 \le p \le 1$, the expected loss when the hint is $y$ with probability
$p$ and $1 - y$ otherwise.

Source: introduced here as notation. -/
def roundLoss (p : ℝ) (q : Bool → ℝ) (y : Bool) : ℝ :=
  p * |q y - (y.toNat : ℝ)| + (1 - p) * |q (!y) - (y.toNat : ℝ)|

/-- **Regret against the better of the two constant forecasts, with hints.** For a real number $p$,
a forecaster and outcomes $y_0, \dots, y_{T-1} \in \{0, 1\}$, the sum over the rounds $t$ of the
numbers $p\,|x_{y_t} - y_t| + (1 - p)\,|x_{1 - y_t} - y_t|$, with $x_1$ and $x_0$ the predictions of
round $t$ after the hints $1$ and $0$ (for $0 \le p \le 1$, the expected absolute losses when the
hint of each round is right with probability $p$), minus the smaller of the number of ones and the
number of zeros among the outcomes.

Source: the regret against the two constant forecasts of T. M. Cover, *Behavior of sequential
predictors of binary sequences*, Transactions of the 4th Prague Conference on Information Theory,
Statistical Decision Functions, Random Processes, 1965; written here with hints. -/
noncomputable def regret (p : ℝ) {T : ℕ} (A : Forecaster) (y : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, roundLoss p (A t fun i : Fin t => y (Fin.castLE t.isLt.le i)) (y t) -
    min ((univ.filter fun t => y t = true).card : ℝ) ((univ.filter fun t => y t = false).card : ℝ)

/-- **Expected visits to $0$ of a walk pushed away from $0$.** For a real number $p$, the numbers
$L_k(m)$ for $k, m \ge 0$ given by $L_0(m) = 0$, $L_{k+1}(0) = 1 + L_k(1)$ and $L_{k+1}(m + 1) = p
L_k(m + 2) + (1 - p) L_k(m)$. For $0 \le p \le 1$, $L_k(m)$ stands for the expected number of visits
to $0$ at the times $0, \dots, k - 1$ of the walk on $0, 1, 2, \dots$ started at $m$ that goes from
$0$ to $1$ and otherwise moves away from $0$ with probability $p$ and towards $0$ with probability
$1 - p$; for other real $p$ only the recursion defines it.

Source: introduced here as notation. -/
def visits (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, 0 => 1 + visits p k 1
  | k + 1, m + 1 => p * visits p k (m + 2) + (1 - p) * visits p k m

/-- **The value of a hint.** For a real number $p$ and $T \ge 0$, $V_T = (1 - p) L_T(0)$, with
$L_0(m) = 0$, $L_{k+1}(0) = 1 + L_k(1)$ and $L_{k+1}(m + 1) = p L_k(m + 2) + (1 - p) L_k(m)$.

Source: introduced here as notation. -/
def hintValue (p : ℝ) (T : ℕ) : ℝ := (1 - p) * visits p T 0

/-- **Lead of a history.** For a list of $t$ outcomes in $\{0, 1\}$, the number of ones minus the
number of zeros.

Source: introduced here as notation. -/
def lead {t : ℕ} (h : Fin t → Bool) : ℤ := ∑ i, if h i then 1 else -1

/-- **The equalizing forecaster.** For a real number $p$ and a horizon $T$, the forecaster that in
round $t$, with $d$ the lead of the earlier outcomes, $k = T - 1 - t$ (read as $0$ for $t \ge T$)
and $c = (1 - p)(L_k(|d| - 1) - L_k(|d| + 1))$, predicts:

1. the hint, if $d = 0$;
2. $1$ after the hint $1$ and $1 - c$ after the hint $0$, if $d > 0$;
3. $c$ after the hint $1$ and $0$ after the hint $0$, if $d < 0$.

Here $L_0(m) = 0$, $L_{k+1}(0) = 1 + L_k(1)$ and $L_{k+1}(m + 1) = p L_k(m + 2) + (1 - p) L_k(m)$.

Source: introduced here as notation. -/
def hintForecaster (p : ℝ) (T : ℕ) : Forecaster := fun t h hint =>
  if lead h = 0 then (hint.toNat : ℝ)
  else if 0 < lead h then (if hint then 1 else 1 - (1 - p) *
    (visits p (T - 1 - t) ((lead h).natAbs - 1) - visits p (T - 1 - t) ((lead h).natAbs + 1)))
  else (if hint then (1 - p) *
    (visits p (T - 1 - t) ((lead h).natAbs - 1) - visits p (T - 1 - t) ((lead h).natAbs + 1))
    else 0)

-- The prediction with `k` rounds left after this one and lead `d`.
private def pred (p : ℝ) (k : ℕ) (d : ℤ) (hint : Bool) : ℝ :=
  if d = 0 then (hint.toNat : ℝ)
  else if 0 < d then (if hint then 1 else
    1 - (1 - p) * (visits p k (d.natAbs - 1) - visits p k (d.natAbs + 1)))
  else (if hint then (1 - p) * (visits p k (d.natAbs - 1) - visits p k (d.natAbs + 1)) else 0)

private theorem hintForecaster_eq (p : ℝ) (T t : ℕ) (h : Fin t → Bool) :
    hintForecaster p T t h = pred p (T - 1 - t) (lead h) := rfl

/-! ### The walk -/

private theorem visits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k m, 0 ≤ visits p k m := by
  intro k
  induction k with
  | zero => intro m; simp [visits]
  | succ k ih =>
    intro m
    cases m with
    | zero => simp only [visits]; linarith [ih 1]
    | succ m =>
      simp only [visits]
      have := ih (m + 2); have := ih m
      have : 0 ≤ 1 - p := by linarith
      positivity

-- The differences `visits k m - visits k (m + 2)` lie in `[0, 1/(1 - p)]`.
private theorem visits_diff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k m, 0 ≤ visits p k m - visits p k (m + 2) ∧
      (1 - p) * (visits p k m - visits p k (m + 2)) ≤ 1 := by
  have hq : 0 ≤ 1 - p := by linarith
  intro k
  induction k with
  | zero => intro m; simp [visits]
  | succ k ih =>
    intro m
    cases m with
    | zero =>
      have e : visits p (k + 1) 0 - visits p (k + 1) (0 + 2) =
          1 + p * (visits p k 1 - visits p k (1 + 2)) := by
        simp only [visits]; ring
      obtain ⟨h1, h2⟩ := ih 1
      rw [e]
      constructor
      · nlinarith
      · nlinarith
    | succ m =>
      have e : visits p (k + 1) (m + 1) - visits p (k + 1) (m + 1 + 2) =
          p * (visits p k (m + 2) - visits p k (m + 2 + 2)) +
            (1 - p) * (visits p k m - visits p k (m + 2)) := by
        simp only [visits]; ring
      obtain ⟨h1, h2⟩ := ih (m + 2)
      obtain ⟨h3, h4⟩ := ih m
      rw [e]
      constructor
      · positivity
      · nlinarith


/-! ### The regret as a recursion over the rounds -/

-- The forecaster after a first round with outcome `y0`.
private def after (A : Forecaster) (y0 : Bool) : Forecaster :=
  fun t h => A (t + 1) (Fin.cons (α := fun _ => Bool) y0 h)

-- The change of the lead in a round.
private def step (b : Bool) : ℤ := if b then 1 else -1

-- The expected losses of `k` rounds plus half the absolute final lead, from the lead `d`.
private noncomputable def cost (p : ℝ) : (k : ℕ) → Forecaster → ℤ → (Fin k → Bool) → ℝ
  | 0, _, d, _ => (d.natAbs : ℝ) / 2
  | k + 1, A, d, ys => roundLoss p (A 0 Fin.elim0) (ys 0) +
      cost p k (after A (ys 0)) (d + step (ys 0)) (Fin.tail ys)

private theorem lead_succ {k : ℕ} (ys : Fin (k + 1) → Bool) :
    lead ys = step (ys 0) + lead (Fin.tail ys) := by
  simp only [lead, Fin.sum_univ_succ, step]
  rfl

-- The predictions of a forecaster in a round, one for each hint.
private def play {T : ℕ} (A : Forecaster) (y : Fin T → Bool) (t : Fin T) : Bool → ℝ :=
  A t fun i : Fin t => y (Fin.castLE t.isLt.le i)

private theorem play_zero {k : ℕ} (A : Forecaster) (ys : Fin (k + 1) → Bool) :
    play A ys 0 = A 0 Fin.elim0 := by
  simp only [play]
  congr 1
  funext i
  exact i.elim0

private theorem play_succ {k : ℕ} (A : Forecaster) (ys : Fin (k + 1) → Bool) (t : Fin k) :
    play A ys t.succ = play (after A (ys 0)) (Fin.tail ys) t := by
  simp only [play, after]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    rfl
  · simp only [Fin.cons_succ, Fin.tail]
    rfl

private theorem cost_eq (p : ℝ) : ∀ (k : ℕ) (A : Forecaster) (d : ℤ) (ys : Fin k → Bool),
    cost p k A d ys = ∑ t, roundLoss p (play A ys t) (ys t) + ((d + lead ys).natAbs : ℝ) / 2 := by
  intro k
  induction k with
  | zero => intro A d ys; simp [cost, lead]
  | succ k ih =>
    intro A d ys
    rw [cost, ih, Fin.sum_univ_succ, play_zero, lead_succ]
    simp only [play_succ]
    rw [show d + (step (ys 0) + lead (Fin.tail ys)) = d + step (ys 0) + lead (Fin.tail ys) by ring]
    simp only [Fin.tail]
    ring

-- The smaller of the two counts.
private theorem min_counts {T : ℕ} (y : Fin T → Bool) :
    min ((univ.filter fun t => y t = true).card : ℝ) ((univ.filter fun t => y t = false).card : ℝ)
      = (T : ℝ) / 2 - ((lead y).natAbs : ℝ) / 2 := by
  set n1 := ((univ.filter fun t => y t = true).card : ℝ)
  set n0 := ((univ.filter fun t => y t = false).card : ℝ)
  have hsum : n1 + n0 = T := by
    simp only [n1, n0, Finset.natCast_card_filter, ← Finset.sum_add_distrib]
    rw [show (T : ℝ) = ∑ _t : Fin T, (1 : ℝ) by simp]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases y t <;> simp
  have hlead : ((lead y : ℤ) : ℝ) = n1 - n0 := by
    simp only [n1, n0, lead, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    cases y t <;> simp
  rw [Nat.cast_natAbs, Int.cast_abs, hlead]
  rcases le_total n1 n0 with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    linarith

private theorem regret_eq_cost (p : ℝ) {T : ℕ} (A : Forecaster) (y : Fin T → Bool) :
    regret p A y = cost p T A 0 y - T / 2 := by
  rw [regret, cost_eq, min_counts, zero_add]
  simp only [play]
  ring

/-! ### The value function -/

-- The value with `k` rounds left and lead `d`.
private noncomputable def W (p : ℝ) (k : ℕ) (d : ℤ) : ℝ :=
  k / 2 + (d.natAbs : ℝ) / 2 + (1 - p) * visits p k d.natAbs

private theorem abs_sub_one_add_abs (a : ℝ) : 1 ≤ |a - 1| + |a| := by
  have h := abs_sub a (a - 1)
  rw [show a - (a - 1) = 1 by ring, abs_one] at h
  linarith

private theorem natAbs_pos_add_one (m : ℕ) : ((m : ℤ) + 1 + 1).natAbs = m + 2 := by omega
private theorem natAbs_pos (m : ℕ) : ((m : ℤ) + 1).natAbs = m + 1 := by omega
private theorem natAbs_pos_sub_one (m : ℕ) : ((m : ℤ) + 1 + -1).natAbs = m := by omega
private theorem natAbs_neg_add_one (m : ℕ) : (-((m : ℤ) + 1) + 1).natAbs = m := by omega
private theorem natAbs_neg (m : ℕ) : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
private theorem natAbs_neg_sub_one (m : ℕ) : (-((m : ℤ) + 1) + -1).natAbs = m + 2 := by omega


-- The equalizing step: one round of the forecaster plus the value afterwards is the value.
private theorem step_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (d : ℤ) (y0 : Bool) :
    roundLoss p (pred p k d) y0 + W p k (d + step y0) = W p (k + 1) d := by
  have hq : 0 ≤ 1 - p := by linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · cases y0 <;> simp [roundLoss, pred, W, step, visits] <;> ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
      simp only [zero_add] at *
      obtain ⟨h1, h2⟩ := visits_diff hp0 hp1 k m
      have hd0 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hdpos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
      have hnat : ((m + 1 : ℕ) : ℤ).natAbs = m + 1 := by omega
      cases y0
      · have e1 : ((m + 1 : ℕ) : ℤ) + step false = (m : ℤ) := by simp [step]
        simp only [roundLoss, pred, hd0, hdpos, ↓reduceIte, hnat, Nat.add_sub_cancel,
          Bool.not_false, Bool.toNat_false, Nat.cast_zero, Bool.false_eq_true, W, e1,
          Int.natAbs_natCast, visits]
        rw [abs_of_nonneg (by nlinarith), show (1 : ℝ) - 0 = 1 by ring, abs_one]
        push_cast
        ring
      · have e1 : ((m + 1 : ℕ) : ℤ) + step true = ((m + 2 : ℕ) : ℤ) := by simp [step]; ring
        simp only [roundLoss, pred, hd0, hdpos, ↓reduceIte, hnat, Nat.add_sub_cancel,
          Bool.not_true, Bool.toNat_true, Nat.cast_one, Bool.false_eq_true, W, e1,
          Int.natAbs_natCast, visits]
        rw [show (1 : ℝ) - 1 = 0 by ring, abs_zero,
          show 1 - (1 - p) * (visits p k m - visits p k (m + 1 + 1)) - 1 =
            -((1 - p) * (visits p k m - visits p k (m + 2))) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
        push_cast
        ring
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · cases y0 <;> simp [roundLoss, pred, W, step, visits] <;> ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
      simp only [zero_add] at *
      obtain ⟨h1, h2⟩ := visits_diff hp0 hp1 k m
      have hd0 : -((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hdpos : ¬ (0 : ℤ) < -((m + 1 : ℕ) : ℤ) := by omega
      have hnat : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
      cases y0
      · have e1 : (-((m + 1 : ℕ) : ℤ) + step false).natAbs = m + 2 := by simp [step]; omega
        simp only [roundLoss, pred, hd0, hdpos, ↓reduceIte, hnat, Nat.add_sub_cancel,
          Bool.not_false, Bool.toNat_false, Nat.cast_zero, Bool.false_eq_true, W, e1, visits]
        rw [show (0 : ℝ) - 0 = 0 by ring, abs_zero, sub_zero, abs_of_nonneg (by positivity)]
        push_cast
        ring
      · have e1 : (-((m + 1 : ℕ) : ℤ) + step true).natAbs = m := by simp [step]
        simp only [roundLoss, pred, hd0, hdpos, ↓reduceIte, hnat, Nat.add_sub_cancel,
          Bool.not_true, Bool.toNat_true, Nat.cast_one, Bool.false_eq_true, W, e1, visits]
        rw [show (0 : ℝ) - 1 = -1 by ring, abs_neg, abs_one,
          abs_of_nonpos (show (1 - p) * (visits p k m - visits p k (m + 1 + 1)) - 1 ≤ 0 by
            linarith)]
        push_cast
        ring


-- The adversary's step: against every pair of predictions some outcome costs at least the value.
private theorem exists_step_ge {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (d : ℤ)
    (q : Bool → ℝ) : ∃ y0, W p (k + 1) d ≤ roundLoss p q y0 + W p k (d + step y0) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hpq : 1 - p ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have ha := abs_sub_one_add_abs (q true)
  have hb := abs_sub_one_add_abs (q false)
  have hl1 : roundLoss p q true = p * |q true - 1| + (1 - p) * |q false - 1| := by
    simp [roundLoss]
  have hl0 : roundLoss p q false = p * |q false| + (1 - p) * |q true| := by
    simp [roundLoss]
  have hA := abs_nonneg (q true)
  have hA1 := abs_nonneg (q true - 1)
  have hB := abs_nonneg (q false)
  have hB1 := abs_nonneg (q false - 1)
  by_contra hcon
  push Not at hcon
  have ht := hcon true
  have hf := hcon false
  rw [hl1] at ht
  rw [hl0] at hf
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [W, step, ↓reduceIte, Bool.false_eq_true] at ht hf
      norm_num [visits] at ht hf
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
      simp only [zero_add] at *
      have e1 : (((m + 1 : ℕ) : ℤ) + step true).natAbs = m + 2 := by simp [step]; omega
      have e0 : (((m + 1 : ℕ) : ℤ) + step false).natAbs = m := by simp [step]
      have hnat : ((m + 1 : ℕ) : ℤ).natAbs = m + 1 := by omega
      simp only [W, e1, e0, hnat, visits] at ht hf
      push_cast at ht hf
      have key : 0 ≤ p * p - (1 - p) * (1 - p) := by nlinarith
      have h1 := mul_lt_mul_of_pos_left ht hp0
      have h2 := mul_le_mul_of_nonneg_left hf.le hq
      have f1 := mul_nonneg key hA1
      have f2 := mul_le_mul_of_nonneg_left ha (mul_nonneg hq hq)
      have f3 := mul_le_mul_of_nonneg_left hb (mul_nonneg hp0.le hq)
      linarith
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [W, step, ↓reduceIte, Bool.false_eq_true] at ht hf
      norm_num [visits] at ht hf
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
      simp only [zero_add] at *
      have e1 : (-((m + 1 : ℕ) : ℤ) + step true).natAbs = m := by simp [step]
      have e0 : (-((m + 1 : ℕ) : ℤ) + step false).natAbs = m + 2 := by simp [step]; omega
      have hnat : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
      simp only [W, e1, e0, hnat, visits] at ht hf
      push_cast at ht hf
      have key : 0 ≤ p * p - (1 - p) * (1 - p) := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left ht.le hq
      have h2 := mul_lt_mul_of_pos_left hf hp0
      have f1 := mul_nonneg key hB
      have f2 := mul_le_mul_of_nonneg_left hb (mul_nonneg hq hq)
      have f3 := mul_le_mul_of_nonneg_left ha (mul_nonneg hp0.le hq)
      linarith


/-! ### The value -/

-- The equalizing forecaster from the lead `d₀`, with `k` rounds.
private def fromLead (p : ℝ) (k : ℕ) (d₀ : ℤ) : Forecaster :=
  fun t h => pred p (k - 1 - t) (d₀ + lead h)

private theorem fromLead_zero (p : ℝ) (k : ℕ) (d₀ : ℤ) :
    fromLead p (k + 1) d₀ 0 Fin.elim0 = pred p k d₀ := by
  simp [fromLead, lead]

private theorem after_fromLead (p : ℝ) (k : ℕ) (d₀ : ℤ) (y0 : Bool) :
    after (fromLead p (k + 1) d₀) y0 = fromLead p k (d₀ + step y0) := by
  funext t h
  simp only [after, fromLead]
  have hl : lead (Fin.cons (α := fun _ => Bool) y0 h) = step y0 + lead h := by
    rw [lead_succ]
    rfl
  rw [hl, show k + 1 - 1 - (t + 1) = k - 1 - t by omega,
    show d₀ + (step y0 + lead h) = d₀ + step y0 + lead h by ring]

private theorem cost_fromLead {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) (d₀ : ℤ) (ys : Fin k → Bool), cost p k (fromLead p k d₀) d₀ ys = W p k d₀ := by
  intro k
  induction k with
  | zero => intro d₀ ys; simp [cost, W, visits]
  | succ k ih =>
    intro d₀ ys
    rw [cost, fromLead_zero, after_fromLead, ih, step_eq hp0 hp1]

private theorem exists_cost_ge {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) (A : Forecaster) (d : ℤ), ∃ ys : Fin k → Bool, W p k d ≤ cost p k A d ys := by
  intro k
  induction k with
  | zero => intro A d; exact ⟨Fin.elim0, by simp [cost, W, visits]⟩
  | succ k ih =>
    intro A d
    obtain ⟨y0, hy0⟩ := exists_step_ge hp hp1 k d (A 0 Fin.elim0)
    obtain ⟨ys, hys⟩ := ih (after A y0) (d + step y0)
    refine ⟨Fin.cons y0 ys, ?_⟩
    rw [cost]
    simp only [Fin.cons_zero, Fin.tail_cons]
    linarith

-- The predictions of the equalizing forecaster lie in `[0, 1]`.
private theorem pred_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (d : ℤ) (hint : Bool) :
    pred p k d hint ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hd : d = 0
  · cases hint <;> simp [pred, hd]
  · have hn : d.natAbs + 1 = d.natAbs - 1 + 2 := by omega
    obtain ⟨h1, h2⟩ := visits_diff hp0 hp1 k (d.natAbs - 1)
    rw [← hn] at h1 h2
    have hq : 0 ≤ 1 - p := by linarith
    have hc : 0 ≤ (1 - p) * (visits p k (d.natAbs - 1) - visits p k (d.natAbs + 1)) :=
      mul_nonneg hq h1
    by_cases hpos : 0 < d
    · cases hint <;> simp only [pred, hd, hpos, ↓reduceIte, Set.mem_Icc, Bool.false_eq_true] <;>
        constructor <;> linarith
    · cases hint <;> simp only [pred, hd, hpos, ↓reduceIte, Set.mem_Icc, Bool.false_eq_true] <;>
        constructor <;> linarith

/-- **For $0 \le p \le 1$ the equalizing forecaster predicts in $[0, 1]$ and has regret $V_T$ on
every outcome sequence.** Let $0 \le p \le 1$ and $T \ge 0$, let each hint be right with probability
$p$, independently, and let $V_T = (1 - p) L_T(0)$, with $L_0(m) = 0$, $L_{k+1}(0) = 1 + L_k(1)$ and
$L_{k+1}(m + 1) = p L_k(m + 2) + (1 - p) L_k(m)$. In round $t$, with $d$ the lead of the earlier
outcomes and $k = T - 1 - t$, the forecaster follows the hint if $d = 0$; otherwise it predicts the
leading outcome after a hint that agrees with it, and after a hint that disagrees the number at
distance $c = (1 - p)(L_k(|d| - 1) - L_k(|d| + 1))$ from the leading outcome. Its predictions lie in
$[0, 1]$, and its regret against the better of the two constant forecasts is $V_T$ on every sequence
of $T$ outcomes.

Source: for $p = 1/2$, in substance the equalizing forecaster of T. M. Cover, *Behavior of
sequential predictors of binary sequences*, Transactions of the 4th Prague Conference on Information
Theory, Statistical Decision Functions, Random Processes, 1965, whose regret is the same on every
outcome sequence. Derived here: this forecaster for every $p$, with its proof. -/
theorem regret_hintForecaster {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) :
    (∀ t (h : Fin t → Bool) (hint : Bool), hintForecaster p T t h hint ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ y : Fin T → Bool, regret p (hintForecaster p T) y = hintValue p T := by
  refine ⟨fun t h hint => by rw [hintForecaster_eq]; exact pred_mem hp0 hp1 _ _ _, fun y => ?_⟩
  have h : hintForecaster p T = fromLead p T 0 := by
    funext t h
    rw [hintForecaster_eq]
    simp [fromLead]
  rw [regret_eq_cost, h, cost_fromLead hp0 hp1, W, hintValue]
  simp

/-- **For $1/2 \le p \le 1$ the least regret that a deterministic forecaster can guarantee with
hints right with probability $p$ is $V_T$.** Let $1/2 \le p \le 1$ and $T \ge 0$, let each hint be
right with probability $p$, independently, and let $V_T = (1 - p) L_T(0)$, with $L_0(m) = 0$,
$L_{k+1}(0) = 1 + L_k(1)$ and $L_{k+1}(m + 1) = p L_k(m + 2) + (1 - p) L_k(m)$. The least real $c$
such that some deterministic forecaster, with real predictions, has regret at most $c$ against the
better of the two constant forecasts on every sequence of $T$ outcomes is $V_T$.

Source: derived here; for $p = 1/2$, in substance the value of T. M. Cover, *Behavior of sequential
predictors of binary sequences*, Transactions of the 4th Prague Conference on Information Theory,
Statistical Decision Functions, Random Processes, 1965. -/
theorem isLeast_guaranteedRegret {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (T : ℕ) :
    IsLeast {c : ℝ | ∃ A : Forecaster, ∀ y : Fin T → Bool, regret p A y ≤ c} (hintValue p T) := by
  have hp0 : 0 ≤ p := by linarith
  refine ⟨⟨hintForecaster p T, fun y => ((regret_hintForecaster hp0 hp1 T).2 y).le⟩, ?_⟩
  rintro c ⟨A, hA⟩
  obtain ⟨ys, hys⟩ := exists_cost_ge hp hp1 T A 0
  have h := hA ys
  rw [regret_eq_cost] at h
  have hW : W p T 0 = T / 2 + hintValue p T := by simp [W, hintValue]
  linarith

-- The number of visits is at most `((1 - p)/p)^m · p/(2p - 1)`.
private theorem visits_le {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∀ k m, visits p k m ≤ ((1 - p) / p) ^ m * (p / (2 * p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 - p := by linarith
  have h2 : 0 < 2 * p - 1 := by linarith
  have hc : 0 ≤ p / (2 * p - 1) := by positivity
  have hp' : p ≠ 0 := hp0.ne'
  have h2' : 2 * p - 1 ≠ 0 := h2.ne'
  intro k
  induction k with
  | zero => intro m; simp only [visits]; positivity
  | succ k ih =>
    intro m
    cases m with
    | zero =>
      simp only [visits, pow_zero, one_mul]
      have := ih 1
      have e : 1 + (1 - p) / p * (p / (2 * p - 1)) = p / (2 * p - 1) := by
        rw [div_mul_div_comm, mul_comm (1 - p) p, mul_div_mul_left _ _ hp', eq_div_iff h2',
          add_mul, div_mul_cancel₀ _ h2']
        ring
      rw [pow_one] at this
      linarith
    | succ m =>
      simp only [visits]
      have h1 := mul_le_mul_of_nonneg_left (ih (m + 2)) hp0.le
      have h3 := mul_le_mul_of_nonneg_left (ih m) hq
      have e : p * (((1 - p) / p) ^ (m + 2) * (p / (2 * p - 1))) +
          (1 - p) * (((1 - p) / p) ^ m * (p / (2 * p - 1))) =
          ((1 - p) / p) ^ (m + 1) * (p / (2 * p - 1)) := by
        have hr : p * ((1 - p) / p) = 1 - p := mul_div_cancel₀ _ hp'
        rw [pow_succ, pow_succ]
        linear_combination (((1 - p) / p) ^ m * ((1 - p) / p) * (p / (2 * p - 1)) -
          ((1 - p) / p) ^ m * (p / (2 * p - 1))) * hr
      linarith

private theorem visits_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k m, visits p k m ≤ visits p (k + 1) m := by
  have hq : 0 ≤ 1 - p := by linarith
  intro k
  induction k with
  | zero => intro m; simpa [visits] using visits_nonneg hp0 hp1 1 m
  | succ k ih =>
    intro m
    cases m with
    | zero =>
      have := ih 1
      simp only [visits] at this ⊢
      linarith
    | succ m =>
      have h1 := mul_le_mul_of_nonneg_left (ih (m + 2)) hp0
      have h2 := mul_le_mul_of_nonneg_left (ih m) hq
      simp only [visits] at h1 h2 ⊢
      linarith

/-- **The value of a hint is bounded for $p > 1/2$, does not decrease with the horizon, and has
exact values.** Let $V_T = (1 - p) L_T(0)$, with $L_0(m) = 0$, $L_{k+1}(0) = 1 + L_k(1)$ and
$L_{k+1}(m + 1) = p L_k(m + 2) + (1 - p) L_k(m)$. Then:

1. for $1/2 < p \le 1$ and every $T \ge 0$, $V_T \le p(1 - p)/(2p - 1)$;
2. for $0 \le p \le 1$ and every $T \ge 0$, $V_T \le V_{T+1}$;
3. for $p = 3/4$, $V_1, \dots, V_7$ are $1/4$, $1/4$, $5/16$, $5/16$, $87/256$, $87/256$,
   $725/2048$;
4. for $p = 1/2$, $V_1, \dots, V_4$ are $1/2$, $1/2$, $3/4$, $3/4$;
5. for $p = 1$, $V_T = 0$ for every $T$.

Source: for $p = 1/2$, item 4 is, in substance, a case of the value of T. M. Cover, *Behavior of
sequential predictors of binary sequences*, Transactions of the 4th Prague Conference on Information
Theory, Statistical Decision Functions, Random Processes, 1965. Derived here: items 1, 2, 3 and 5,
and item 4 in this form, with their proofs. -/
theorem hintValue_facts :
    (∀ p : ℝ, 1 / 2 < p → p ≤ 1 → ∀ T, hintValue p T ≤ p * (1 - p) / (2 * p - 1)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ T, hintValue p T ≤ hintValue p (T + 1)) ∧
    (hintValue (3 / 4) 1 = 1 / 4 ∧ hintValue (3 / 4) 2 = 1 / 4 ∧ hintValue (3 / 4) 3 = 5 / 16 ∧
      hintValue (3 / 4) 4 = 5 / 16 ∧ hintValue (3 / 4) 5 = 87 / 256 ∧
      hintValue (3 / 4) 6 = 87 / 256 ∧ hintValue (3 / 4) 7 = 725 / 2048) ∧
    (hintValue (1 / 2) 1 = 1 / 2 ∧ hintValue (1 / 2) 2 = 1 / 2 ∧ hintValue (1 / 2) 3 = 3 / 4 ∧
      hintValue (1 / 2) 4 = 3 / 4) ∧
    ∀ T, hintValue 1 T = 0 := by
  refine ⟨fun p hp hp1 T => ?_, fun p hp0 hp1 T => ?_, ?_, ?_, fun T => by simp [hintValue]⟩
  · have h := visits_le hp hp1 T 0
    have hq : 0 ≤ 1 - p := by linarith
    have := mul_le_mul_of_nonneg_left h hq
    simp only [pow_zero, one_mul] at this
    rw [hintValue]
    calc (1 - p) * visits p T 0 ≤ (1 - p) * (p / (2 * p - 1)) := this
      _ = p * (1 - p) / (2 * p - 1) := by ring
  · exact mul_le_mul_of_nonneg_left (visits_mono hp0 hp1 T 0) (by linarith)
  · norm_num [hintValue, visits]
  · norm_num [hintValue, visits]

end Cslib.MachineLearning.HintedPrediction
