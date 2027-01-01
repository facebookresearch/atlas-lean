/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

/-!
# Optimal stopping of draws without replacement: Shepp's urn

An urn holds $m \ge 0$ balls worth $-1$ and $p \ge 0$ balls worth $+1$. The player draws the balls
one at a time without replacement, each ball left being equally likely to be drawn, may stop before
any draw, and keeps the sum of the balls drawn; the game ends when the urn is empty. Time is
discrete: one draw per step. How much is the game worth, over all stopping rules that depend on the
draws so far?

Let $V(0, p) = p$, $V(m, 0) = 0$ for $m \ge 1$ and, for $m, p \ge 1$, $V(m, p) = \max(0, C(m, p))$
with $C(m, p) = p(1 + V(m, p - 1))/(m + p) + m(-1 + V(m - 1, p))/(m + p)$.

* `urnValue`, `ruleGain`, `drawWhilePositive`: the value $V$, the expected gain of a stopping rule
  that depends on the draws so far, and the rule that draws while the value of the urn left is
  positive.
* `urnValue_zero_left`, `urnValue_zero_right`, `urnValue_succ_succ`: $V(0, p) = p$, $V(m, 0) = 0$
  and the recursion over the common denominator $m + p + 2$.
* `ruleGain_never`: for all $m, p \ge 0$, the rule that never stops gains $p - m$.
* `ruleGain_le_urnValue`: from every history and every urn of $m$ minus and $p$ plus balls left,
  every stopping rule that depends on the draws so far gains at most $V(m, p)$ in expectation.
* `ruleGain_drawWhilePositive`: from the full urn, the rule that draws while the value of the urn
  left is positive has the expected gain $V(m, p)$.
* `urnValue_bounds`: for all $m, p \ge 0$, $\max(0, p - m) \le V(m, p) \le p$, and $V$ does not
  decrease when a ball worth $+1$ is added and does not increase when a ball worth $-1$ is added.

**Reading.** For all $m, p \ge 0$, the largest expected gain over stopping rules is
$V(m, p) \ge \max(0, p - m)$: at least the sum $p - m$ of the urn, and never negative. The urn of
$3$ balls worth $-1$ and $2$ worth $+1$ sums to $-1$, yet $V(3, 2) = 1/5$, and even the urn of $6$
against $4$ is worth $V(6, 4) = 1/15$ (tests).

## References

* L. A. Shepp, *Explicit solutions to some problems of optimal stopping*, Annals of Mathematical
  Statistics 40 (1969).
-/

@[expose] public section

namespace MathlibExt.Probability.OptimalStopping.SheppUrn

/-- **The value $V(m, p)$ of an urn of $m$ balls worth $-1$ and $p$ worth $+1$.** For natural
numbers $m$ and $p$, $V(0, p) = p$, $V(m, 0) = 0$ for $m \ge 1$, and, for $m, p \ge 1$,
$V(m, p) = \max(0, C(m, p))$ with
$C(m, p) = p(1 + V(m, p - 1))/(m + p) + m(-1 + V(m - 1, p))/(m + p)$.

Source: the recursion of L. A. Shepp, *Explicit solutions to some problems of optimal stopping*,
Annals of Mathematical Statistics 40 (1969); written here as notation. -/
noncomputable def urnValue : ℕ → ℕ → ℝ
  | 0, p => p
  | _ + 1, 0 => 0
  | m + 1, p + 1 => max 0 (((p + 1 : ℝ) / (m + p + 2)) * (1 + urnValue (m + 1) p) +
      ((m + 1 : ℝ) / (m + p + 2)) * (-1 + urnValue m (p + 1)))

/-- **The expected gain of a stopping rule that depends on the draws so far.** A stopping rule is a
function of the history, the list of the values of the balls drawn so far, the last one first, with
true for a ball worth $+1$; it returns true to stop. With $m$ balls worth $-1$ and $p$ worth $+1$
left and the history $h$, the gain is $0$ if the rule stops at $h$ or the urn is empty; otherwise
the next ball is worth $+1$ with probability $p/(m + p)$ and $-1$ with probability $m/(m + p)$, the
gain is its value plus the gain from the urn left and the history extended by that ball, and the
expected gain is the average of these two gains with these probabilities.

Source: introduced here as notation, for the stopping problem of L. A. Shepp, *Explicit solutions to
some problems of optimal stopping*, Annals of Mathematical Statistics 40 (1969). -/
noncomputable def ruleGain (rule : List Bool → Bool) : ℕ → ℕ → List Bool → ℝ
  | 0, 0, _ => 0
  | 0, p + 1, h => if rule h then 0 else 1 + ruleGain rule 0 p (true :: h)
  | m + 1, 0, h => if rule h then 0 else -1 + ruleGain rule m 0 (false :: h)
  | m + 1, p + 1, h => if rule h then 0 else
      ((p + 1 : ℝ) / (m + p + 2)) * (1 + ruleGain rule (m + 1) p (true :: h)) +
        ((m + 1 : ℝ) / (m + p + 2)) * (-1 + ruleGain rule m (p + 1) (false :: h))

/-- **The rule that draws while the value of the urn left is positive.** For an urn that starts with
$m$ balls worth $-1$ and $p$ worth $+1$, the rule stops at the history $h$ exactly when
$V(m - k, p - j) \le 0$, where $k$ and $j$ are the numbers of balls worth $-1$ and $+1$ in $h$. The
history is assumed to come from the urn, with $k \le m$ and $j \le p$; for other histories the
subtractions of natural numbers are truncated at $0$.

Source: the rule of L. A. Shepp, *Explicit solutions to some problems of optimal stopping*, Annals
of Mathematical Statistics 40 (1969); written here as notation. -/
noncomputable def drawWhilePositive (m p : ℕ) (h : List Bool) : Bool :=
  decide (urnValue (m - h.count false) (p - h.count true) ≤ 0)

/-! ### Equations of the value -/

/-- **An urn of $p$ balls worth $+1$ and none worth $-1$ has the value $p$.** For every natural
number $p$, $V(0, p) = p$.

Source: derived here, for the recursion of L. A. Shepp, *Explicit solutions to some problems of
optimal stopping*, Annals of Mathematical Statistics 40 (1969). -/
theorem urnValue_zero_left (p : ℕ) : urnValue 0 p = p := by
  simp [urnValue]

/-- **An urn of $m$ balls worth $-1$ and none worth $+1$ has the value $0$.** For every natural
number $m$, $V(m, 0) = 0$.

Source: derived here, for the recursion of L. A. Shepp, *Explicit solutions to some problems of
optimal stopping*, Annals of Mathematical Statistics 40 (1969). -/
theorem urnValue_zero_right (m : ℕ) : urnValue m 0 = 0 := by
  cases m <;> simp [urnValue]

/-- **The recursion of the value with $m + 1$ balls worth $-1$ and $p + 1$ worth $+1$, over the
common denominator $m + p + 2$.** For all natural numbers $m$ and $p$,
$V(m + 1, p + 1) = \max(0, N/(m + p + 2))$ with
$N = (p + 1)(1 + V(m + 1, p)) + (m + 1)(-1 + V(m, p + 1))$.

Source: derived here, for the recursion of L. A. Shepp, *Explicit solutions to some problems of
optimal stopping*, Annals of Mathematical Statistics 40 (1969). -/
theorem urnValue_succ_succ (m p : ℕ) :
    urnValue (m + 1) (p + 1) = max 0 ((((p : ℝ) + 1) * (1 + urnValue (m + 1) p) +
      ((m : ℝ) + 1) * (-1 + urnValue m (p + 1))) / ((m : ℝ) + p + 2)) := by
  rw [urnValue, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]

-- The value is nonnegative.
private theorem urnValue_nonneg (m p : ℕ) : 0 ≤ urnValue m p := by
  cases m with
  | zero => rw [urnValue_zero_left]; positivity
  | succ m =>
    cases p with
    | zero => rw [urnValue_zero_right]
    | succ p => rw [urnValue_succ_succ]; exact le_max_left _ _

-- The value is at most the number of plus balls.
private theorem urnValue_le (m p : ℕ) : urnValue m p ≤ p := by
  match m, p with
  | 0, p => rw [urnValue_zero_left]
  | m + 1, 0 => rw [urnValue_zero_right]; simp
  | m + 1, p + 1 =>
    have h1 := urnValue_le (m + 1) p
    have h2 := urnValue_le m (p + 1)
    rw [urnValue_succ_succ]
    push_cast at h2 ⊢
    refine max_le (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp : (0 : ℝ) ≤ p := p.cast_nonneg
    nlinarith
termination_by m + p

/-! ### Gains of rules -/

/-- **The rule that never stops gains the sum $p - m$ of an urn of $m$ balls worth $-1$ and $p$
worth $+1$.** For all natural numbers $m$ and $p$ and every history $h$, the expected gain of the
rule that never stops, from $m$ balls worth $-1$ and $p$ worth $+1$ left and the history $h$, is
$p - m$.

Source: derived here. -/
theorem ruleGain_never (m p : ℕ) (h : List Bool) :
    ruleGain (fun _ => false) m p h = (p : ℝ) - m := by
  match m, p with
  | 0, 0 => simp [ruleGain]
  | 0, p + 1 =>
    rw [ruleGain]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ruleGain_never 0 p]
    push_cast
    ring
  | m + 1, 0 =>
    rw [ruleGain]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ruleGain_never m 0]
    push_cast
    ring
  | m + 1, p + 1 =>
    rw [ruleGain]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ruleGain_never (m + 1) p, ruleGain_never m (p + 1)]
    have hD : (m : ℝ) + p + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
termination_by m + p

/-- **Every stopping rule that depends on the draws so far gains at most $V(m, p)$ in expectation
from an urn of $m$ balls worth $-1$ and $p$ worth $+1$, from every history.** Let a stopping rule be
a function of the history, the list of the values of the balls drawn so far; let $m$ and $p$ be
natural numbers and $h$ a history. Then the expected gain of the rule from $m$ balls worth $-1$ and
$p$ worth $+1$ left and the history $h$ is at most $V(m, p)$.

Source: L. A. Shepp, *Explicit solutions to some problems of optimal stopping*, Annals of
Mathematical Statistics 40 (1969). Derived here: the statement for rules that depend on the draws so
far, with its proof. -/
theorem ruleGain_le_urnValue (rule : List Bool → Bool) (m p : ℕ) (h : List Bool) :
    ruleGain rule m p h ≤ urnValue m p := by
  match m, p with
  | 0, 0 => simp [ruleGain, urnValue_zero_left]
  | 0, p + 1 =>
    rw [ruleGain, urnValue_zero_left]
    split_ifs
    · positivity
    · have := ruleGain_le_urnValue rule 0 p (true :: h)
      rw [urnValue_zero_left] at this
      push_cast
      linarith
  | m + 1, 0 =>
    rw [ruleGain, urnValue_zero_right]
    split_ifs
    · exact le_rfl
    · have := ruleGain_le_urnValue rule m 0 (false :: h)
      rw [urnValue_zero_right] at this
      linarith
  | m + 1, p + 1 =>
    rw [ruleGain, urnValue_succ_succ]
    split_ifs
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have h1 := ruleGain_le_urnValue rule (m + 1) p (true :: h)
      have h2 := ruleGain_le_urnValue rule m (p + 1) (false :: h)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have hp : (0 : ℝ) ≤ p := p.cast_nonneg
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
termination_by m + p

-- From a history drawn from the urn, the rule that draws while the value is positive gains the
-- value of the urn left.
private theorem ruleGain_drawWhilePositive_aux (m₀ p₀ m p : ℕ) (h : List Bool)
    (hm : h.count false + m = m₀) (hp : h.count true + p = p₀) :
    ruleGain (drawWhilePositive m₀ p₀) m p h = urnValue m p := by
  have hrule : drawWhilePositive m₀ p₀ h = decide (urnValue m p ≤ 0) := by
    rw [drawWhilePositive, show m₀ - h.count false = m by omega,
      show p₀ - h.count true = p by omega]
  match m, p with
  | 0, 0 => simp [ruleGain, urnValue_zero_left]
  | 0, p + 1 =>
    rw [ruleGain, hrule, urnValue_zero_left]
    have hpos : ¬ (((p + 1 : ℕ) : ℝ) ≤ 0) := by push_cast; linarith [(p.cast_nonneg : (0 : ℝ) ≤ p)]
    simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [ruleGain_drawWhilePositive_aux m₀ p₀ 0 p (true :: h) (by simp; omega)
      (by simp; omega), urnValue_zero_left]
    push_cast
    ring
  | m + 1, 0 =>
    rw [ruleGain, hrule, urnValue_zero_right]
    simp
  | m + 1, p + 1 =>
    rw [ruleGain, hrule]
    by_cases hv : urnValue (m + 1) (p + 1) ≤ 0
    · simp only [hv, decide_true, ↓reduceIte]
      exact le_antisymm (urnValue_nonneg _ _) hv
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ruleGain_drawWhilePositive_aux m₀ p₀ (m + 1) p (true :: h)
          (by simp; omega) (by simp; omega),
        ruleGain_drawWhilePositive_aux m₀ p₀ m (p + 1) (false :: h)
          (by simp; omega) (by simp; omega)]
      rw [urnValue_succ_succ] at hv ⊢
      push Not at hv
      have hX := (lt_max_iff.1 hv).resolve_left (lt_irrefl 0)
      rw [max_eq_right hX.le, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
termination_by m + p

/-- **From the full urn of $m$ balls worth $-1$ and $p$ worth $+1$, the rule that draws while the
value of the urn left is positive has the expected gain $V(m, p)$.** Let $m$ and $p$ be natural
numbers. Then the expected gain, from $m$ balls worth $-1$ and $p$ worth $+1$ and the empty history,
of the rule that stops exactly when the value of the urn left is at most $0$, is $V(m, p)$.

Source: L. A. Shepp, *Explicit solutions to some problems of optimal stopping*, Annals of
Mathematical Statistics 40 (1969). Derived here: the statement in this form, with its proof. -/
theorem ruleGain_drawWhilePositive (m p : ℕ) :
    ruleGain (drawWhilePositive m p) m p [] = urnValue m p :=
  ruleGain_drawWhilePositive_aux m p m p [] (by simp) (by simp)

/-! ### Comparisons of urns -/

-- The value is at least the sum of the urn, gained by never stopping.
private theorem sub_le_urnValue (m p : ℕ) : (p : ℝ) - m ≤ urnValue m p :=
  (ruleGain_never m p []).symm.le.trans (ruleGain_le_urnValue _ m p [])

-- One step of the swap bound, for real values of the urns left.
private theorem swap_step {a b X V Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : X ≤ V + 2)
    (h2 : V ≤ Y + 2) :
    max 0 (((b + 1 + 1) * (1 + V) + (a + 1) * (-1 + X)) / (a + (b + 1) + 2)) ≤
      max 0 (((b + 1) * (1 + Y) + (a + 1 + 1) * (-1 + V)) / (a + 1 + b + 2)) + 2 := by
  have hD : 0 < a + b + 3 := by linarith
  rw [show a + (b + 1) + 2 = a + b + 3 by ring, show a + 1 + b + 2 = a + b + 3 by ring]
  refine max_le (by positivity) (le_trans ?_ (add_le_add_left (le_max_right _ _) 2))
  rw [div_add' _ _ _ hD.ne', div_le_div_iff_of_pos_right hD]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ a + 1),
    mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ b + 1)]

-- Replacing a minus ball by a plus ball raises the value by at most `2`.
private theorem urnValue_swap (m p : ℕ) : urnValue m (p + 1) ≤ urnValue (m + 1) p + 2 := by
  match m, p with
  | 0, p =>
    rw [urnValue_zero_left]
    have := sub_le_urnValue 1 p
    push_cast at this ⊢
    linarith
  | m + 1, 0 =>
    rw [urnValue_zero_right]
    have := urnValue_le (m + 1) 1
    push_cast at this
    linarith
  | a + 1, b + 1 =>
    have h1 := urnValue_swap a (b + 1)
    have h2 := urnValue_swap (a + 1) b
    rw [urnValue_succ_succ a (b + 1), urnValue_succ_succ (a + 1) b]
    push_cast
    exact swap_step a.cast_nonneg b.cast_nonneg h1 h2
termination_by m + p

-- One step of the monotonicity in the plus balls, for real values of the urns left.
private theorem monoPlus_step {a b A' A X' X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : A' ≤ A)
    (hX : X' ≤ X) (hs : X' ≤ A' + 2) :
    max 0 (((b + 1) * (1 + A') + (a + 1) * (-1 + X')) / (a + b + 2)) ≤
      max 0 (((b + 1 + 1) * (1 + A) + (a + 1) * (-1 + X)) / (a + (b + 1) + 2)) := by
  refine max_le_max le_rfl ?_
  have hn : 0 < a + b + 2 := by linarith
  rw [show a + (b + 1) + 2 = a + b + 3 by ring, div_le_div_iff₀ hn (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ b + 2),
    mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ a + 1),
    mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ a + 1)]

-- A plus ball more does not lower the value.
private theorem urnValue_mono_plus (m p : ℕ) : urnValue m p ≤ urnValue m (p + 1) := by
  match m, p with
  | 0, p =>
    rw [urnValue_zero_left, urnValue_zero_left]
    push_cast
    linarith
  | m + 1, 0 =>
    rw [urnValue_zero_right]
    exact urnValue_nonneg _ _
  | a + 1, b + 1 =>
    have hA := urnValue_mono_plus (a + 1) b
    have hX := urnValue_mono_plus a (b + 1)
    have hs := urnValue_swap a b
    rw [urnValue_succ_succ a b, urnValue_succ_succ a (b + 1)]
    push_cast
    exact monoPlus_step a.cast_nonneg b.cast_nonneg hA hX hs
termination_by m + p

-- One step of the monotonicity in the minus balls, for real values of the urns left.
private theorem monoMinus_step {a b Y A V X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hY : Y ≤ A)
    (hV : V ≤ X) (hs : X ≤ A + 2) :
    max 0 (((b + 1) * (1 + Y) + (a + 1 + 1) * (-1 + V)) / (a + 1 + b + 2)) ≤
      max 0 (((b + 1) * (1 + A) + (a + 1) * (-1 + X)) / (a + b + 2)) := by
  refine max_le_max le_rfl ?_
  have hn : 0 < a + b + 2 := by linarith
  rw [show a + 1 + b + 2 = a + b + 3 by ring, div_le_div_iff₀ (by linarith) hn]
  nlinarith [mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ b + 1),
    mul_le_mul_of_nonneg_left hV (by linarith : (0 : ℝ) ≤ a + 2),
    mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ b + 1)]

-- A minus ball more does not raise the value.
private theorem urnValue_mono_minus (m p : ℕ) : urnValue (m + 1) p ≤ urnValue m p := by
  match m, p with
  | m, 0 =>
    rw [urnValue_zero_right, urnValue_zero_right]
  | 0, p + 1 =>
    rw [urnValue_zero_left]
    exact urnValue_le 1 (p + 1)
  | a + 1, b + 1 =>
    have hY := urnValue_mono_minus (a + 1) b
    have hV := urnValue_mono_minus a (b + 1)
    have hs := urnValue_swap a b
    rw [urnValue_succ_succ a b, urnValue_succ_succ (a + 1) b]
    push_cast
    exact monoMinus_step a.cast_nonneg b.cast_nonneg hY hV hs
termination_by m + p

/-- **For all $m, p \ge 0$, the value of an urn of $m$ balls worth $-1$ and $p$ worth $+1$ lies
between $\max(0, p - m)$ and $p$, does not decrease when a ball worth $+1$ is added and does not
increase when a ball worth $-1$ is added.** Let $m$ and $p$ be natural numbers. Then

1. $\max(0, p - m) \le V(m, p)$;
2. $V(m, p) \le p$;
3. $V(m, p) \le V(m, p + 1)$;
4. $V(m + 1, p) \le V(m, p)$.

Source: derived here, for the stopping problem of L. A. Shepp, *Explicit solutions to some problems
of optimal stopping*, Annals of Mathematical Statistics 40 (1969). -/
theorem urnValue_bounds (m p : ℕ) :
    max 0 ((p : ℝ) - m) ≤ urnValue m p ∧ urnValue m p ≤ p ∧
      urnValue m p ≤ urnValue m (p + 1) ∧ urnValue (m + 1) p ≤ urnValue m p :=
  ⟨max_le (urnValue_nonneg m p) (sub_le_urnValue m p), urnValue_le m p, urnValue_mono_plus m p,
    urnValue_mono_minus m p⟩

end MathlibExt.Probability.OptimalStopping.SheppUrn
