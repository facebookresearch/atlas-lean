/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.ValueOfInformation
public import MathlibExt.Probability.Distributions.PolyaUrn
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Value of trials before a choice

Before choosing between a new treatment and one of known worth $v$, a real number, one can run $m$
trials of the new treatment. What are the trials worth, and when are they worth nothing?

**Setting.** The trials are draws from a Pólya urn started with $a$ blue balls (successes) and $b$
white balls (failures), with $a+b \ge 1$: each draw puts the ball back together with a new ball of
the same colour. Write $P_m(k)$ for the probability that the urn holds $a + k$ blue balls after $m$
draws, that is, of $k$ successes in $m$ trials. For $P_m(k) > 0$, the probability of blue on the
next draw given $k$ successes is $(a + k)/(a + b + m)$. The new treatment is worth $1$ on a blue
draw and $0$ on a white one, the known treatment is worth $v$, and the value of the trials is the
expected worth of the best choice after them minus that of the best choice without them.

* `trialValue`: the value of $m$ trials, as the value of information of a finite decision problem
  (`MathlibExt.Probability.Decision.ValueOfInformation.evii`).
* `trialValue_eq`: for $a + b \ge 1$ it equals
  $\sum_{k=0}^{m} P_m(k) \max(v, \tfrac{a + k}{a + b + m}) - \max(v, \tfrac{a}{a + b})$.
* `trialValue_monotone`: for $a + b \ge 1$ it does not decrease with $m$.
* `trialValue_eq_zero_iff`: for $a, b \ge 1$ it is $0$ exactly when
  $v \ge \tfrac{a + m}{a + b + m}$ or $v \le \tfrac{a}{a + b + m}$.
* `trialValue_one_one`: for $a = b = 1$ it equals
  $\frac{1}{m + 1} \sum_{j=1}^{m+1} \max(v, \tfrac{j}{m + 2}) - \max(v, \tfrac12)$.
* `trialValue_three_quarters`: for $a = b = 1$ and $v = 3/4$ it is $0$, $0$, $1/80$, $1/56$ and
  $1/56$ for $m = 1, 2, 3, 5, 6$.

**Reading.** With $a = b = 1$ and $v = 3/4$, one or two trials are worth nothing: after two
successes the next draw is blue with probability $3/4$, no more than the known treatment gives.
Three trials are worth $1/80$. So the value is not concave in $m$, and it can stay the same when a
trial is added, from $m = 5$ to $m = 6$.

## References

* H. Raiffa and R. Schlaifer, *Applied Statistical Decision Theory* (1961), ch. 4, §5.
* D. Blackwell, *Equivalent comparisons of experiments*, Annals of Mathematical Statistics 24
  (1953), 265–272.
-/

@[expose] public section

namespace MathlibExt.Probability.Decision.ValueOfTrials

open Finset ProbabilityTheory MathlibExt.Probability.Decision.ValueOfInformation

/-- **Value of $m$ trials before choosing between a new treatment and a known one.** It is the
expected value of imperfect information of a finite decision problem, with unnormalized weights:
the expected worth of the best choice after an observation minus that of the best choice without
it. Here the observation is a number of successes $k \in \{0, \dots, m\}$, the state is the
outcome of the next draw, and the weights are
$$w(\text{success}, k) = P_m(k)\,\frac{a + k}{a + b + m}, \qquad
w(\text{failure}, k) = P_m(k)\,\frac{b + m - k}{a + b + m},$$ where, for $a + b \ge 1$, $P_m(k)$ is
the probability that a Pólya urn started with $a$ blue and $b$ white balls holds $a + k$ blue balls
after $m$ draws, each draw putting the ball back together with a new ball of the same colour. For
$a = b = 0$ the same formulas are used with division by zero read as $0$, without a probability
interpretation. The new treatment is worth $1$ on a success and $0$ on a failure; the known one is
worth $v$.

Source: in substance, the value of sample information of H. Raiffa and R. Schlaifer, *Applied
Statistical Decision Theory* (1961), ch. 4, §5; written here for trials drawn from a Pólya urn. -/
noncomputable def trialValue (a b m : ℕ) (v : ℝ) : ℝ :=
  evii Finset.univ Finset.univ_nonempty
    (fun (ω : Bool) (k : Fin (m + 1)) => polyaUrnReal a b m (a + k) *
      (if ω then ((a : ℝ) + (k : ℕ)) else ((b : ℝ) + m - (k : ℕ))) / (a + b + m))
    (fun (c ω : Bool) => if c then (if ω then 1 else 0) else v)

/-! ### Sums over the urn -/

-- The urn law vanishes below the initial number of blue balls.
private theorem polyaUrnReal_eq_zero_of_lt_left {a b t K : ℕ} (h : K < a) :
    polyaUrnReal a b t K = 0 := by
  by_contra hne
  have := (polyaUrnReal_nonneg_and_support a b t K).2 hne
  omega

-- A sum over the support `a, …, a + m` of the urn law.
private theorem sum_range_eq_sum_shift {a : ℕ} (m : ℕ) (F : ℕ → ℝ) (hF : ∀ K < a, F K = 0) :
    ∑ K ∈ range (a + m + 1), F K = ∑ k ∈ range (m + 1), F (a + k) := by
  rw [show a + m + 1 = a + (m + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun K hK => hF K (Finset.mem_range.1 hK)), zero_add]

private theorem sum_shift_polyaUrnReal {a b : ℕ} (hab : 0 < a + b) (m : ℕ) :
    ∑ k ∈ range (m + 1), polyaUrnReal a b m (a + k) = 1 := by
  rw [← sum_range_eq_sum_shift m (fun K => polyaUrnReal a b m K)
    (fun K hK => polyaUrnReal_eq_zero_of_lt_left hK)]
  exact sum_polyaUrnReal hab m

private theorem sum_shift_mul_polyaUrnReal {a b : ℕ} (hab : 0 < a + b) (m : ℕ) :
    ∑ k ∈ range (m + 1), ((a : ℝ) + k) * polyaUrnReal a b m (a + k) =
      a * (a + b + m) / (a + b) := by
  have h := sum_mul_polyaUrnReal hab m
  rw [sum_range_eq_sum_shift m (fun K => (K : ℝ) * polyaUrnReal a b m K)
    (fun K hK => by simp [polyaUrnReal_eq_zero_of_lt_left hK])] at h
  push_cast at h
  exact h

/-! ### The weights of the decision problem -/

-- The weighted utility of a choice for `k` successes.
private theorem sum_weight_mul {a b m : ℕ} (hab : 0 < a + b) (v : ℝ) (k : Fin (m + 1))
    (c : Bool) :
    ∑ ω : Bool, polyaUrnReal a b m (a + k) *
        (if ω then ((a : ℝ) + (k : ℕ)) else ((b : ℝ) + m - (k : ℕ))) / (a + b + m) *
        (if c then (if ω then 1 else 0) else v) =
      if c then polyaUrnReal a b m (a + k) * (((a : ℝ) + (k : ℕ)) / (a + b + m))
      else polyaUrnReal a b m (a + k) * v := by
  have hN : (0 : ℝ) < a + b + m := by
    have : (0 : ℝ) < a + b := by exact_mod_cast hab
    positivity
  cases c
  · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    field_simp
    ring
  · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
      add_zero]
    ring

-- The total weight of `k` successes.
private theorem sum_weight {a b m : ℕ} (hab : 0 < a + b) (k : Fin (m + 1)) :
    ∑ ω : Bool, polyaUrnReal a b m (a + k) *
        (if ω then ((a : ℝ) + (k : ℕ)) else ((b : ℝ) + m - (k : ℕ))) / (a + b + m) =
      polyaUrnReal a b m (a + k) := by
  have hN : (0 : ℝ) < a + b + m := by
    have : (0 : ℝ) < a + b := by exact_mod_cast hab
    positivity
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

private theorem sup'_univ_bool (g : Bool → ℝ) :
    (Finset.univ : Finset Bool).sup' Finset.univ_nonempty g = max (g true) (g false) := by
  refine le_antisymm (Finset.sup'_le _ _ fun c _ => ?_)
    (max_le (Finset.le_sup' g (Finset.mem_univ _)) (Finset.le_sup' g (Finset.mem_univ _)))
  cases c
  · exact le_max_right _ _
  · exact le_max_left _ _

/-! ### The value -/

/-- **For $a + b \ge 1$, the value of $m$ trials is
$\sum_{k=0}^{m} P_m(k) \max(v, \frac{a + k}{a + b + m}) - \max(v, \frac{a}{a + b})$.** Here
$P_m(k)$ is the probability that a Pólya urn started with $a$ blue and $b$ white balls holds $a + k$
blue balls after $m$ draws, each draw putting the ball back together with a new ball of the same
colour, and the value is that of $m$ trials before choosing between a treatment worth $1$ on a blue
draw and $0$ on a white one and a treatment worth $v$.

Source: derived here. -/
theorem trialValue_eq {a b : ℕ} (hab : 0 < a + b) (m : ℕ) (v : ℝ) :
    trialValue a b m v = ∑ k ∈ range (m + 1),
      polyaUrnReal a b m (a + k) * max v ((a + k) / (a + b + m)) - max v (a / (a + b)) := by
  have hab' : (0 : ℝ) < a + b := by exact_mod_cast hab
  have hP : ∀ k : ℕ, 0 ≤ polyaUrnReal a b m (a + k) := fun k => polyaUrnReal_nonneg _ _ _ _
  unfold trialValue evii informedValue
  have hc : ∀ c : Bool, commitValue
      (fun (ω : Bool) (k : Fin (m + 1)) => polyaUrnReal a b m (a + k) *
        (if ω then ((a : ℝ) + (k : ℕ)) else ((b : ℝ) + m - (k : ℕ))) / (a + b + m))
      (fun (c ω : Bool) => if c then (if ω then 1 else 0) else v) c =
      ∑ k : Fin (m + 1), if c then polyaUrnReal a b m (a + k) * (((a : ℝ) + (k : ℕ)) / (a + b + m))
        else polyaUrnReal a b m (a + k) * v := by
    intro c
    unfold commitValue
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => sum_weight_mul hab v k c
  simp only [hc, sum_weight_mul hab, sup'_univ_bool, ↓reduceIte, Bool.false_eq_true]
  rw [Fin.sum_univ_eq_sum_range (fun k => max (polyaUrnReal a b m (a + k) *
      (((a : ℝ) + k) / (a + b + m))) (polyaUrnReal a b m (a + k) * v)) (m + 1),
    Fin.sum_univ_eq_sum_range (fun k => polyaUrnReal a b m (a + k) *
      (((a : ℝ) + k) / (a + b + m))) (m + 1),
    Fin.sum_univ_eq_sum_range (fun k => polyaUrnReal a b m (a + k) * v) (m + 1)]
  rw [← Finset.sum_mul, sum_shift_polyaUrnReal hab, one_mul]
  have hmean : ∑ k ∈ range (m + 1), polyaUrnReal a b m (a + k) * (((a : ℝ) + k) / (a + b + m)) =
      a / (a + b) := by
    have hN : (0 : ℝ) < a + b + m := by positivity
    have h := sum_shift_mul_polyaUrnReal hab m
    have e : ∀ k ∈ range (m + 1), polyaUrnReal a b m (a + k) * (((a : ℝ) + k) / (a + b + m)) =
        (((a : ℝ) + k) * polyaUrnReal a b m (a + k)) / (a + b + m) := fun k _ => by ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, h]
    field_simp
  rw [hmean, max_comm (a / (a + b) : ℝ) v]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_max_of_nonneg _ _ (hP k), max_comm]

/-! ### One more trial -/

-- The function `x ↦ max v x` is convex.
private theorem max_mix_le (v : ℝ) {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    max v ((1 - q) * x + q * y) ≤ (1 - q) * max v x + q * max v y := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left v x) (sub_nonneg.2 hq1)
  have h2 := mul_le_mul_of_nonneg_left (le_max_left v y) hq0
  have h3 := mul_le_mul_of_nonneg_left (le_max_right v x) (sub_nonneg.2 hq1)
  have h4 := mul_le_mul_of_nonneg_left (le_max_right v y) hq0
  refine max_le ?_ ?_ <;> nlinarith

-- The informed value after `t` trials.
private noncomputable def informed (a b t : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ range (t + 1), polyaUrnReal a b t (a + k) * max v ((a + k) / (a + b + t))

-- One step of the urn, split by the outcome of the last trial.
private theorem informed_succ_eq {a b : ℕ} (hab : 0 < a + b) (t : ℕ) (v : ℝ) :
    informed a b (t + 1) v = ∑ k ∈ range (t + 1), polyaUrnReal a b t (a + k) *
      ((1 - ((a : ℝ) + k) / (a + b + t)) * max v (((a : ℝ) + k) / (a + b + t + 1)) +
        ((a : ℝ) + k) / (a + b + t) * max v (((a : ℝ) + k + 1) / (a + b + t + 1))) := by
  have hN : (0 : ℝ) < a + b + t := by
    have : (0 : ℝ) < a + b := by exact_mod_cast hab
    positivity
  unfold informed
  have hterm : ∀ k ∈ range (t + 1 + 1), polyaUrnReal a b (t + 1) (a + k) *
      max v (((a : ℝ) + k) / (a + b + (t + 1 : ℕ))) =
      polyaUrnReal a b t (a + k) * (1 - ((a : ℝ) + k) / (a + b + t)) *
          max v (((a : ℝ) + k) / (a + b + t + 1)) +
        (if k = 0 then 0 else polyaUrnReal a b t (a + k - 1) * (((a : ℝ) + k - 1) / (a + b + t))) *
          max v (((a : ℝ) + k) / (a + b + t + 1)) := by
    intro k _
    rw [polyaUrnReal_succ, add_mul]
    have e1 : ((a + b + t : ℕ) - (a + k : ℕ) : ℝ) / (a + b + t : ℕ) =
        1 - ((a : ℝ) + k) / (a + b + t) := by
      push_cast
      field_simp
    have e2 : ((a : ℝ) + b + (t + 1 : ℕ)) = a + b + t + 1 := by push_cast; ring
    rw [e1, e2]
    congr 1
    by_cases hk : k = 0
    · subst hk
      rcases Nat.eq_zero_or_pos a with ha | ha
      · simp [ha]
      · simp [ha.ne', polyaUrnReal_eq_zero_of_lt_left (show a - 1 < a by omega)]
    · have hak : a + k ≠ 0 := by omega
      simp only [hak, hk, ↓reduceIte]
      push_cast
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ,
    Finset.sum_range_succ' (fun k => (if k = 0 then 0 else _) * _)]
  have htop : polyaUrnReal a b t (a + (t + 1)) = 0 := polyaUrnReal_eq_zero_of_lt (by omega)
  simp only [htop, zero_mul, add_zero, ↓reduceIte, Nat.succ_ne_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e3 : a + (k + 1) - 1 = a + k := by omega
  rw [e3]
  push_cast
  rw [show (a : ℝ) + (k + 1) = a + k + 1 by ring]
  ring

private theorem informed_le_succ {a b : ℕ} (hab : 0 < a + b) (t : ℕ) (v : ℝ) :
    informed a b t v ≤ informed a b (t + 1) v := by
  have hN : (0 : ℝ) < a + b + t := by
    have : (0 : ℝ) < a + b := by exact_mod_cast hab
    positivity
  rw [informed_succ_eq hab]
  unfold informed
  refine Finset.sum_le_sum fun k hk => ?_
  refine mul_le_mul_of_nonneg_left ?_ (polyaUrnReal_nonneg _ _ _ _)
  have hkt : (k : ℝ) ≤ t := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hq0 : 0 ≤ ((a : ℝ) + k) / (a + b + t) := by positivity
  have hq1 : ((a : ℝ) + k) / (a + b + t) ≤ 1 := by
    rw [div_le_one hN]
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith
  have hmix : (1 - ((a : ℝ) + k) / (a + b + t)) * (((a : ℝ) + k) / (a + b + t + 1)) +
      ((a : ℝ) + k) / (a + b + t) * (((a : ℝ) + k + 1) / (a + b + t + 1)) =
      ((a : ℝ) + k) / (a + b + t) := by
    field_simp
    ring
  calc max v (((a : ℝ) + k) / (a + b + t))
      = max v ((1 - ((a : ℝ) + k) / (a + b + t)) * (((a : ℝ) + k) / (a + b + t + 1)) +
          ((a : ℝ) + k) / (a + b + t) * (((a : ℝ) + k + 1) / (a + b + t + 1))) := by rw [hmix]
    _ ≤ _ := max_mix_le v hq0 hq1

/-- **For $a + b \ge 1$, the value of $m$ trials before a choice does not decrease with $m$.** For
the Pólya urn started with $a$ blue and $b$ white balls and every worth $v$ of the known treatment,
the value of $m + 1$ trials is at least that of $m$ trials.

Source: in substance, the comparison of experiments of D. Blackwell, *Equivalent comparisons of
experiments*, Annals of Mathematical Statistics 24 (1953), 265–272, since $m + 1$ trials tell at
least as much as $m$; proved here directly for the Pólya urn. -/
theorem trialValue_monotone {a b : ℕ} (hab : 0 < a + b) (v : ℝ) :
    Monotone fun m => trialValue a b m v := by
  refine monotone_nat_of_le_succ fun t => ?_
  simp only [trialValue_eq hab]
  have := informed_le_succ hab t v
  unfold informed at this
  push_cast at this ⊢
  linarith

/-! ### When trials are worth nothing -/

/-- **For $a, b \ge 1$, $m$ trials before a choice are worth nothing exactly when
$v \ge \frac{a + m}{a + b + m}$ or $v \le \frac{a}{a + b + m}$.** For the Pólya urn started with
$a \ge 1$ blue and $b \ge 1$ white balls and a known treatment worth $v$, the value of $m$ trials is
$0$ if and only if $v$ is at least $\frac{a + m}{a + b + m}$, the probability of a blue draw after
$m$ successes, or at most $\frac{a}{a + b + m}$, that after $m$ failures. For $m = 0$ both
conditions read $v$ against $\frac{a}{a + b}$, and one of them always holds.

Source: derived here. -/
theorem trialValue_eq_zero_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℕ) (v : ℝ) :
    trialValue a b m v = 0 ↔ (a + m) / (a + b + m : ℝ) ≤ v ∨ v ≤ a / (a + b + m : ℝ) := by
  have hab : 0 < a + b := by omega
  have hN : (0 : ℝ) < a + b + m := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  have hpos : ∀ k : Fin (m + 1), 0 < polyaUrnReal a b m (a + k) := fun k =>
    polyaUrnReal_pos ha hb m (a + k) (Nat.le_add_right a k) (by omega)
  have hkm : ∀ k : Fin (m + 1), ((k : ℕ) : ℝ) ≤ m := fun k => by
    exact_mod_cast Nat.lt_succ_iff.1 k.2
  have hw : ∀ (ω : Bool) (k : Fin (m + 1)), 0 ≤ polyaUrnReal a b m (a + k) *
      (if ω then ((a : ℝ) + (k : ℕ)) else ((b : ℝ) + m - (k : ℕ))) / (a + b + m) := by
    intro ω k
    refine div_nonneg (mul_nonneg (polyaUrnReal_nonneg _ _ _ _) ?_) hN.le
    have := hkm k
    cases ω
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith
    · simp only [↓reduceIte]
      positivity
  -- The predictive probabilities increase with the number of successes.
  have hp : ∀ k : Fin (m + 1), (a : ℝ) / (a + b + m) ≤ ((a : ℝ) + (k : ℕ)) / (a + b + m) ∧
      ((a : ℝ) + (k : ℕ)) / (a + b + m) ≤ ((a : ℝ) + m) / (a + b + m) := fun k =>
    ⟨div_le_div_of_nonneg_right (by simp) hN.le,
      div_le_div_of_nonneg_right (by linarith [hkm k]) hN.le⟩
  unfold trialValue
  rw [evii_eq_zero_iff hw]
  simp only [sum_weight hab, sum_weight_mul hab]
  constructor
  · rintro ⟨c, -, hc⟩
    cases c
    · left
      have h := hc (Fin.last m) (hpos _) true (Finset.mem_univ _)
      simp only [↓reduceIte, Bool.false_eq_true, Fin.val_last] at h
      exact le_of_mul_le_mul_left h (hpos (Fin.last m))
    · right
      have h := hc 0 (hpos 0) false (Finset.mem_univ _)
      simp only [↓reduceIte, Bool.false_eq_true, Fin.val_zero, Nat.cast_zero, add_zero] at h
      exact le_of_mul_le_mul_left (by simpa using h) (by simpa using hpos 0)
  · rintro (h | h)
    · refine ⟨false, Finset.mem_univ _, fun k _ c' _ => ?_⟩
      cases c'
      · exact le_rfl
      · simp only [↓reduceIte, Bool.false_eq_true]
        exact mul_le_mul_of_nonneg_left ((hp k).2.trans h) (hpos k).le
    · refine ⟨true, Finset.mem_univ _, fun k _ c' _ => ?_⟩
      cases c'
      · simp only [↓reduceIte, Bool.false_eq_true]
        exact mul_le_mul_of_nonneg_left (h.trans (hp k).1) (hpos k).le
      · exact le_rfl

/-! ### A uniform prior -/

private theorem sum_Icc_one_eq (g : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Icc 1 (m + 1), g j = ∑ k ∈ range (m + 1), g (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (m + 1)]

/-- **With one blue and one white ball at the start, the value of $m$ trials before a choice is
$\frac{1}{m + 1} \sum_{j=1}^{m+1} \max(v, \frac{j}{m + 2}) - \max(v, \frac12)$.** This holds for
the Pólya urn started with one blue and one white ball, every number $m$ of trials and every worth
$v$ of the known treatment.

Source: derived here. -/
theorem trialValue_one_one (m : ℕ) (v : ℝ) :
    trialValue 1 1 m v =
      (∑ j ∈ Icc 1 (m + 1), max v (j / (m + 2 : ℝ))) / (m + 1) - max v (1 / 2) := by
  rw [trialValue_eq (by norm_num), sum_Icc_one_eq, Finset.sum_div]
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hP : ∀ k ∈ range (m + 1), polyaUrnReal 1 1 m (1 + k) = 1 / (m + 1) := by
    intro k hk
    have h := polyaUrnReal_one_left_mul_choose le_rfl m k
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [show 1 + m - k - 1 = m - k by omega, Nat.choose_self, add_comm 1 m,
      Nat.choose_succ_self_right] at h
    rw [add_comm 1 k]
    push_cast at h
    field_simp
    linarith
  norm_num only [Nat.cast_one]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hP k hk]
  push_cast
  ring_nf

/-- **With one blue and one white ball at the start and a known treatment worth $3/4$, $1$, $2$,
$3$, $5$ and $6$ trials are worth $0$, $0$, $1/80$, $1/56$ and $1/56$.**

Source: derived here. -/
theorem trialValue_three_quarters :
    trialValue 1 1 1 (3 / 4) = 0 ∧ trialValue 1 1 2 (3 / 4) = 0 ∧
      trialValue 1 1 3 (3 / 4) = 1 / 80 ∧
      trialValue 1 1 5 (3 / 4) = 1 / 56 ∧ trialValue 1 1 6 (3 / 4) = 1 / 56 := by
  simp only [trialValue_one_one]
  norm_num [Finset.sum_Icc_succ_top, max_def]

end MathlibExt.Probability.Decision.ValueOfTrials
