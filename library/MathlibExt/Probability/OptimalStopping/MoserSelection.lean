/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moser's selection problem

Uniform values come one at a time, and you must keep one without going back. How much do you lose
against someone who sees them all? Twice as much, to first order: about $2/n$ against $1/(n + 1)$.

**Setting.** $n$ values are drawn one by one, independent and uniform on $[0, 1]$. After seeing each
value, the player may keep it and stop; a player who keeps no value gains $0$. A rule may depend
on all values seen so far, and its gain is the iterated integral of the value kept.

* `value`: $V_0 = 0$ and $V_{n+1} = (1 + V_n^2)/2$.
* `Rule`, `gain`, `threshold`: rules for $n$ draws, nested as functions of the values seen, their
  gain, and the rule that keeps a value $x$ if and only if $x$ is at least the best gain with the
  draws left after it.
* `gain_le_value`, `gain_threshold`: every rule for $n$ draws gains at most $V_n$, and the threshold
  rule gains exactly $V_n$.
* `one_sub_value_bounds`: for $k \ge 1$,
  $2/(k + 3 + \frac{4}{3}\log\frac{k + 2}{3}) \le 1 - V_k \le 2/(k + 3)$.
* `tendsto_mul_one_sub_value`: $k (1 - V_k) \to 2$.
* `integral_one_sub_pow`: $\int_0^1 (1 - x^n) \, dx = n/(n + 1)$, which stands for the expected
  largest of $n$ uniform values.

**Reading.** $V_1 = 1/2$, $V_2 = 5/8$, $V_3 = 89/128$. A player who sees all values and keeps the
largest loses $1/(n + 1)$ on average, since $\int_0^1 (1 - x^n) \, dx = n/(n + 1)$ stands for the
expected largest value; the best rule that must decide at once loses $2/k$ to first order.

## References

* L. Moser, *On a problem of Cayley*, Scripta Mathematica 22 (1956), 289–292.
* J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*, Journal of the American
  Statistical Association 61 (1966), 35–73.
-/

@[expose] public section

namespace MathlibExt.Probability.OptimalStopping.MoserSelection

open Filter Topology

/-- **Best gain with $n$ draws.** The numbers $V_0 = 0$ and $V_{n+1} = (1 + V_n^2)/2$.

Source: the recursion of L. Moser, *On a problem of Cayley*, Scripta Mathematica 22 (1956), 289–292;
written here with $V_0 = 0$ for no draw. -/
noncomputable def value : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + value n ^ 2) / 2

/-- **Rule for $n$ draws left.** With no draw left there is one rule, which keeps nothing. With $n +
1$ draws left, a rule says for each current value $x$ whether to keep $x$ and stop, and otherwise
with which rule to go on for the $n$ draws left. Since this rule may depend on $x$, each decision
may depend on all values seen so far.

Source: introduced here as notation. -/
inductive Rule : ℕ → Type
  /-- **The rule with no draw left.** It keeps no value. Source: introduced here as notation. -/
  | done : Rule 0
  /-- **A rule with a draw left.** It keeps the current value where the first map says so, and
  otherwise goes on with the rule that the second map gives for this value. Source: introduced here
  as notation. -/
  | draw {n : ℕ} (stop : ℝ → Bool) (next : ℝ → Rule n) : Rule (n + 1)

/-- **Gain of a rule.** $0$ with no draw left; with $n + 1$ draws left, the integral over $x \in [0,
1]$ of $x$ if the rule stops at $x$ and otherwise of the gain of the rule with which it goes on. For
a measurable rule it stands for the expected value kept when the values are independent and uniform
on $[0, 1]$; for an integrand that is not integrable, the integral is $0$ by convention.

Source: introduced here as notation. -/
noncomputable def gain : {n : ℕ} → Rule n → ℝ
  | _, .done => 0
  | _, .draw stop next => ∫ x in (0 : ℝ)..1, if stop x then x else gain (next x)

/-- **The threshold rule.** With $n + 1$ draws left, keep the current value $x$ if and only if
$x \ge V_n$, the best gain with the $n$ draws left after it.

Source: the threshold rule of L. Moser, *On a problem of Cayley*, Scripta Mathematica 22 (1956),
289–292. -/
noncomputable def threshold : (n : ℕ) → Rule n
  | 0 => .done
  | n + 1 => .draw (fun x => decide (value n ≤ x)) (fun _ => threshold n)

/-! ### The values and one integral -/

-- The values lie in `[0, 1)`.
private theorem value_mem (n : ℕ) : 0 ≤ value n ∧ value n < 1 := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp only [value]
    constructor <;> nlinarith [ih.1, ih.2]

-- The integral over `[0, 1]` of `max x v` is `(1 + v²)/2` for `v ∈ [0, 1]`.
private theorem integral_max {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∫ x in (0 : ℝ)..1, max x v = (1 + v ^ 2) / 2 := by
  have hc : Continuous fun x : ℝ => max x v := continuous_id.max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := v) (hc.intervalIntegrable 0 v)
    (hc.intervalIntegrable v 1)]
  have h1 : ∫ x in (0 : ℝ)..v, max x v = ∫ _ in (0 : ℝ)..v, v := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hv0] at hx
    exact max_eq_right hx.2
  have h2 : ∫ x in v..(1 : ℝ), max x v = ∫ x in v..(1 : ℝ), x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hv1] at hx
    exact max_eq_left hx.1
  rw [h1, h2, intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- **Every rule for $n$ draws gains at most $V_n$.** Let $r$ be a rule for $n$ draws of values in
$[0, 1]$, each decision of which may depend on all values seen so far. Then the gain of $r$ is at
most $V_n$, where $V_0 = 0$ and $V_{n+1} = (1 + V_n^2)/2$.

Source: in substance, the optimality of the threshold rule by backward induction is in L. Moser, *On
a problem of Cayley*, Scripta Mathematica 22 (1956), 289–292. Derived here: the statement for nested
rules, with the convention for integrands that are not integrable. -/
theorem gain_le_value {n : ℕ} (r : Rule n) : gain r ≤ value n := by
  induction r with
  | done => simp [gain, value]
  | @draw n stop next ih =>
    obtain ⟨hv0, hv1⟩ := value_mem n
    simp only [gain]
    by_cases hint : IntervalIntegrable (fun x => if stop x then x else gain (next x))
      MeasureTheory.volume 0 1
    · have hc : Continuous fun x : ℝ => max x (value n) := continuous_id.max continuous_const
      calc ∫ x in (0 : ℝ)..1, (if stop x then x else gain (next x))
          ≤ ∫ x in (0 : ℝ)..1, max x (value n) :=
            intervalIntegral.integral_mono_on zero_le_one hint (hc.intervalIntegrable 0 1)
              fun x _ => by
                split_ifs
                · exact le_max_left _ _
                · exact (ih x).trans (le_max_right _ _)
        _ = value (n + 1) := by rw [integral_max hv0 hv1.le, value]
    · rw [intervalIntegral.integral_undef hint]
      exact (value_mem (n + 1)).1

/-- **The threshold rule for $n$ draws gains exactly $V_n$.** For every $n$, the rule that keeps the
current value $x$ if and only if $x$ is at least the best gain with the draws left after it has gain
$V_n$, where $V_0 = 0$ and $V_{n+1} = (1 + V_n^2)/2$.

Source: in substance, L. Moser, *On a problem of Cayley*, Scripta Mathematica 22 (1956), 289–292. -/
theorem gain_threshold (n : ℕ) : gain (threshold n) = value n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hv0, hv1⟩ := value_mem n
    simp only [threshold, gain, ih]
    have e : (fun x : ℝ => if decide (value n ≤ x) = true then x else value n) =
        fun x => max x (value n) := by
      funext x
      by_cases h : value n ≤ x
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (max_eq_right (not_le.1 h).le).symm
    rw [e, integral_max hv0 hv1.le, value]

/-! ### The gap to `1` -/

-- One step of the gap `1 - value k`, in reciprocal form.
private theorem inv_gap_succ (k : ℕ) :
    1 / (1 - value (k + 1)) = 1 / (1 - value k) + 1 / (2 - (1 - value k)) := by
  obtain ⟨hv0, hv1⟩ := value_mem k
  have h1 : 0 < 1 - value k := by linarith
  have h2 : 0 < 2 - (1 - value k) := by linarith
  have h3 : 1 - value (k + 1) = (1 - value k) * (2 - (1 - value k)) / 2 := by
    simp only [value]
    ring
  rw [h3]
  field_simp
  ring

-- From one draw on, the gap is at most `1/2`.
private theorem gap_le_half {k : ℕ} (hk : 1 ≤ k) : 1 - value k ≤ 1 / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, value]
  nlinarith [value_mem n]

-- The upper bound on the gap, in reciprocal form.
private theorem inv_gap_ge {k : ℕ} (hk : 1 ≤ k) : ((k : ℝ) + 3) / 2 ≤ 1 / (1 - value k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [value]
  | succ k hk ih =>
    rw [inv_gap_succ]
    obtain ⟨hv0, hv1⟩ := value_mem k
    have h2 : 0 < 2 - (1 - value k) := by linarith
    have h3 : 1 / 2 ≤ 1 / (2 - (1 - value k)) := by
      rw [div_le_div_iff₀ (by norm_num) h2]
      linarith
    push_cast
    linarith

-- The lower bound on the gap, in reciprocal form.
private theorem inv_gap_le {k : ℕ} (hk : 1 ≤ k) :
    1 / (1 - value k) ≤ ((k : ℝ) + 3) / 2 + 2 / 3 * Real.log (((k : ℝ) + 2) / 3) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [value]
  | succ k hk ih =>
    rw [inv_gap_succ]
    obtain ⟨hv0, hv1⟩ := value_mem k
    set e := 1 - value k with he
    have he0 : 0 < e := by linarith
    have hehalf : e ≤ 1 / 2 := gap_le_half hk
    have hk0 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    -- `e ≤ 2/(k + 3)`
    have heup : e ≤ 2 / ((k : ℝ) + 3) := by
      have := inv_gap_ge hk
      rw [← he] at this
      rw [le_div_iff₀ hk0]
      rw [le_div_iff₀ he0] at this
      nlinarith
    -- `1/(2 - e) ≤ 1/2 + e/3`
    have hstep : 1 / (2 - e) ≤ 1 / 2 + e / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    -- `1/(k + 3) ≤ log((k + 3)/3) - log((k + 2)/3)`
    have hlog : Real.log (((k : ℝ) + 2) / 3) + 1 / ((k : ℝ) + 3) ≤
        Real.log (((k : ℝ) + 3) / 3) := by
      have hsplit : Real.log (((k : ℝ) + 2) / 3) =
          Real.log (((k : ℝ) + 2) / ((k : ℝ) + 3)) + Real.log (((k : ℝ) + 3) / 3) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      have hle := Real.log_le_sub_one_of_pos (x := ((k : ℝ) + 2) / ((k : ℝ) + 3)) (by positivity)
      have e1 : ((k : ℝ) + 2) / ((k : ℝ) + 3) - 1 = -(1 / ((k : ℝ) + 3)) := by
        field_simp
        ring
      linarith
    have h23 : e / 3 ≤ 2 / 3 * (1 / ((k : ℝ) + 3)) := by
      have : e / 3 ≤ 2 / ((k : ℝ) + 3) / 3 := by linarith
      calc e / 3 ≤ 2 / ((k : ℝ) + 3) / 3 := this
        _ = 2 / 3 * (1 / ((k : ℝ) + 3)) := by ring
    push_cast
    have e2 : ((k : ℝ) + 1 + 2) / 3 = ((k : ℝ) + 3) / 3 := by ring
    rw [e2]
    nlinarith

/-- **For $k \ge 1$ draws, the loss $1 - V_k$ of the best rule lies between
$2/(k + 3 + \frac{4}{3}\log\frac{k + 2}{3})$ and $2/(k + 3)$.** Let $V_0 = 0$,
$V_{n+1} = (1 + V_n^2)/2$ and $k \ge 1$. Then
$$\frac{2}{k + 3 + \frac{4}{3} \log \frac{k + 2}{3}} \le 1 - V_k \le \frac{2}{k + 3}.$$

Source: in substance, the asymptotic form $1 - V_k \approx 2/(k + \log k + c)$ is in L. Moser, *On a
problem of Cayley*, Scripta Mathematica 22 (1956), 289–292, and in J. P. Gilbert and F. Mosteller,
*Recognizing the maximum of a sequence*, Journal of the American Statistical Association 61 (1966),
35–73. Derived here: the two bounds in this form. -/
theorem one_sub_value_bounds {k : ℕ} (hk : 1 ≤ k) :
    2 / (k + 3 + 4 / 3 * Real.log ((k + 2) / 3)) ≤ 1 - value k ∧ 1 - value k ≤ 2 / (k + 3) := by
  obtain ⟨hv0, hv1⟩ := value_mem k
  have he0 : 0 < 1 - value k := by linarith
  have hk0 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hL : 0 ≤ Real.log (((k : ℝ) + 2) / 3) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by norm_num)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  constructor
  · have h := inv_gap_le hk
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he0] at h
    nlinarith
  · have h := inv_gap_ge hk
    rw [le_div_iff₀ hk0]
    rw [le_div_iff₀ he0] at h
    nlinarith

/-- **The loss of the best rule is $2/k$ to first order: $k (1 - V_k) \to 2$.** Let $V_0 = 0$ and
$V_{n+1} = (1 + V_n^2)/2$. Then $k (1 - V_k) \to 2$ as $k \to \infty$.

Source: in substance, the limit follows from the asymptotic form of $1 - V_k$ in L. Moser, *On a
problem of Cayley*, Scripta Mathematica 22 (1956), 289–292, and in J. P. Gilbert and F. Mosteller,
*Recognizing the maximum of a sequence*, Journal of the American Statistical Association 61 (1966),
35–73. Derived here: the proof, from the two bounds above. -/
theorem tendsto_mul_one_sub_value :
    Tendsto (fun k : ℕ => (k : ℝ) * (1 - value k)) atTop (𝓝 2) := by
  -- the upper function
  have hup : Tendsto (fun k : ℕ => 2 - 6 / ((k : ℝ) + 3)) atTop (𝓝 2) := by
    have h : Tendsto (fun k : ℕ => (k : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub (h.const_div_atTop 6)
  -- `log ((k + 2)/3) / k → 0`
  have hlog : Tendsto (fun k : ℕ => Real.log (((k : ℝ) + 2) / 3) / (k : ℝ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp h2
    have h3 : Tendsto (fun k : ℕ => Real.log 3 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine (h.sub h3).congr' ?_ |>.trans (by simp)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [Function.comp_apply, pow_one, one_mul]
    rw [show (k : ℝ) + 2 + -2 = k by ring, Real.log_div (by positivity) (by norm_num), sub_div]
  -- the lower function
  have hlow : Tendsto (fun k : ℕ =>
      2 / (1 + 3 / (k : ℝ) + 4 / 3 * (Real.log (((k : ℝ) + 2) / 3) / (k : ℝ)))) atTop (𝓝 2) := by
    have h3 : Tendsto (fun k : ℕ => 3 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add h3 |>.add (hlog.const_mul (4 / 3))
    simp only [add_zero, mul_zero] at hden
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero
    rw [div_one] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hb := (one_sub_value_bounds hk).1
    have e : 2 / (1 + 3 / (k : ℝ) + 4 / 3 * (Real.log (((k : ℝ) + 2) / 3) / (k : ℝ))) =
        (k : ℝ) * (2 / (k + 3 + 4 / 3 * Real.log ((k + 2) / 3))) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hb hk'.le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hb := (one_sub_value_bounds hk).2
    have e : 2 - 6 / ((k : ℝ) + 3) = (k : ℝ) * (2 / (k + 3)) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hb hk'.le

/-- **$\int_0^1 (1 - x^n)\,dx = n/(n + 1)$, which stands for the expected largest of $n$ uniform
values.**
For every $n$, $\int_0^1 (1 - x^n) \, dx = n/(n + 1)$. For $n$ independent values uniform on
$[0, 1]$, $1 - x^n$ is the probability that the largest exceeds $x$, so that this integral stands
for the expected largest value.

Source: the integral of a polynomial; written here for the expected largest of $n$ uniform values.
-/
theorem integral_one_sub_pow (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x ^ n) = (n : ℝ) / (n + 1) := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow n).intervalIntegrable 0 1), integral_pow, intervalIntegral.integral_const]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  simp

end MathlibExt.Probability.OptimalStopping.MoserSelection
