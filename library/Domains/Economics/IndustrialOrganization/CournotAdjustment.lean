/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Cournot
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Best-response dynamics in a Cournot market

In a Cournot market with $n$ identical firms, every firm moves in each round to its best output
against the outputs of the others in the previous round: myopic best responses, all firms at the
same time. Do the outputs approach the Cournot equilibrium?

**Setting.** The price is $a - b \sum_j q_j$, not cut at $0$, with $b > 0$, and every firm has unit
cost $c$. With $A = (a - c)/(2b)$, a best response of firm $i$ over nonnegative outputs is $\max(0,
A - \tfrac12 \sum_{j \ne i} q_j)$, and for $a \ge c$ the common output $q^* = 2A/(n + 1)$ is a fixed
point of these responses. The profit is the duopoly profit `MathlibExt.Economics.Cournot.profit`,
with the total output of the other firms in place of the rival's output.

* `linearResponse`, `bestResponse`, `eqOutput`: the responses without and with the constraint
  $q_i \ge 0$, and $q^*$.
* `bestResponse_maximizes`: for $b > 0$ the response $\max(0, A - \tfrac12 \sum_{j \ne i} q_j)$ is a
  best nonnegative output, $A - \tfrac12 \sum_{j \ne i} q_j$ is a best real output, and for $a \ge
  c$ the common output $q^*$ is a fixed point of the first.
* `linearResponse_iterate`: without the constraint, in every round the deviation of the total from
  $n q^*$ is multiplied by $-(n - 1)/2$ and the differences by $1/2$; every start converges for $n
  \le 2$, and for $n \ge 3$ the total does not converge unless it starts at $n q^*$.
* `bestResponse_iterate`: with the constraint and $A > 0$, two firms approach $2A/3$ at least at the
  rate $2^{-t}$ from every start; for $n \ge 3$, from every start where all firms choose the same
  output $q^* + \varepsilon$ with $\varepsilon \ne 0$ and $\varepsilon \ge -q^*$, the distance to
  $q^*$ stays at least $\min(|\varepsilon|, q^*)$.

**Reading.** With three firms the deviation of the total output of the linear responses from $3 q^*$
is negated in every round and keeps its size; with $n \ge 4$ firms the size of the deviation from $n
q^*$ grows geometrically unless it is $0$.

## References

* A. A. Cournot, *Recherches sur les principes mathématiques de la théorie des richesses*, Hachette
  (1838), Chapter VII.
* A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, Oxford University Press
  (1995), Section 12.C (the Cournot model).
* R. D. Theocharis, *On the stability of the Cournot solution on the oligopoly problem*, Review of
  Economic Studies 27 (1960).
-/

@[expose] public section

namespace MathlibExt.Economics.Cournot.Adjustment

open Finset Filter Topology

variable {n : ℕ}

/-- **Responses of $n$ firms that ignore the constraint of nonnegative outputs.** For a real number
$A$ and outputs $q_1, \dots, q_n$, the profile whose $i$-th entry is
$A - \tfrac12 \sum_{j \ne i} q_j$. With $b > 0$ and $A = (a - c)/(2b)$ it stands for the output that
maximizes the profit of firm $i$ in the linear Cournot market over all real outputs, the other
outputs held fixed.

Source: the simultaneous linear adjustment of R. D. Theocharis, *On the stability of the Cournot
solution on the oligopoly problem*, Review of Economic Studies 27 (1960); written here as a map on
profiles of real outputs. -/
noncomputable def linearResponse (A : ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  fun i => A - (∑ j, q j - q i) / 2

/-- **Myopic best responses of $n$ firms over nonnegative outputs.** For a real number $A$ and
outputs $q_1, \dots, q_n$, the profile whose $i$-th entry is $\max(0, A - \tfrac12 \sum_{j \ne i}
q_j)$. With $b > 0$ and $A = (a - c)/(2b)$ it stands for the best responses of all firms at the same
time in the linear Cournot market with price $a - b \sum_j q_j$ (not cut at $0$) and unit cost $c$.

Source: the best response of the linear Cournot model of A. Mas-Colell, M. D. Whinston and J. R.
Green, *Microeconomic Theory*, Oxford University Press (1995), Section 12.C; written here for $n$
firms with $A = (a - c)/(2b)$. -/
noncomputable def bestResponse (A : ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  fun i => max 0 (A - (∑ j, q j - q i) / 2)

/-- **The common output $2A/(n + 1)$ of $n$ firms.** For a number $n$ of firms and a real number
$A$, the number $q^* = 2A/(n + 1)$. With $A = (a - c)/(2b)$ it is $(a - c)/((n + 1) b)$; for $b > 0$
and $a \ge c$ the profile in which every firm produces it is a fixed point of the best responses
over nonnegative outputs.

Source: the symmetric equilibrium output of the linear Cournot model: A. A. Cournot, *Recherches sur
les principes mathématiques de la théorie des richesses*, Hachette (1838), and A. Mas-Colell, M. D.
Whinston and J. R. Green, *Microeconomic Theory*, Oxford University Press (1995), Section 12.C;
written here as $2A/(n + 1)$. -/
noncomputable def eqOutput (n : ℕ) (A : ℝ) : ℝ := 2 * A / (n + 1)

-- The equilibrium output solves `q* = A - (n - 1) q* / 2`.
private theorem eqOutput_eq (n : ℕ) (A : ℝ) :
    A - ((n : ℝ) - 1) * eqOutput n A / 2 = eqOutput n A := by
  rw [eqOutput]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **In the linear Cournot market with $n$ firms, price $a - b \sum_j q_j$ (not cut at $0$), unit
cost $c$ and $b > 0$, the output $\max(0, A - \tfrac12 \sum_{j \ne i} q_j)$ with $A = (a - c)/(2b)$
is nonnegative and gives firm $i$ at least the profit of every nonnegative output, the output $A -
\tfrac12 \sum_{j \ne i} q_j$ gives at least the profit of every real output, and for $a \ge c$ the
common output $2A/(n + 1)$ is a fixed point of the first responses.** Let $b > 0$, let $a$ and $c$
be real numbers, $A = (a - c)/(2b)$, $q_1, \dots, q_n$ real outputs, $i$ a firm and $R = \sum_{j \ne
i} q_j$. The profit of firm $i$ at output $x$ is $x(a - b(x + R)) - c x$. Let $B_i = \max(0, A -
R/2)$. Then:

1. $B_i \ge 0$;
2. for every $x \ge 0$, the profit at $x$ is at most the profit at $B_i$;
3. for every real $y$, the profit at $y$ is at most the profit at $A - R/2$;
4. if $a \ge c$ and every firm produces $q^* = 2A/(n + 1)$, then $B_i = q^*$ for every firm $i$.

Source: in substance, the best response and the equilibrium of the linear Cournot model are in A. A.
Cournot, *Recherches sur les principes mathématiques de la théorie des richesses*, Hachette (1838)
and A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, Oxford University Press
(1995), Section 12.C. -/
theorem bestResponse_maximizes {a b c : ℝ} (hb : 0 < b) (q : Fin n → ℝ) (i : Fin n) {x : ℝ}
    (hx : 0 ≤ x) :
    0 ≤ bestResponse ((a - c) / (2 * b)) q i ∧
    Cournot.profit a b c x (∑ j, q j - q i) ≤
      Cournot.profit a b c (bestResponse ((a - c) / (2 * b)) q i) (∑ j, q j - q i) ∧
    (∀ y : ℝ, Cournot.profit a b c y (∑ j, q j - q i) ≤
      Cournot.profit a b c (linearResponse ((a - c) / (2 * b)) q i) (∑ j, q j - q i)) ∧
    (0 ≤ a - c →
      bestResponse ((a - c) / (2 * b)) (fun _ : Fin n => eqOutput n ((a - c) / (2 * b))) =
        fun _ => eqOutput n ((a - c) / (2 * b))) := by
  set A := (a - c) / (2 * b) with hA
  have hfoc : a - 2 * b * linearResponse A q i - b * (∑ j, q j - q i) - c = 0 := by
    rw [linearResponse, hA]
    field_simp
    ring
  have hfree := Cournot.profit_le_of_foc hb hfoc
  refine ⟨le_max_left _ _, ?_, hfree, fun hac => ?_⟩
  · change Cournot.profit a b c x (∑ j, q j - q i) ≤
      Cournot.profit a b c (max 0 (linearResponse A q i)) (∑ j, q j - q i)
    rcases le_total 0 (linearResponse A q i) with h | h
    · rw [max_eq_right h]
      exact hfree x
    · rw [max_eq_left h]
      have hk : a - c - b * (∑ j, q j - q i) ≤ 0 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le h]
      simp only [Cournot.profit]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hk, mul_nonneg hb.le (sq_nonneg x)]
  · -- the equilibrium is a fixed point
    funext i
    rw [bestResponse]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hq : 0 ≤ eqOutput n A := by
      rw [eqOutput]
      have : 0 ≤ A := div_nonneg hac (by positivity)
      positivity
    rw [show A - (n * eqOutput n A - eqOutput n A) / 2 = A - ((n : ℝ) - 1) * eqOutput n A / 2 by
      ring, eqOutput_eq, max_eq_right hq]

/-- **For $n$ firms that use the responses $A - \tfrac12 \sum_{j \ne i} q_j$ without the constraint
of nonnegative outputs, all firms at the same time, the deviation of the total output from $n q^*$,
with $q^* = 2A/(n + 1)$, is multiplied by $-(n - 1)/2$ and every difference of two outputs by $1/2$
in each round; every output converges to $q^*$ from every start for $n \le 2$, and for $n \ge 3$ the
total never comes closer to $n q^*$ than at the start and does not converge unless it starts at $n
q^*$.** Let $A$ be a real number, $q^* = 2A/(n + 1)$, $q^0$ a profile of real outputs and $q^t$ the
profile after $t$ rounds in which every firm $i$ moves at the same time to $A - \tfrac12 \sum_{j \ne
i} q_j$. Let $T_t = \sum_i q^t_i$. Then:

1. $T_t - n q^* = (-(n - 1)/2)^t (T_0 - n q^*)$;
2. $q^t_i - q^t_j = 2^{-t} (q^0_i - q^0_j)$ for all firms $i, j$;
3. if $n \le 2$, then $q^t_i \to q^*$ as $t \to \infty$ for every firm $i$;
4. if $n \ge 3$, then $|T_0 - n q^*| \le |T_t - n q^*|$;
5. if $n \ge 3$ and $T_0 \ne n q^*$, then $T_t$ does not converge.

For $n = 3$, item 1 says that $T_t - 3 q^* = (-1)^t (T_0 - 3 q^*)$; for $n \ge 4$ the size of the
deviation $T_t - n q^*$ is multiplied by $(n - 1)/2 > 1$ in every round.

Source: in substance, for this simultaneous adjustment, the stability for two firms, the oscillation
of constant size for three firms and the instability for more firms are in R. D. Theocharis, *On the
stability of the Cournot solution on the oligopoly problem*, Review of Economic Studies 27 (1960).
Derived here: the form of items 1 and 2 with the total and the differences, for every real start,
with the proof. -/
theorem linearResponse_iterate (A : ℝ) (q : Fin n → ℝ) (t : ℕ) :
    ∑ i, (linearResponse A)^[t] q i - n * eqOutput n A =
      (-((n : ℝ) - 1) / 2) ^ t * (∑ i, q i - n * eqOutput n A) ∧
    (∀ i j, (linearResponse A)^[t] q i - (linearResponse A)^[t] q j = (1 / 2) ^ t * (q i - q j)) ∧
    (n ≤ 2 → ∀ i, Tendsto (fun t => (linearResponse A)^[t] q i) atTop (𝓝 (eqOutput n A))) ∧
    (3 ≤ n → |∑ i, q i - n * eqOutput n A| ≤
      |∑ i, (linearResponse A)^[t] q i - n * eqOutput n A|) ∧
    (3 ≤ n → ∑ i, q i ≠ n * eqOutput n A →
      ¬ ∃ L, Tendsto (fun t => ∑ i, (linearResponse A)^[t] q i) atTop (𝓝 L)) := by
  set r : ℝ := -((n : ℝ) - 1) / 2 with hr
  have hstep_sum : ∀ p : Fin n → ℝ, ∑ i, linearResponse A p i - n * eqOutput n A =
      r * (∑ i, p i - n * eqOutput n A) := by
    intro p
    simp only [linearResponse, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_div]
    have h := eqOutput_eq n A
    rw [hr]
    linear_combination (n : ℝ) * h
  have hstep_diff : ∀ (p : Fin n → ℝ) i j, linearResponse A p i - linearResponse A p j =
      1 / 2 * (p i - p j) := by
    intro p i j
    simp only [linearResponse]
    ring
  have hsum : ∀ t, ∑ i, (linearResponse A)^[t] q i - n * eqOutput n A =
      r ^ t * (∑ i, q i - n * eqOutput n A) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', hstep_sum, ih, pow_succ]; ring
  have hdiff : ∀ t i j, (linearResponse A)^[t] q i - (linearResponse A)^[t] q j =
      (1 / 2) ^ t * (q i - q j) := by
    intro t
    induction t with
    | zero => intro i j; simp
    | succ t ih =>
      intro i j
      rw [Function.iterate_succ_apply', hstep_diff, ih, pow_succ]
      ring
  have hr3 : 3 ≤ n → 1 ≤ |r| := by
    intro hn
    rw [hr, abs_div, abs_neg, abs_two, le_div_iff₀ (by norm_num)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨hsum t, hdiff t, fun hn i => ?_, fun hn => ?_, ?_⟩
  rotate_left
  · rw [hsum t, abs_mul, abs_pow]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (hr3 hn))
  · -- with at least three firms the total moves by at least `|r - 1| |c|` in every round
    rintro hn hne ⟨L, hL⟩
    set c := ∑ i, q i - n * eqOutput n A with hc
    have hc0 : 0 < |c| := abs_pos.2 (sub_ne_zero.2 hne)
    have hgap : ∀ t, |r - 1| * |c| ≤
        |∑ i, (linearResponse A)^[t + 1] q i - ∑ i, (linearResponse A)^[t] q i| := by
      intro t
      have e : ∑ i, (linearResponse A)^[t + 1] q i - ∑ i, (linearResponse A)^[t] q i =
          r ^ t * (r - 1) * c := by
        have h1 := hsum (t + 1)
        have h2 := hsum t
        rw [pow_succ] at h1
        linear_combination h1 - h2
      rw [e, abs_mul, abs_mul, abs_pow]
      have : 1 ≤ |r| ^ t := one_le_pow₀ (hr3 hn)
      nlinarith [mul_nonneg (abs_nonneg (r - 1)) (abs_nonneg c)]
    have hlim : Tendsto (fun t => ∑ i, (linearResponse A)^[t + 1] q i -
        ∑ i, (linearResponse A)^[t] q i) atTop (𝓝 0) := by
      simpa using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    have hr1 : r - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      rw [hr]
      intro h
      linarith
    have hpos : 0 < |r - 1| * |c| := mul_pos (abs_pos.2 hr1) hc0
    obtain ⟨t, ht⟩ :=
      (((tendsto_zero_iff_abs_tendsto_zero _).1 hlim).eventually (gt_mem_nhds hpos)).exists
    exact absurd (hgap t) (not_le.2 ht)
  have hn0 : (0 : ℝ) < n := by
    have := i.pos
    exact_mod_cast this
  -- each output, through the total and the differences
  have hform : ∀ t, (linearResponse A)^[t] q i = eqOutput n A +
      (r ^ t * (∑ j, q j - n * eqOutput n A) + (1 / 2) ^ t * ∑ j, (q i - q j)) / n := by
    intro t
    rw [eq_comm, ← hsum t, mul_sum, ← sum_congr rfl fun j _ => hdiff t i j]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hr1 : |r| < 1 := by
    rw [hr, abs_lt]
    have : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    constructor <;> linarith
  have h1 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr1
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 < 1 by norm_num)
  simp only [hform]
  have : Tendsto (fun t => eqOutput n A + (r ^ t * (∑ j, q j - n * eqOutput n A) +
      (1 / 2) ^ t * ∑ j, (q i - q j)) / n) atTop
      (𝓝 (eqOutput n A + (0 * (∑ j, q j - n * eqOutput n A) + 0 * ∑ j, (q i - q j)) / n)) :=
    tendsto_const_nhds.add (((h1.mul_const _).add (h2.mul_const _)).div_const _)
  simpa using this

/-- **For myopic best responses $\max(0, A - \tfrac12 \sum_{j \ne i} q_j)$ with $A > 0$, all firms
at the same time, two firms approach $q^* = 2A/3$ at least at the rate $2^{-t}$ from every start,
and for $n \ge 3$ firms from every start where all firms choose the same output $q^* + \varepsilon$
with $\varepsilon \ne 0$ and $\varepsilon \ge -q^*$ every output stays at distance at least
$\min(|\varepsilon|, q^*)$ from $q^* = 2A/(n + 1)$.** Let $A > 0$ and let $q^t$ be the profile after
$t$ rounds in which every firm $i$ moves at the same time to
$\max(0, A - \tfrac12 \sum_{j \ne i} q_j)$. Then:

1. for $n = 2$ firms and every real start $q^0$, every firm $i$ and every $t$,
   $|q^t_i - 2A/3| \le 2^{-t} \max(|q^0_1 - 2A/3|, |q^0_2 - 2A/3|)$;
2. for $n \ge 3$ firms, $q^* = 2A/(n + 1)$ and a start where all firms choose the same output
   $q^* + \varepsilon$ with $\varepsilon \ne 0$ and $\varepsilon \ge -q^*$: for every $t$ and every
   firm $i$, $|q^t_i - q^*| \ge \min(|\varepsilon|, q^*)$.

Source: in substance, for the linear adjustment, the stability for two firms, the oscillation of
constant size for three firms and the instability for more firms are in R. D. Theocharis, *On the
stability of the Cournot solution on the oligopoly problem*, Review of Economic Studies 27 (1960).
Derived here: the statements for best responses cut at $0$ and the constants. -/
theorem bestResponse_iterate {A : ℝ} (hA : 0 < A) :
    (∀ (q : Fin 2 → ℝ) (t : ℕ) (i : Fin 2), |(bestResponse A)^[t] q i - eqOutput 2 A| ≤
      (1 / 2) ^ t * max |q 0 - eqOutput 2 A| |q 1 - eqOutput 2 A|) ∧
    (3 ≤ n → ∀ ε : ℝ, ε ≠ 0 → -eqOutput n A ≤ ε → ∀ (t : ℕ) (i : Fin n),
      min |ε| (eqOutput n A) ≤
        |(bestResponse A)^[t] (fun _ => eqOutput n A + ε) i - eqOutput n A|) := by
  refine ⟨fun q t i => ?_, fun hn ε hε hεlo t i => ?_⟩
  · -- two firms: a contraction by one half
    set qs := eqOutput 2 A with hqs
    have hqs0 : 0 ≤ qs := by rw [hqs, eqOutput]; positivity
    have hfix : qs = max 0 (A - qs / 2) := by
      rw [max_eq_right (by have := eqOutput_eq 2 A; push_cast at this; linarith)]
      have := eqOutput_eq 2 A
      push_cast at this
      linarith
    have hstep : ∀ p : Fin 2 → ℝ, max |bestResponse A p 0 - qs| |bestResponse A p 1 - qs| ≤
        1 / 2 * max |p 0 - qs| |p 1 - qs| := by
      intro p
      have h0 : |bestResponse A p 0 - qs| ≤ 1 / 2 * |p 1 - qs| := by
        simp only [bestResponse, Fin.sum_univ_two]
        conv_lhs => rw [hfix]
        calc |max 0 (A - (p 0 + p 1 - p 0) / 2) - max 0 (A - qs / 2)|
            ≤ |A - (p 0 + p 1 - p 0) / 2 - (A - qs / 2)| := by
              rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
          _ = 1 / 2 * |p 1 - qs| := by
            rw [show A - (p 0 + p 1 - p 0) / 2 - (A - qs / 2) = -(1 / 2) * (p 1 - qs) by ring,
              abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : |bestResponse A p 1 - qs| ≤ 1 / 2 * |p 0 - qs| := by
        simp only [bestResponse, Fin.sum_univ_two]
        conv_lhs => rw [hfix]
        calc |max 0 (A - (p 0 + p 1 - p 1) / 2) - max 0 (A - qs / 2)|
            ≤ |A - (p 0 + p 1 - p 1) / 2 - (A - qs / 2)| := by
              rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
          _ = 1 / 2 * |p 0 - qs| := by
            rw [show A - (p 0 + p 1 - p 1) / 2 - (A - qs / 2) = -(1 / 2) * (p 0 - qs) by ring,
              abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [max_le_iff]
      constructor
      · exact h0.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      · exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have hiter : ∀ t, max |(bestResponse A)^[t] q 0 - qs| |(bestResponse A)^[t] q 1 - qs| ≤
        (1 / 2) ^ t * max |q 0 - qs| |q 1 - qs| := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        calc _ ≤ 1 / 2 * max |(bestResponse A)^[t] q 0 - qs| |(bestResponse A)^[t] q 1 - qs| :=
              hstep _
          _ ≤ 1 / 2 * ((1 / 2) ^ t * max |q 0 - qs| |q 1 - qs|) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2) ^ (t + 1) * max |q 0 - qs| |q 1 - qs| := by ring
    fin_cases i
    · exact (le_max_left _ _).trans (hiter t)
    · exact (le_max_right _ _).trans (hiter t)
  · -- at least three firms, from a common output: the distance never shrinks below `δ`
    set qs := eqOutput n A with hqs
    have hqs0 : 0 < qs := by rw [hqs, eqOutput]; positivity
    set δ := min |ε| qs with hδ
    have hδ0 : 0 < δ := lt_min (abs_pos.2 hε) hqs0
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hcommon : ∀ e : ℝ, bestResponse A (fun _ : Fin n => qs + e) =
        fun _ => qs + max (-qs) (-(((n : ℝ) - 1) / 2) * e) := by
      intro e
      funext j
      simp only [bestResponse, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h := eqOutput_eq n A
      rw [← hqs] at h
      rw [show A - (n * (qs + e) - (qs + e)) / 2 = qs + -(((n : ℝ) - 1) / 2) * e by
        linear_combination h, ← max_add_add_left, show qs + -qs = 0 by ring]
    have hinv : ∀ t, ∃ e : ℝ,
        (bestResponse A)^[t] (fun _ : Fin n => qs + ε) = (fun _ : Fin n => qs + e) ∧
        -qs ≤ e ∧ δ ≤ |e| := by
      intro t
      induction t with
      | zero => exact ⟨ε, rfl, hεlo, min_le_left _ _⟩
      | succ t ih =>
        obtain ⟨e, he, helo, hδe⟩ := ih
        refine ⟨max (-qs) (-(((n : ℝ) - 1) / 2) * e), ?_, le_max_left _ _, ?_⟩
        · rw [Function.iterate_succ_apply', he, hcommon]
        · rcases lt_or_ge e 0 with hneg | hpos
          · -- a negative deviation becomes a positive one of at least the same size
            have hbig : -qs ≤ -(((n : ℝ) - 1) / 2) * e := by nlinarith
            rw [max_eq_right hbig]
            have hpos2 : 0 ≤ -(((n : ℝ) - 1) / 2) * e := by nlinarith
            rw [abs_of_nonneg hpos2]
            rw [abs_of_neg hneg] at hδe
            nlinarith
          · have hpos' : 0 < e := by
              rcases hpos.lt_or_eq with h | h
              · exact h
              · rw [← h, abs_zero] at hδe; linarith
            have hval : max (-qs) (-(((n : ℝ) - 1) / 2) * e) =
                -min qs ((((n : ℝ) - 1) / 2) * e) := by
              rw [neg_mul, max_neg_neg]
            rw [hval, abs_neg, abs_of_nonneg (le_min hqs0.le (by nlinarith))]
            rw [abs_of_pos hpos'] at hδe
            refine le_min (min_le_right _ _) ?_
            nlinarith
    obtain ⟨e, he, -, hδe⟩ := hinv t
    rw [he]
    simpa using hδe

end MathlibExt.Economics.Cournot.Adjustment
