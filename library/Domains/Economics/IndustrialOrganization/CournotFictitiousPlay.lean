/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.CournotAdjustment
import Mathlib.Tactic

/-!
# Fictitious play in a linear Cournot market

In a linear Cournot market with $n \ge 1$ firms, best replies over all real outputs, a negative
output allowed, every firm plays in each round its best reply to the average of all the past plays:
fictitious play. With price $a - b \sum_j q_j$, unit cost $c$, $b > 0$ and $A = (a - c)/(2b)$, the
best reply of firm $i$ to the outputs $p$ of the others is $A - \tfrac12 \sum_{j \ne i} p_j$
(`Adjustment.linearResponse`), and every firm producing $q^* = 2A/(n + 1)$ (`Adjustment.eqOutput`)
is the equilibrium. A run is a sequence of profiles $q_0, q_1, \dots$ in which $q_{t+1}$ is the
profile of best replies to the average $\bar q_t = \frac{1}{t+1} \sum_{s \le t} q_s$; there is no
new definition.

The outputs have a closed form, and every output converges to $q^*$, for every number $n \ge 1$ of
firms and every start. The difference of two outputs is multiplied after $t + 1$ rounds by $P_t/2$,
where $P_t = \prod_{s < t} (s + 3/2)/(s + 2)$ lies between $1/\sqrt{t + 1}$ and
$\sqrt{2/(t + 2)}$; by these two bounds the differences decay like $t^{-1/2}$. For an odd number of
firms that start from equal outputs, the run is at the equilibrium from round $(n + 1)/2$ on.

For simultaneous best replies to the outputs of the previous round, `CournotAdjustment` states in
`Adjustment.linearResponse_iterate` that every output converges to $q^*$ from every start for
$n \le 2$, and that for $n \ge 3$ the total never comes closer to $n q^*$ than at the start and does
not converge unless it starts at $n q^*$. Replying to the average of the past instead makes every
run converge.

* `play_eq`: the closed form of the outputs.
* `tendsto_play`: the convergence to $q^*$ for every $n \ge 1$ and every start.
* `play_sub_play`, `prod_bounds`: the differences of outputs and the bounds on their factor.
* `play_eq_eqOutput_of_odd`: odd $n$ and equal starts reach $q^*$ in $(n + 1)/2$ rounds.

**Reading.** With three firms and $A = 1/2$, the equilibrium output is $q^* = 1/4$. From the output
$0.7$ for every firm, the plays are $0.7$, then $-0.2$, then $1/4$ from the second round on.
-/

@[expose] public section

namespace MathlibExt.Economics.Cournot.FictitiousPlay

open Finset Filter Topology

variable {n : ℕ} {A : ℝ} {q : ℕ → Fin n → ℝ}

-- A sequence that moves to `κ` times the average of its past values: its partial sums and its
-- values in closed form.
private theorem avg_rec {x : ℕ → ℝ} {κ : ℝ}
    (hx : ∀ t : ℕ, x (t + 1) = κ * ((t + 1 : ℝ)⁻¹ * ∑ s ∈ range (t + 1), x s)) (t : ℕ) :
    ∑ s ∈ range (t + 1), x s = (t + 1) * (∏ s ∈ range t, ((s : ℝ) + 1 + κ) / (s + 2)) * x 0 ∧
      x (t + 1) = κ * (∏ s ∈ range t, ((s : ℝ) + 1 + κ) / (s + 2)) * x 0 := by
  have hS : ∀ t : ℕ, ∑ s ∈ range (t + 1), x s =
      (t + 1) * (∏ s ∈ range t, ((s : ℝ) + 1 + κ) / (s + 2)) * x 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, ih, hx t, ih, prod_range_succ]
      push_cast
      have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  refine ⟨hS t, ?_⟩
  rw [hx t, hS t]
  have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp

-- The run in coordinates: every firm best replies to the average of the past plays.
private theorem play_succ (hq : ∀ t : ℕ, q (t + 1) =
      Adjustment.linearResponse A ((t + 1 : ℝ)⁻¹ • ∑ s ∈ range (t + 1), q s)) (t : ℕ) (i : Fin n) :
    q (t + 1) i = A - (∑ j, (t + 1 : ℝ)⁻¹ * ∑ s ∈ range (t + 1), q s j -
      (t + 1 : ℝ)⁻¹ * ∑ s ∈ range (t + 1), q s i) / 2 := by
  rw [hq t]
  simp [Adjustment.linearResponse, Finset.sum_apply, Pi.smul_apply]

-- The deviation of the total output from `n q*` moves to `-(n - 1)/2` times its average.
private theorem total_rec (hq : ∀ t : ℕ, q (t + 1) =
      Adjustment.linearResponse A ((t + 1 : ℝ)⁻¹ • ∑ s ∈ range (t + 1), q s)) (t : ℕ) :
    ∑ j, q (t + 1) j - n * Adjustment.eqOutput n A = -((n : ℝ) - 1) / 2 *
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ range (t + 1), (∑ j, q s j - n * Adjustment.eqOutput n A)) := by
  simp only [play_succ hq t]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm (s := range (t + 1))]
  rw [Adjustment.eqOutput]
  have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  push_cast
  ring

-- The difference of two outputs moves to `1/2` times its average.
private theorem diff_rec (hq : ∀ t : ℕ, q (t + 1) =
      Adjustment.linearResponse A ((t + 1 : ℝ)⁻¹ • ∑ s ∈ range (t + 1), q s)) (i j : Fin n)
    (t : ℕ) :
    q (t + 1) i - q (t + 1) j =
      1 / 2 * ((t + 1 : ℝ)⁻¹ * ∑ s ∈ range (t + 1), (q s i - q s j)) := by
  rw [play_succ hq t i, play_succ hq t j, sum_sub_distrib]
  ring

/-- **For $n \ge 1$ firms with best replies over all real outputs, in every run of fictitious play
of the linear Cournot market the difference of the outputs of two firms after $t + 1$ rounds is
$P_t/2$ times their difference at the start, with $P_t = \prod_{s < t} (s + 3/2)/(s + 2)$.** Here
$q_0, q_1, \dots$ is a run of fictitious play: in every round $t$ each firm $i$ plays its best reply
over all real outputs, $A - \tfrac12 \sum_{j \ne i} \bar q_t(j)$, to the average
$\bar q_t = \frac{1}{t+1} \sum_{s \le t} q_s$ of the past plays, and $q^* = 2A/(n + 1)$. For $n = 0$
there is no firm and nothing to prove.

Source: derived here. -/
theorem play_sub_play (hq : ∀ t : ℕ, q (t + 1) =
      Adjustment.linearResponse A ((t + 1 : ℝ)⁻¹ • ∑ s ∈ range (t + 1), q s)) (t : ℕ)
    (i j : Fin n) :
    q (t + 1) i - q (t + 1) j =
      (∏ s ∈ range t, (s + 3 / 2 : ℝ) / (s + 2)) / 2 * (q 0 i - q 0 j) := by
  have h := (avg_rec (x := fun t => q t i - q t j) (κ := 1 / 2) (diff_rec hq i j) t).2
  rw [h]
  have : ∀ s ∈ range t, ((s : ℝ) + 1 + 1 / 2) / (s + 2) = (s + 3 / 2) / (s + 2) := by
    intro s _
    ring_nf
  rw [prod_congr rfl this]
  ring

/-- **For $n \ge 1$ firms with best replies over all real outputs, every run of fictitious play of
the linear Cournot market has outputs in closed form, for every start.** Here $q_0, q_1, \dots$ is a
run of fictitious play: in every round $t$ each firm $i$ plays its best reply over all real outputs,
$A - \tfrac12 \sum_{j \ne i} \bar q_t(j)$, to the average
$\bar q_t = \frac{1}{t+1} \sum_{s \le t} q_s$ of the past plays, and $q^* = 2A/(n + 1)$. After
$t + 1$ rounds the output of firm $i$ is
$q^* - \frac{n - 1}{2n} Q_t (T_0 - n q^*) + \frac{P_t}{2} (q_0(i) - T_0/n)$, where $T_0$ is the
total output at the start, $Q_t = \prod_{s < t} (s + (3 - n)/2)/(s + 2)$ and
$P_t = \prod_{s < t} (s + 3/2)/(s + 2)$.

Source: derived here. -/
theorem play_eq (hq : ∀ t : ℕ, q (t + 1) =
      Adjustment.linearResponse A ((t + 1 : ℝ)⁻¹ • ∑ s ∈ range (t + 1), q s)) (t : ℕ) (i : Fin n) :
    q (t + 1) i = Adjustment.eqOutput n A
      - ((n : ℝ) - 1) / (2 * n) * (∏ s ∈ range t, (s + (3 - n : ℝ) / 2) / (s + 2))
          * (∑ j, q 0 j - n * Adjustment.eqOutput n A)
      + (∏ s ∈ range t, (s + 3 / 2 : ℝ) / (s + 2)) / 2 * (q 0 i - (∑ j, q 0 j) / n) := by
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    positivity
  have hT := (avg_rec (x := fun t => ∑ j, q t j - n * Adjustment.eqOutput n A)
    (κ := -((n : ℝ) - 1) / 2) (total_rec hq) t).2
  have hc : ∀ s ∈ range t, ((s : ℝ) + 1 + -((n : ℝ) - 1) / 2) / (s + 2) =
      (s + (3 - n : ℝ) / 2) / (s + 2) := by
    intro s _
    ring_nf
  rw [prod_congr rfl hc] at hT
  -- the output of `i` is the mean output plus its difference with the mean
  have hmean : q (t + 1) i = (∑ j, q (t + 1) j) / n + (∑ j, (q (t + 1) i - q (t + 1) j)) / n := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hmean]
  simp only [play_sub_play hq t i]
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT' : ∑ j, q (t + 1) j = n * Adjustment.eqOutput n A +
      -((n : ℝ) - 1) / 2 * (∏ s ∈ range t, (s + (3 - n : ℝ) / 2) / (s + 2)) *
        (∑ j, q 0 j - n * Adjustment.eqOutput n A) := by
    linarith
  rw [hT']
  field_simp
  ring

/-- **For every $t$, the factor $P_t = \prod_{s < t} (s + 3/2)/(s + 2)$ of the differences of
outputs lies between $1/\sqrt{t + 1}$ and $\sqrt{2/(t + 2)}$**, with equality at $t = 0$, where
$P_0 = 1$. By these two bounds the differences of outputs in fictitious play decay like $t^{-1/2}$.

Source: derived here. -/
theorem prod_bounds (t : ℕ) :
    1 / √(t + 1) ≤ ∏ s ∈ range t, (s + 3 / 2 : ℝ) / (s + 2) ∧
      ∏ s ∈ range t, (s + 3 / 2 : ℝ) / (s + 2) ≤ √(2 / (t + 2)) := by
  set P : ℕ → ℝ := fun t => ∏ s ∈ range t, (s + 3 / 2 : ℝ) / (s + 2) with hP
  have hpos : ∀ t, 0 < P t := fun t => prod_pos fun s _ => by positivity
  have hsq : ∀ t : ℕ, 1 / ((t : ℝ) + 1) ≤ P t ^ 2 ∧ P t ^ 2 ≤ 2 / ((t : ℝ) + 2) := by
    intro t
    induction t with
    | zero => simp [hP]
    | succ t ih =>
      have hstep : P (t + 1) = P t * ((t + 3 / 2 : ℝ) / (t + 2)) := by
        simp only [hP, prod_range_succ]
      rw [hstep, mul_pow]
      obtain ⟨h1, h2⟩ := ih
      have ht : (0 : ℝ) ≤ t := t.cast_nonneg
      have hr : 0 ≤ ((t + 3 / 2 : ℝ) / (t + 2)) ^ 2 := by positivity
      push_cast
      constructor
      · calc 1 / ((t : ℝ) + 1 + 1) ≤ 1 / ((t : ℝ) + 1) * ((t + 3 / 2 : ℝ) / (t + 2)) ^ 2 := by
              rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
          _ ≤ P t ^ 2 * ((t + 3 / 2 : ℝ) / (t + 2)) ^ 2 := mul_le_mul_of_nonneg_right h1 hr
      · calc P t ^ 2 * ((t + 3 / 2 : ℝ) / (t + 2)) ^ 2
            ≤ 2 / ((t : ℝ) + 2) * ((t + 3 / 2 : ℝ) / (t + 2)) ^ 2 :=
              mul_le_mul_of_nonneg_right h2 hr
          _ ≤ 2 / ((t : ℝ) + 1 + 2) := by
              rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
  obtain ⟨h1, h2⟩ := hsq t
  constructor
  · calc 1 / √((t : ℝ) + 1) = √(1 / ((t : ℝ) + 1)) := by rw [Real.sqrt_div' _ (by positivity),
          Real.sqrt_one]
      _ ≤ √(P t ^ 2) := Real.sqrt_le_sqrt h1
      _ = P t := Real.sqrt_sq (hpos t).le
  · calc P t = √(P t ^ 2) := (Real.sqrt_sq (hpos t).le).symm
      _ ≤ √(2 / ((t : ℝ) + 2)) := Real.sqrt_le_sqrt h2

-- The product for the differences tends to `0`.
private theorem tendsto_prod_diff :
    Tendsto (fun t : ℕ => ∏ s ∈ range t, (s + 3 / 2 : ℝ) / (s + 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℕ => √(2 / ((t : ℝ) + 2))) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℕ => 2 / ((t : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h' := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at h'
    exact h'
  refine squeeze_zero (fun t => (prod_pos fun s _ => by positivity).le) (fun t => ?_) hlim
  exact (prod_bounds t).2

-- The product for the total output tends to `0` for every number `n ≥ 1` of firms.
private theorem tendsto_prod_total (hn : 1 ≤ n) :
    Tendsto (fun t : ℕ => ∏ s ∈ range t, (s + (3 - n : ℝ) / 2) / (s + 2)) atTop (𝓝 0) := by
  set Q : ℕ → ℝ := fun t => ∏ s ∈ range t, (s + (3 - n : ℝ) / 2) / (s + 2) with hQ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hstep : ∀ t ≥ n, |Q (t + 1)| * ((t + 1 : ℕ) + 1 : ℝ) ≤ |Q t| * ((t : ℝ) + 1) := by
    intro t ht
    have ht' : (n : ℝ) ≤ t := by exact_mod_cast ht
    have hq1 : Q (t + 1) = Q t * ((t + (3 - n : ℝ) / 2) / (t + 2)) := by
      simp only [hQ, prod_range_succ]
    have hr : 0 ≤ (t + (3 - n : ℝ) / 2) / (t + 2) := by
      apply div_nonneg _ (by positivity)
      linarith
    rw [hq1, abs_mul, abs_of_nonneg hr]
    push_cast
    have h2 : (0 : ℝ) < t + 2 := by positivity
    rw [mul_assoc, show (t + (3 - n : ℝ) / 2) / (t + 2) * (t + 1 + 1) = t + (3 - n : ℝ) / 2 by
      field_simp; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hbound : ∀ t ≥ n, |Q t| * ((t : ℝ) + 1) ≤ |Q n| * ((n : ℝ) + 1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact (hstep t ht).trans ih
  have hK : Tendsto (fun t : ℕ => |Q n| * ((n : ℝ) + 1) / ((t : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hK
  filter_upwards [eventually_ge_atTop n] with t ht
  rw [Real.norm_eq_abs, le_div_iff₀ (by positivity)]
  exact hbound t ht

/-- **For $n \ge 1$ firms with best replies over all real outputs, in every run of fictitious play
of the linear Cournot market every output converges to the equilibrium output $q^* = 2A/(n + 1)$,
for every number of firms and every start.** Here $q_0, q_1, \dots$ is a run of fictitious play: in
every round $t$ each firm $i$ plays its best reply over all real outputs,
$A - \tfrac12 \sum_{j \ne i} \bar q_t(j)$, to the average
$\bar q_t = \frac{1}{t+1} \sum_{s \le t} q_s$ of the past plays, and $q^* = 2A/(n + 1)$.

Source: derived here. -/
theorem tendsto_play (hq : ∀ t : ℕ, q (t + 1) =
      Adjustment.linearResponse A ((t + 1 : ℝ)⁻¹ • ∑ s ∈ range (t + 1), q s)) (i : Fin n) :
    Tendsto (fun t => q t i) atTop (𝓝 (Adjustment.eqOutput n A)) := by
  have hn : 1 ≤ n := Fin.pos i
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [play_eq hq _ i]
  have h := ((tendsto_const_nhds (x := Adjustment.eqOutput n A)).sub
    (((tendsto_const_nhds (x := ((n : ℝ) - 1) / (2 * n))).mul (tendsto_prod_total hn)).mul
      (tendsto_const_nhds (x := ∑ j, q 0 j - n * Adjustment.eqOutput n A)))).add
    ((tendsto_prod_diff.div_const 2).mul (tendsto_const_nhds (x := q 0 i - (∑ j, q 0 j) / n)))
  simpa using h

/-- **For an odd number $n$ of firms with best replies over all real outputs, in every run of
fictitious play of the linear Cournot market from equal outputs, every firm produces the equilibrium
output $q^* = 2A/(n + 1)$ from round $(n + 1)/2$ on.** Here $q_0, q_1, \dots$ is a run of fictitious
play: in every round $t$ each firm $i$ plays its best reply over all real outputs,
$A - \tfrac12 \sum_{j \ne i} \bar q_t(j)$, to the average
$\bar q_t = \frac{1}{t+1} \sum_{s \le t} q_s$ of the past plays, and $q^* = 2A/(n + 1)$. For one
firm the run is at $q^* = A$ from the first round on.

Source: derived here. -/
theorem play_eq_eqOutput_of_odd (hq : ∀ t : ℕ, q (t + 1) =
      Adjustment.linearResponse A ((t + 1 : ℝ)⁻¹ • ∑ s ∈ range (t + 1), q s)) (hn : Odd n)
    (h0 : ∀ i j, q 0 i = q 0 j) {t : ℕ} (ht : (n + 1) / 2 ≤ t) :
    q t = fun _ => Adjustment.eqOutput n A := by
  funext i
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have htm : m ≤ t := by omega
  rw [play_eq hq t i]
  set N : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hN
  set Qp := ∏ s ∈ range t, ((s : ℝ) + (3 - N) / 2) / (s + 2) with hQp
  set Pp := ∏ s ∈ range t, ((s : ℝ) + 3 / 2) / (s + 2) with hPp
  have hN0 : N ≠ 0 := by
    rw [hN]
    positivity
  have hmean : q 0 i - (∑ j, q 0 j) / N = 0 := by
    simp only [fun j => h0 j i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hzero : (N - 1) * Qp = 0 := by
    rcases m with _ | k
    · simp [hN]
    · refine mul_eq_zero_of_right _ (prod_eq_zero (i := k) (mem_range.2 (by omega)) ?_)
      rw [hN]
      push_cast
      ring
  linear_combination (-(∑ j, q 0 j - N * Adjustment.eqOutput (2 * m + 1) A) / (2 * N)) * hzero +
    (Pp / 2) * hmean

end MathlibExt.Economics.Cournot.FictitiousPlay
