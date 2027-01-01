/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.CournotAdjustment
public import Mathlib.Analysis.Calculus.Deriv.Basic
import PhyslibExt.EarthScience.ScalarPotentials
import Mathlib.Tactic

/-!
# Gradient play and partial adjustment in a linear Cournot market

In a linear Cournot market with $n \ge 1$ firms, outputs over all reals, a negative output allowed,
every firm moves in each round along the gradient of its own profit, all firms at the same time.
With price $a - b \sum_j q_j$, unit cost $c$ and $b \ne 0$, the derivative of the profit
$x(a - b(x + r)) - cx$ (`Cournot.profit`) at the output $x$ of a firm whose rivals produce $r$ is
$a - c - br - 2bx$. So the step $\eta$ along the gradient moves every firm the share
$\kappa = 2b\eta$ of the way from its output to $A - \tfrac12 \sum_{j \ne i} q_j$, with
$A = (a - c)/(2b)$ (`Adjustment.linearResponse`), its best reply when $b > 0$. For $b > 0$ the
equilibrium output is $q^* = 2A/(n + 1)$ (`Adjustment.eqOutput`). A run is given by its equation;
there is no new definition.

In each round the deviation of the total output from $n q^*$ is multiplied by
$1 - \kappa (n + 1)/2$, and the difference of two outputs by $1 - \kappa/2$. Every output converges
to $q^*$ from every start when $0 < \kappa (n + 1) < 4$, which for gradient play is
$0 < \eta b (n + 1) < 2$. Otherwise the outputs do not converge to $q^*$ from equal outputs
$q^* + \varepsilon$ with $\varepsilon \ne 0$. So for every number of firms a slow enough adjustment
converges.

The speed $\kappa = 1$ is the simultaneous best reply of `CournotAdjustment`, whose
`Adjustment.linearResponse_iterate` states that every output converges to $q^*$ from every start
for $n \le 2$, and that for $n \ge 3$ the total never comes closer to $n q^*$ than at the start and
does not converge unless it starts at $n q^*$.

* `hasDerivAt_profit`, `gradientStep_eq`: the gradient of the profit and the gradient step as a
  partial adjustment of speed $\kappa = 2b\eta$.
* `play_eq`: the closed form of the outputs.
* `tendsto_play`: the convergence for $0 < \kappa (n + 1) < 4$.
* `not_tendsto_play`: no convergence from equal outputs $q^* + \varepsilon$, $\varepsilon \ne 0$,
  otherwise.

**Reading.** With three firms and $A = 1/2$, the equilibrium output is $q^* = 1/4$. At the speed
$\kappa = 1/2$ the total output reaches $3/4$ after one round from every start, and from equal
outputs every firm produces $1/4$ after one round. At the speed $\kappa = 1$ the outputs
$1/4 + \varepsilon$ alternate with $1/4 - \varepsilon$.
-/

@[expose] public section

namespace MathlibExt.Economics.Cournot.GradientPlay

open Finset Filter Topology

variable {n : ℕ} {A κ : ℝ} {q : ℕ → Fin n → ℝ}

/-- **For a firm of a linear Cournot market with $n \ge 1$ firms, outputs over all reals, the profit
$x(a - b(x + r)) - cx$ at the output $x$, when the other firms produce $r$ in total, has the
derivative $a - c - br - 2bx$, for all real $a$, $b$, $c$, $r$ and $x$.** Here the price is
$a - b(x + r)$ and the unit cost is $c$. The profit is a quadratic polynomial in $x$, and the
formula is a case of the derivative of a quadratic polynomial.

Source: derived here. -/
theorem hasDerivAt_profit (a b c r x : ℝ) :
    HasDerivAt (fun y => profit a b c y r) (a - c - b * r - 2 * b * x) x := by
  convert EarthScience.quadratic_hasDerivAt (-b) (a - c - b * r) 0 x using 1
  · funext y
    simp only [profit]
    ring
  · ring

/-- **For a linear Cournot market with $n \ge 1$ firms, outputs over all reals, and $b \ne 0$, the
step $\eta$ along the gradient of its own profit moves every firm the share $\kappa = 2b\eta$ of
the way to $A - \tfrac12 \sum_{j \ne i} p_j$, with $A = (a - c)/(2b)$, its best reply when
$b > 0$.** Here the
outputs are $p_1, \dots, p_n$, the price is $a - b \sum_j p_j$, the unit cost is $c$, and the
gradient is the derivative $a - c - b \sum_{j \ne i} p_j - 2b p_i$ of the profit of firm $i$.

Source: derived here. -/
theorem gradientStep_eq {a b c : ℝ} (hb : b ≠ 0) (η : ℝ) (p : Fin n → ℝ) (i : Fin n) :
    p i + η * (a - c - b * (∑ j, p j - p i) - 2 * b * p i) =
      (1 - 2 * b * η) * p i + 2 * b * η * Adjustment.linearResponse ((a - c) / (2 * b)) p i := by
  simp only [Adjustment.linearResponse]
  field_simp
  ring

-- One step of the run in coordinates.
private theorem play_succ
    (hq : ∀ t : ℕ, q (t + 1) = (1 - κ) • q t + κ • Adjustment.linearResponse A (q t))
    (t : ℕ) (i : Fin n) :
    q (t + 1) i = (1 - κ) * q t i + κ * (A - (∑ j, q t j - q t i) / 2) := by
  rw [hq t]
  simp [Adjustment.linearResponse]

-- The deviation of the total output from `n q*` is multiplied by `1 - κ (n + 1) / 2`.
private theorem total_succ
    (hq : ∀ t : ℕ, q (t + 1) = (1 - κ) • q t + κ • Adjustment.linearResponse A (q t))
    (t : ℕ) :
    ∑ j, q (t + 1) j - n * Adjustment.eqOutput n A =
      (1 - κ * (n + 1) / 2) * (∑ j, q t j - n * Adjustment.eqOutput n A) := by
  simp only [play_succ hq t]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sum_div, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Adjustment.eqOutput]
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

-- The difference of two outputs is multiplied by `1 - κ / 2`.
private theorem diff_succ
    (hq : ∀ t : ℕ, q (t + 1) = (1 - κ) • q t + κ • Adjustment.linearResponse A (q t))
    (t : ℕ) (i j : Fin n) :
    q (t + 1) i - q (t + 1) j = (1 - κ / 2) * (q t i - q t j) := by
  rw [play_succ hq t i, play_succ hq t j]
  ring

/-- **For a linear Cournot market with $n \ge 1$ firms, outputs over all reals, and every speed
$\kappa$, the outputs of partial adjustment, which for $\kappa = 2b\eta$ is gradient play with step
$\eta$, are
$q_t(i) = q^* + (1 - \kappa (n + 1)/2)^t (T_0/n - q^*) + (1 - \kappa/2)^t (q_0(i) - T_0/n)$, for
every start.** Here $A$ is a real number, $q^* = 2A/(n + 1)$, and in every round each firm $i$ moves
to $(1 - \kappa) q_t(i) + \kappa (A - \tfrac12 \sum_{j \ne i} q_t(j))$, the share $\kappa$ of the
way to $A - \tfrac12 \sum_{j \ne i} q_t(j)$. For $b > 0$ and $A = (a - c)/(2b)$ this is the way to
its best reply over all real outputs, and for $b \ne 0$ and $\kappa = 2b\eta$ the move is the step
$\eta$ along the gradient of its profit. The number $T_0$ is the total output at the start.

Source: derived here. -/
theorem play_eq
    (hq : ∀ t : ℕ, q (t + 1) = (1 - κ) • q t + κ • Adjustment.linearResponse A (q t))
    (t : ℕ) (i : Fin n) :
    q t i = Adjustment.eqOutput n A
      + (1 - κ * (n + 1) / 2) ^ t * ((∑ j, q 0 j) / n - Adjustment.eqOutput n A)
      + (1 - κ / 2) ^ t * (q 0 i - (∑ j, q 0 j) / n) := by
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    positivity
  have hT : ∀ t, ∑ j, q t j - n * Adjustment.eqOutput n A =
      (1 - κ * (n + 1) / 2) ^ t * (∑ j, q 0 j - n * Adjustment.eqOutput n A) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [total_succ hq t, ih, pow_succ]; ring
  have hD : ∀ t j, q t i - q t j = (1 - κ / 2) ^ t * (q 0 i - q 0 j) := by
    intro t j
    induction t with
    | zero => simp
    | succ t ih => rw [diff_succ hq t, ih, pow_succ]; ring
  have hmean : q t i = (∑ j, q t j) / n + (∑ j, (q t i - q t j)) / n := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hmean]
  simp only [hD t]
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT' : ∑ j, q t j = n * Adjustment.eqOutput n A +
      (1 - κ * (n + 1) / 2) ^ t * (∑ j, q 0 j - n * Adjustment.eqOutput n A) := by
    linarith [hT t]
  rw [hT']
  field_simp

/-- **For a linear Cournot market with $n \ge 1$ firms, outputs over all reals, and a speed $\kappa$
with $0 < \kappa (n + 1) < 4$, every output of partial adjustment converges to $q^*$ from every
start; for gradient play, with $\kappa = 2b\eta$, the condition is $0 < \eta b (n + 1) < 2$.** Here
$A$ is a real number, $q^* = 2A/(n + 1)$, and in every round each firm $i$ moves to
$(1 - \kappa) q_t(i) + \kappa (A - \tfrac12 \sum_{j \ne i} q_t(j))$, the share $\kappa$ of the way
to $A - \tfrac12 \sum_{j \ne i} q_t(j)$. For $b > 0$ and $A = (a - c)/(2b)$ this is the way to its
best reply over all real outputs, and for $b \ne 0$ and $\kappa = 2b\eta$ the move is the step
$\eta$ along the gradient of its profit.

Source: derived here. -/
theorem tendsto_play
    (hq : ∀ t : ℕ, q (t + 1) = (1 - κ) • q t + κ • Adjustment.linearResponse A (q t))
    (hκ : 0 < κ) (hκn : κ * (n + 1) < 4) (i : Fin n) :
    Tendsto (fun t => q t i) atTop (𝓝 (Adjustment.eqOutput n A)) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos i
  have h1 : |1 - κ * (n + 1) / 2| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have h2 : |1 - κ / 2| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  rw [show (fun t => q t i) = fun t => Adjustment.eqOutput n A
      + (1 - κ * (n + 1) / 2) ^ t * ((∑ j, q 0 j) / n - Adjustment.eqOutput n A)
      + (1 - κ / 2) ^ t * (q 0 i - (∑ j, q 0 j) / n) from funext fun t => play_eq hq t i]
  have h := ((tendsto_const_nhds (x := Adjustment.eqOutput n A)).add
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one h1).mul
      (tendsto_const_nhds (x := (∑ j, q 0 j) / n - Adjustment.eqOutput n A)))).add
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one h2).mul
      (tendsto_const_nhds (x := q 0 i - (∑ j, q 0 j) / n)))
  simpa using h

/-- **For a linear Cournot market with $n \ge 1$ firms, outputs over all reals, and a speed $\kappa$
with $\kappa \le 0$ or $\kappa (n + 1) \ge 4$, partial adjustment from equal outputs
$q^* + \varepsilon$ with $\varepsilon \ne 0$ does not converge to $q^*$; for gradient play the speed
is $\kappa = 2b\eta$.** Here $A$ is a real number, $q^* = 2A/(n + 1)$, and in every round each firm
$i$ moves to $(1 - \kappa) q_t(i) + \kappa (A - \tfrac12 \sum_{j \ne i} q_t(j))$, the share $\kappa$
of the way to $A - \tfrac12 \sum_{j \ne i} q_t(j)$. For $b > 0$ and $A = (a - c)/(2b)$ this is the
way to its best reply over all real outputs, and for $b \ne 0$ and $\kappa = 2b\eta$ the move is the
step $\eta$ along the gradient of its profit. Every output then stays at distance at least
$|\varepsilon|$ from $q^*$.

Source: derived here. -/
theorem not_tendsto_play
    (hq : ∀ t : ℕ, q (t + 1) = (1 - κ) • q t + κ • Adjustment.linearResponse A (q t))
    (hκ : κ ≤ 0 ∨ 4 ≤ κ * (n + 1)) {ε : ℝ} (hε : ε ≠ 0)
    (h0 : ∀ i, q 0 i = Adjustment.eqOutput n A + ε) (i : Fin n) :
    ¬ Tendsto (fun t => q t i) atTop (𝓝 (Adjustment.eqOutput n A)) := by
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    positivity
  have hsum : (∑ j, q 0 j) / n = Adjustment.eqOutput n A + ε := by
    simp only [h0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hval : ∀ t, q t i - Adjustment.eqOutput n A = (1 - κ * (n + 1) / 2) ^ t * ε := by
    intro t
    rw [play_eq hq t i, hsum, h0 i]
    ring
  have hge : 1 ≤ |1 - κ * (n + 1) / 2| := by
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    rcases hκ with h | h
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · rw [abs_of_nonpos (by nlinarith)]
      nlinarith
  intro hlim
  have hlim' : Tendsto (fun t => q t i - Adjustment.eqOutput n A) atTop (𝓝 0) := by
    simpa using hlim.sub_const (Adjustment.eqOutput n A)
  have hbound : ∀ t, |ε| ≤ |q t i - Adjustment.eqOutput n A| := by
    intro t
    rw [hval t, abs_mul, abs_pow]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hge)
  have hpos : 0 < |ε| := abs_pos.2 hε
  have habs : Tendsto (fun t => |q t i - Adjustment.eqOutput n A|) atTop (𝓝 0) := by
    simpa using hlim'.abs
  obtain ⟨t, ht⟩ := (habs.eventually (gt_mem_nhds hpos)).exists
  exact absurd (hbound t) (not_le.2 ht)

end MathlibExt.Economics.Cournot.GradientPlay
