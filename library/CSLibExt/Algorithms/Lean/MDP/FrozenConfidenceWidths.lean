/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CSLibExt.MachineLearning.Bandit.RegretBalancing
import CSLibExt.MachineLearning.OnlineGradientDescentRegretBounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# Summing confidence widths frozen at the start of an episode

An optimistic learner of a finite Markov decision process plays in episodes. At the start of each
episode it computes, for every state-action pair, a confidence radius from the number of earlier
visits of the pair, and it keeps these radii fixed until the episode ends. How large can the sum of
the radii of the pairs it visits be? A radius clipped at $1$ costs at most $1$ per visit, and a
radius of order $1/\sqrt{N}$ after $N$ visits costs about $\sum_{j \le n} 1/\sqrt j \le 2\sqrt n$
over the visits of one pair. Freezing the radii breaks the second count only for pairs that
were visited rarely before the episode, and those visits are few.

Let $x_0, x_1, \dots$ be a sequence in a finite set $P$, cut into $m$ episodes of $\tau$ rounds:
episode $k < m$ is made of the rounds $k\tau \le t < k\tau + \tau$. Rounds are counted from $0$
in Lean, so the episode starts at round $t_k = k\tau + 1$ when rounds are counted from $1$. Write
$N_t(p)$ for the number of rounds $u < t$ with $x_u = p$. In the statements it is written out as
the cardinality of a filter of a range.

## Results

* `sum_min_frozenWidth_le`: for $c \ge 0$ and radii frozen at the start of each episode with
  $\beta_k(p) \le \sqrt{c / \max(1, N_{k\tau}(p))}$, the sum over the episodes $k < m$ and
  their rounds $t$ of $\min(\beta_k(x_t), 1)$ is at most $2\tau |P| + 2\sqrt{2c\,|P|\,m\tau}$.
* `sum_min_episodeStartWidth_le`: for finite sets $S$ and $A$ of sizes $S$ and $A$, pairs
  $x_t \in S \times A$ and the radii
  $\beta_k(s, a) = \sqrt{14 S \log(2SAm(k\tau + 1)) / \max(1, N_{k\tau}(s, a))}$, the same sum is
  at most $2\tau SA + 2\sqrt{2LSAU}$ with $U = m\tau$ and $L = 14S\log(2SAmU)$, derived from the
  first result with $c = L$.

## Implementation notes

The proof sorts the visits by pair. The visits of $p$ in episodes that start with
$N_{k\tau}(p) \le \tau$ number at most $2\tau$: through the last such episode the count grows from
at most $\tau$ by at most $\tau$. In an episode that starts with $N_{k\tau}(p) > \tau$, a visit at
round $t$ has $N_t(p) + 1 \le N_{k\tau}(p) + \tau \le 2N_{k\tau}(p)$, so its clipped radius is at
most $\sqrt{2c}/\sqrt{N_t(p) + 1}$. Along the visits of $p$ the counts $N_t(p)$ run through
$0, 1, \dots, n_p - 1$ with $n_p = N_{m\tau}(p)$, so these terms add up to at most
$2\sqrt{2c\,n_p}$ by `sum_one_div_sqrt_le`. Cauchy–Schwarz and $\sum_p n_p = m\tau$ finish the
proof.

## References

* I. Osband, D. Russo and B. Van Roy, *(More) Efficient Reinforcement Learning via Posterior
  Sampling*, NeurIPS 2013.
-/

public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {P : Type*} [DecidableEq P]

open Cslib.MachineLearning.Bandit.RegretBalancing (count count_succ count_mono)

-- The count `N_t(p)`, as a real number, is the sum over the rounds `u < t` of the indicator of
-- `x_u = p`.
private theorem count_eq_sum (x : ℕ → P) (t : ℕ) (p : P) :
    (count x p t : ℝ) = ∑ u ∈ range t, if x u = p then (1 : ℝ) else 0 := by
  rw [count, Cslib.MachineLearning.Bandit.KnownModels.plays, Finset.natCast_card_filter]

-- Over `a ≤ t < b` the count grows by the sum of the indicators of `x_t = p`.
private theorem count_eq_add (x : ℕ → P) {a b : ℕ} (hab : a ≤ b) (p : P) :
    (count x p b : ℝ) = count x p a + ∑ t ∈ Ico a b, if x t = p then (1 : ℝ) else 0 := by
  rw [count_eq_sum, count_eq_sum, sum_range_add_sum_Ico _ hab]

-- Over `n` rounds the count grows by at most `n`.
private theorem count_add_le (x : ℕ → P) (a n : ℕ) (p : P) :
    count x p (a + n) ≤ count x p a + n := by
  have h := count_eq_add x (Nat.le_add_right a n) p
  have hle : (∑ t ∈ Ico a (a + n), if x t = p then (1 : ℝ) else 0) ≤ n := by
    calc (∑ t ∈ Ico a (a + n), if x t = p then (1 : ℝ) else 0)
        ≤ ∑ _t ∈ Ico a (a + n), (1 : ℝ) := sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
      _ = n := by simp
  have h' : (count x p (a + n) : ℝ) ≤ count x p a + n := by linarith
  exact_mod_cast h'

-- The episodes `kτ ≤ t < kτ + τ`, `k < m`, tile the rounds `t < mτ`.
private theorem sum_episodes (f : ℕ → ℝ) (m τ : ℕ) :
    ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ), f t = ∑ t ∈ range (m * τ), f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add_sum_Ico _ (Nat.le_add_right _ _)]

-- Along the visits of `p` before round `U`, the counts `N_t(p)` run through `0, …, N_U(p) - 1`.
private theorem sum_visits (x : ℕ → P) (g : ℕ → ℝ) (p : P) (U : ℕ) :
    ∑ t ∈ range U, (if x t = p then g (count x p t) else 0) = ∑ j ∈ range (count x p U), g j := by
  induction U with
  | zero => simp [count, Cslib.MachineLearning.Bandit.KnownModels.plays]
  | succ U ih =>
    rw [sum_range_succ, ih, count_succ]
    split_ifs with h
    · rw [sum_range_succ]
    · simp

-- Per value `p`, the visits in episodes that start with `N_{kτ}(p) ≤ τ` number at most
-- `min(N_{mτ}(p), 2τ)`.
private theorem early_visits_le (x : ℕ → P) (τ : ℕ) (p : P) (m : ℕ) :
    ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ),
        (if x t = p ∧ count x p (k * τ) ≤ τ then (1 : ℝ) else 0) ≤
      min (count x p (m * τ) : ℝ) (2 * τ) := by
  induction m with
  | zero => simp [count, Cslib.MachineLearning.Bandit.KnownModels.plays]
  | succ m ih =>
    rw [sum_range_succ, Nat.succ_mul]
    have hadd := count_eq_add x (Nat.le_add_right (m * τ) τ) p
    have hmono : (count x p (m * τ) : ℝ) ≤ count x p (m * τ + τ) := by
      exact_mod_cast count_mono x p (Nat.le_add_right _ _)
    by_cases hN : count x p (m * τ) ≤ τ
    · have hin : (∑ t ∈ Ico (m * τ) (m * τ + τ),
          (if x t = p ∧ count x p (m * τ) ≤ τ then (1 : ℝ) else 0)) =
          ∑ t ∈ Ico (m * τ) (m * τ + τ), if x t = p then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun t _ ↦ ?_
        simp [hN]
      have hτ : (∑ t ∈ Ico (m * τ) (m * τ + τ), if x t = p then (1 : ℝ) else 0) ≤ τ := by
        calc (∑ t ∈ Ico (m * τ) (m * τ + τ), if x t = p then (1 : ℝ) else 0)
            ≤ ∑ _t ∈ Ico (m * τ) (m * τ + τ), (1 : ℝ) :=
              sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
          _ = τ := by simp
      have hN' : (count x p (m * τ) : ℝ) ≤ τ := by exact_mod_cast hN
      rw [hin]
      refine le_min ?_ ?_
      · linarith [min_le_left (count x p (m * τ) : ℝ) (2 * τ)]
      · linarith [min_le_left (count x p (m * τ) : ℝ) (2 * τ)]
    · have hin : (∑ t ∈ Ico (m * τ) (m * τ + τ),
          (if x t = p ∧ count x p (m * τ) ≤ τ then (1 : ℝ) else 0)) = 0 :=
        sum_eq_zero fun t _ ↦ by simp [hN]
      rw [hin, add_zero]
      exact ih.trans (min_le_min_right _ hmono)

-- One visit: the clipped radius is at most `1` in an episode that starts with `N_{kτ}(x_t) ≤ τ`,
-- and at most `√(2c) / √(N_t(x_t) + 1)` in the other episodes.
private theorem min_width_le (x : ℕ → P) {τ k t : ℕ} (ht : t ∈ Ico (k * τ) (k * τ + τ)) {c b : ℝ}
    (hc : 0 ≤ c) (hb : b ≤ √(c / max 1 (count x (x t) (k * τ) : ℝ))) :
    min b 1 ≤ (if count x (x t) (k * τ) ≤ τ then (1 : ℝ) else 0) +
      √(2 * c) / √((count x (x t) t : ℝ) + 1) := by
  have hpos : 0 ≤ √(2 * c) / √((count x (x t) t : ℝ) + 1) := by positivity
  by_cases hN : count x (x t) (k * τ) ≤ τ
  · simp only [hN, ↓reduceIte]
    linarith [min_le_right b 1]
  · simp only [hN, ↓reduceIte, zero_add]
    rw [mem_Ico] at ht
    replace hN := not_le.mp hN
    have hN1 : (1 : ℝ) ≤ count x (x t) (k * τ) := by
      exact_mod_cast (by omega : 1 ≤ count x (x t) (k * τ))
    rw [max_eq_right hN1] at hb
    -- The count at round `t` is at most the count at the start plus the rounds since then.
    have hcount : count x (x t) t + 1 ≤ 2 * count x (x t) (k * τ) := by
      have h := count_add_le x (k * τ) (t - k * τ) (x t)
      rw [Nat.add_sub_cancel' ht.1] at h
      omega
    have hcount' : (count x (x t) t : ℝ) + 1 ≤ 2 * count x (x t) (k * τ) := by exact_mod_cast hcount
    have hpos1 : (0 : ℝ) < (count x (x t) t : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < count x (x t) (k * τ) := by linarith
    calc min b 1 ≤ b := min_le_left b 1
      _ ≤ √(c / count x (x t) (k * τ)) := hb
      _ ≤ √(2 * c / ((count x (x t) t : ℝ) + 1)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [div_le_div_iff₀ hpos2 hpos1]
          nlinarith
      _ = √(2 * c) / √((count x (x t) t : ℝ) + 1) := Real.sqrt_div' _ hpos1.le

/-- **For a sequence in a finite set $P$, $m$ episodes of $\tau$ rounds, $c \ge 0$ and radii
frozen at the start of each episode with $\beta_k(p) \le \sqrt{c / \max(1, N_{k\tau}(p))}$, the
radii clipped at $1$ sum to at most $2\tau|P| + 2\sqrt{2c\,|P|\,m\tau}$.** Let $x_0, x_1, \dots$
be a sequence in a finite set $P$, let $m, \tau \in \mathbb{N}$, and let $N_t(p)$ be the number of
rounds $u < t$ with $x_u = p$. Episode $k < m$ is made of the rounds $k\tau \le t < k\tau + \tau$.
If $c \ge 0$ and the real numbers $\beta_k(p)$ satisfy
$\beta_k(p) \le \sqrt{c / \max(1, N_{k\tau}(p))}$ for every $k < m$ and every $p \in P$, then

$$
\sum_{k < m} \sum_{k\tau \le t < k\tau + \tau} \min(\beta_k(x_t), 1)
  \le 2\tau |P| + 2\sqrt{2c\,|P|\,m\tau}.
$$

The bound on the radii of an episode depends only on the counts at its start.

Source: derived here; in substance, I. Osband, D. Russo and B. Van Roy, *(More) Efficient
Reinforcement Learning via Posterior Sampling*, NeurIPS 2013. -/
theorem sum_min_frozenWidth_le [Fintype P] (x : ℕ → P) (m τ : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (β : ℕ → P → ℝ)
    (hβ : ∀ k < m, ∀ p,
      β k p ≤ √(c / max 1 (((range (k * τ)).filter (x · = p)).card : ℝ))) :
    ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ), min (β k (x t)) 1 ≤
      2 * τ * Fintype.card P + 2 * √(2 * c * Fintype.card P * (m * τ)) := by
  set U := m * τ with hU
  -- Each visit costs at most its early indicator plus its late term.
  have hstep : ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ), min (β k (x t)) 1 ≤
      ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ),
        ((if count x (x t) (k * τ) ≤ τ then (1 : ℝ) else 0) +
          √(2 * c) / √((count x (x t) t : ℝ) + 1)) :=
    sum_le_sum fun k hk ↦ sum_le_sum fun t ht ↦
      min_width_le x ht hc (hβ k (mem_range.mp hk) (x t))
  -- The early visits: at most `2τ` per value.
  have hearly : ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ),
      (if count x (x t) (k * τ) ≤ τ then (1 : ℝ) else 0) ≤ 2 * τ * Fintype.card P := by
    have hsplit : ∀ k t, (if count x (x t) (k * τ) ≤ τ then (1 : ℝ) else 0) =
        ∑ p, if x t = p ∧ count x p (k * τ) ≤ τ then (1 : ℝ) else 0 := by
      intro k t
      simp only [ite_and]
      rw [sum_ite_eq]
      simp
    simp_rw [hsplit]
    rw [sum_congr rfl fun k _ ↦ sum_comm, sum_comm]
    calc ∑ p, ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ),
          (if x t = p ∧ count x p (k * τ) ≤ τ then (1 : ℝ) else 0)
        ≤ ∑ _p : P, (2 * τ : ℝ) :=
          sum_le_sum fun p _ ↦ (early_visits_le x τ p m).trans (min_le_right _ _)
      _ = 2 * τ * Fintype.card P := by simp [mul_comm]
  -- The late terms: at most `2 √(2c) √n_p` per value, with `∑_p n_p = mτ`.
  have hlate : ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ),
      √(2 * c) / √((count x (x t) t : ℝ) + 1) ≤ 2 * √(2 * c * Fintype.card P * U) := by
    rw [sum_episodes (fun t ↦ √(2 * c) / √((count x (x t) t : ℝ) + 1))]
    have hsplit : ∀ t, √(2 * c) / √((count x (x t) t : ℝ) + 1) =
        ∑ p, if x t = p then √(2 * c) / √((count x p t : ℝ) + 1) else 0 := by
      intro t
      rw [sum_ite_eq]
      simp
    simp_rw [hsplit]
    rw [sum_comm]
    simp_rw [sum_visits x (fun j ↦ √(2 * c) / √((j : ℝ) + 1))]
    -- Per value, the sum over its visits is at most `2 √(2c) √n_p`.
    have hone : ∀ n : ℕ, ∑ j ∈ range n, √(2 * c) / √((j : ℝ) + 1) ≤ √(2 * c) * (2 * √n) := by
      intro n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      have h := Cslib.MachineLearning.OnlineGradientDescentRegretBounds.sum_one_div_sqrt_le hn
      have hrw : ∑ j ∈ range n, √(2 * c) / √((j : ℝ) + 1) =
          √(2 * c) * ∑ j ∈ range n, (1 : ℝ) / √((j : ℝ) + 1) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    -- Cauchy–Schwarz over the values, and the counts add up to `U`.
    have htot : ∑ p, (count x p U : ℝ) = U := by
      have h := card_eq_sum_card_fiberwise (f := x) (s := range U) (t := univ)
        (fun _ _ ↦ mem_univ _)
      simp only [card_range] at h
      exact_mod_cast h.symm
    have hcs : ∑ p, √(count x p U : ℝ) ≤ √(Fintype.card P * U) := by
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset P)) (f := fun p ↦ √(count x p U : ℝ))
      simp only [Real.sq_sqrt (Nat.cast_nonneg _), htot, card_univ] at h
      exact Real.le_sqrt_of_sq_le h
    calc ∑ p, ∑ j ∈ range (count x p U), √(2 * c) / √((j : ℝ) + 1)
        ≤ ∑ p, √(2 * c) * (2 * √(count x p U : ℝ)) := sum_le_sum fun p _ ↦ hone _
      _ = 2 * √(2 * c) * ∑ p, √(count x p U : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun p _ ↦ by ring
      _ ≤ 2 * √(2 * c) * √(Fintype.card P * U) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 2 * √(2 * c * Fintype.card P * U) := by
          rw [mul_assoc 2, ← Real.sqrt_mul (by positivity), mul_assoc (2 * c)]
  calc ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ), min (β k (x t)) 1
      ≤ _ := hstep
    _ = _ := by simp only [sum_add_distrib]
    _ ≤ 2 * τ * Fintype.card P + 2 * √(2 * c * Fintype.card P * U) := add_le_add hearly hlate
    _ = _ := by rw [hU]; push_cast; ring_nf

/-- **For finite sets $S$ and $A$, every $m$ and $\tau$, and the radii frozen at the start of each
episode $\beta_k(s, a) = \sqrt{14 S \log(2SAm\,t_k) / \max(1, N_{k\tau}(s, a))}$ with
$t_k = k\tau + 1$, the radii clipped at $1$ sum to at most $2\tau SA + 2\sqrt{2LSAU}$, where
$U = m\tau$ and $L = 14 S \log(2SAmU)$.** Let $S$ and $A$ be finite sets, also writing $S$ and $A$
for their sizes, let $x_0, x_1, \dots$ be a sequence of state-action pairs in $S \times A$, let
$m, \tau \in \mathbb{N}$, and let $N_t(s, a)$ be the number of rounds $u < t$ with
$x_u = (s, a)$. Episode $k < m$ is made of the rounds $k\tau \le t < k\tau + \tau$, and
$t_k = k\tau + 1$ is its first round when rounds are counted from $1$. In the radius, $14$ is a
numerical constant, $2SAm\,t_k$ is twice the product of the numbers of states, actions and
episodes and of $t_k$, and the logarithm is natural. Then, with $U = m\tau$ and
$L = 14 S \log(2SAmU)$,

$$
\sum_{k < m} \sum_{k\tau \le t < k\tau + \tau}
  \min\Bigl(\sqrt{\frac{14 S \log(2SAm\,t_k)}{\max(1, N_{k\tau}(x_t))}}, 1\Bigr)
  \le 2\tau SA + 2\sqrt{2LSAU}.
$$

For $m = 0$ or $\tau = 0$ the sum is empty. The bound is the general one with $c = L$, since
$t_k \le U$ for every episode $k < m$ when $\tau \ge 1$.

Source: derived here from the general bound for frozen radii; in substance, I. Osband, D. Russo
and B. Van Roy, *(More) Efficient Reinforcement Learning via Posterior Sampling*, NeurIPS 2013. -/
theorem sum_min_episodeStartWidth_le {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    [DecidableEq A] (x : ℕ → S × A) (m τ : ℕ) :
    ∑ k ∈ range m, ∑ t ∈ Ico (k * τ) (k * τ + τ),
        min (√(14 * Fintype.card S *
            Real.log (2 * Fintype.card S * Fintype.card A * m * (k * τ + 1)) /
          max 1 (((range (k * τ)).filter (x · = x t)).card : ℝ))) 1 ≤
      2 * τ * Fintype.card S * Fintype.card A +
        2 * √(2 * (14 * Fintype.card S *
            Real.log (2 * Fintype.card S * Fintype.card A * m * (m * τ))) *
          Fintype.card S * Fintype.card A * (m * τ)) := by
  rcases Nat.eq_zero_or_pos τ with hτ | hτ
  · subst hτ
    simp
  set L : ℝ := 14 * Fintype.card S *
    Real.log (2 * Fintype.card S * Fintype.card A * m * (m * τ)) with hL
  have hL0 : 0 ≤ L := by
    have h : (2 * Fintype.card S * Fintype.card A * m * (m * τ) : ℝ) =
        ((2 * Fintype.card S * Fintype.card A * m * (m * τ) : ℕ) : ℝ) := by push_cast; ring
    rw [hL, h]
    exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  have h := sum_min_frozenWidth_le x m τ hL0
    (fun k p ↦ √(14 * Fintype.card S *
      Real.log (2 * Fintype.card S * Fintype.card A * m * (k * τ + 1)) /
        max 1 (((range (k * τ)).filter (x · = p)).card : ℝ))) (by
      intro k hk p
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases Nat.eq_zero_or_pos (2 * Fintype.card S * Fintype.card A * m) with h0 | h0
      · have h0' : (2 * Fintype.card S * Fintype.card A * m : ℝ) = 0 := by exact_mod_cast h0
        rw [h0']
        simp
      · have h0' : (0 : ℝ) < 2 * Fintype.card S * Fintype.card A * m := by exact_mod_cast h0
        refine Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ?_ h0'.le)
        have hk' : k * τ + 1 ≤ m * τ := by
          have := Nat.mul_le_mul_right τ (Nat.succ_le_of_lt hk)
          rw [Nat.succ_mul] at this
          omega
        exact_mod_cast hk')
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_prod]
  push_cast
  ring_nf

end Cslib.Algorithms.Lean.MarkovDecision
