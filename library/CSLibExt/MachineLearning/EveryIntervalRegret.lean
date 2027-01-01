/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import CSLibExt.MachineLearning.PolynomialWeights

/-!
# Regret on every interval of time

A usual regret bound compares a learner with the best fixed choice over the whole time. When the
world changes, one wants the learner to be almost as good as the best choice on every interval of
time, without knowing where an interval of interest begins or ends.

**Setting.** The rounds are $t = 1, 2, \dots$. The covering intervals are
$[i\,2^k, (i + 1)\,2^k)$ for natural numbers $k$ and $i \ge 1$. On each covering interval $J$ a
copy of a base learner runs, with loss $\ell_J(t)$ in round $t \in J$. The meta-learner keeps a
weight $W_t(J)$ for every covering interval, equal to $1$ until $J$ begins; in round $t$ it puts on
each covering interval $J$ that contains $t$, of $2^k$ rounds, a mass proportional to
$\eta_k W_t(J)$ with $\eta_k = \min(1/2, 2^{-k/2})$, has the loss $a_t$, the average of the
$\ell_J(t)$ under these masses, and multiplies $W_t(J)$ by $1 + \eta_k (a_t - \ell_J(t))$.

* `coveringInterval`: the interval $[i\,2^k, (i + 1)\,2^k)$.
* `IsCoveringChain`: consecutive covering intervals $[x_j, x_j + 2^{k_j})$ from a round $x$.
* `intervalRate`: the rate $\eta_k = \min(1/2, 2^{-k/2})$.
* `metaLaw`, `metaRoundLoss`, `metaWeights`, `metaLoss`: the masses, the loss of a round for given
  weights, the weights $W_t$ and the loss $a_t$ of the meta-learner.
* `exists_covering_decomposition`: for $q \ge 1$, the interval $[q, q + n)$ is the union of
  consecutive covering intervals of lengths $2^{k_1}, \dots, 2^{k_r}$ with
  $\sum_j \sqrt{2^{k_j}} \le (2 + \sqrt 2) \sqrt n$.
* `covering_intervals_containing`: a round $t \ge 1$ lies in exactly
  $\lfloor \log_2 t \rfloor + 1$ covering intervals, the intervals $[i\,2^k, (i + 1)\,2^k)$ with
  $k \le \lfloor \log_2 t \rfloor$ and $i = \lfloor t / 2^k \rfloor$.
* `metaWeights_pos_and_law`: for losses in $[0, 1]$, the weights stay positive, the masses form a
  law and $a_t \in [0, 1]$.
* `regret_on_covering_interval`: for losses in $[0, 1]$ up to the last round $s$ of a covering
  interval $J$ of $2^k$ rounds, $\sum_{t \in J} (a_t - \ell_J(t)) \le
  \eta_k 2^k + \log(2 s - 1)/\eta_k \le (1 + 2 \log(2 s - 1)) \sqrt{2^k}$.
* `regret_on_every_interval`: for $q \ge 1$, losses in $[0, 1]$ up to round $s = q + n - 1$, a
  comparator with losses $c_t$ and copies whose regret against it on every covering interval of
  $2^k$ rounds inside $[q, q + n)$ is at most $C \sqrt{2^k}$, $C \ge 0$, the regret of the
  meta-learner on $[q, q + n)$ is at most $(2 + \sqrt 2)(C + 1 + 2 \log(2 s - 1)) \sqrt n$.

**Reading.** For losses in $[0, 1]$, if every copy has regret at most $C \sqrt{|J|}$, with $C \ge
0$, on its own covering interval $J$ of $|J|$ rounds, the meta-learner has regret at most $(2 +
\sqrt 2)(C + 1 + 2 \log(2 s - 1)) \sqrt n$ on every interval of $n$ rounds ending at round $s$,
against the same comparator, at the same time for all such intervals. For a comparator that changes
at a round, the bounds of the two parts add up. Not claimed: lower bounds, other intervals or rates,
or losses outside $[0, 1]$.

## References

* A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly adaptive online learning*, Proceedings of
  the 32nd International Conference on Machine Learning, PMLR 37, 2015.
* E. Hazan and C. Seshadhri, *Efficient learning algorithms for changing environments*,
  Proceedings of the 26th International Conference on Machine Learning, 2009.
-/

@[expose] public section

namespace Cslib.MachineLearning.EveryIntervalRegret

open Finset Real

/-- **Covering interval.** For natural numbers $k$ and $i$, the set of rounds
$[i\,2^k, (i + 1)\,2^k) = \{t \in \mathbb{N} : i\,2^k \le t < (i + 1)\,2^k\}$, of $2^k$ rounds. The
covering intervals are those with $i \ge 1$.

Source: the geometric covering intervals of A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly
adaptive online learning*, Proceedings of the 32nd International Conference on Machine Learning,
PMLR 37, 2015; written here with the pair $(k, i)$. -/
def coveringInterval (k i : ℕ) : Finset ℕ := Ico (i * 2 ^ k) ((i + 1) * 2 ^ k)

/-- **Consecutive covering intervals from a round.** For natural numbers $x$ and $k_1, \dots, k_r$,
the intervals $[x_j, x_j + 2^{k_j})$, $j = 1, \dots, r$, with $x_1 = x$ and
$x_{j+1} = x_j + 2^{k_j}$, are consecutive covering intervals when $x_j \ge 1$ and $2^{k_j}$ divides
$x_j$ for every $j$, so that $[x_j, x_j + 2^{k_j})$ is the covering interval
$[i\,2^{k_j}, (i + 1)\,2^{k_j})$ with $i = x_j / 2^{k_j} \ge 1$. The empty list qualifies.

Source: introduced here as notation. -/
def IsCoveringChain : ℕ → List ℕ → Prop
  | _, [] => True
  | x, k :: ks => 1 ≤ x ∧ 2 ^ k ∣ x ∧ IsCoveringChain (x + 2 ^ k) ks

/-- **The learning rate of a covering interval.** For a natural number $k$, the rate
$\eta_k = \min(1/2, 2^{-k/2})$ of a covering interval of $2^k$ rounds.

Source: the rates of the meta-learner of A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly
adaptive online learning*, Proceedings of the 32nd International Conference on Machine Learning,
PMLR 37, 2015; written here as $\min(1/2, 1/\sqrt{2^k})$. -/
noncomputable def intervalRate (k : ℕ) : ℝ := min (1 / 2) (1 / √(2 ^ k))

/-- **The law of the meta-learner in a round.** For weights $W$ on the pairs $(k, i)$ and a round
$t$, the covering intervals that contain $t \ge 1$ are $J_k = [i_k 2^k, (i_k + 1) 2^k)$ with
$i_k = \lfloor t / 2^k \rfloor$ for $k = 0, \dots, \lfloor \log_2 t \rfloor$, and the meta-learner
puts on $J_k$ the mass
$$p_t(k) = \frac{\eta_k W(k, i_k)}{\sum_{j \le \lfloor \log_2 t \rfloor} \eta_j W(j, i_j)},$$
with $\eta_k = \min(1/2, 2^{-k/2})$, read as $0$ when the denominator is $0$; here
$\lfloor \log_2 0 \rfloor = 0$.

Source: the law of the meta-learner of A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly
adaptive online learning*, Proceedings of the 32nd International Conference on Machine Learning,
PMLR 37, 2015; written here with the levels $k$. -/
noncomputable def metaLaw (W : ℕ × ℕ → ℝ) (t k : ℕ) : ℝ :=
  intervalRate k * W (k, t / 2 ^ k) /
    ∑ j ∈ range (Nat.log 2 t + 1), intervalRate j * W (j, t / 2 ^ j)

/-- **The loss of the meta-learner in a round, for given weights.** For losses $\ell_J(t)$ of the
copies of a base learner on the pairs $J = (k, i)$, weights $W$ and a round $t$, the loss $\sum_{k
\le \lfloor \log_2 t \rfloor} p_t(k)\, \ell_{J_k}(t)$, where $J_k = (k, \lfloor t/2^k \rfloor)$ and
$p_t(k) = \eta_k W(J_k) / \sum_{j \le \lfloor \log_2 t \rfloor} \eta_j W(J_j)$ with $\eta_k =
\min(1/2, 2^{-k/2})$, read as $0$ when the denominator is $0$; here $\lfloor \log_2 0 \rfloor = 0$.

Source: the meta-learner of A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly adaptive online
learning*, Proceedings of the 32nd International Conference on Machine Learning, PMLR 37, 2015;
written here with the levels $k$. -/
noncomputable def metaRoundLoss (ℓ : ℕ × ℕ → ℕ → ℝ) (W : ℕ × ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ range (Nat.log 2 t + 1), metaLaw W t k * ℓ (k, t / 2 ^ k) t

/-- **The weights of the meta-learner.** For losses $\ell_J(t)$ of the copies of a base learner on
the pairs $J = (k, i)$, the weights before round $t$: every weight is $1$ before round $0$, and in
round $t$ the weight of a covering interval $J = [i\,2^k, (i + 1)\,2^k)$ with $i \ge 1$ that
contains $t$ is multiplied by $1 + \eta_k (a_t - \ell_J(t))$, where $\eta_k = \min(1/2, 2^{-k/2})$
and $a_t$ is the loss of the meta-learner in round $t$; the other weights do not change.

Source: the meta-learner of A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly adaptive online
learning*, Proceedings of the 32nd International Conference on Machine Learning, PMLR 37, 2015;
written here with a weight for every pair $(k, i)$. -/
noncomputable def metaWeights (ℓ : ℕ × ℕ → ℕ → ℝ) : ℕ → ℕ × ℕ → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun J =>
    if 1 ≤ J.2 ∧ t ∈ coveringInterval J.1 J.2 then
      metaWeights ℓ t J *
        (1 + intervalRate J.1 * (metaRoundLoss ℓ (metaWeights ℓ t) t - ℓ J t))
    else metaWeights ℓ t J

/-- **The loss of the meta-learner.** For losses $\ell_J(t)$ of the copies of a base learner on the
pairs $J = (k, i)$, the loss $a_t$ of the meta-learner in round $t$: the loss of the round for the
weights $W_t$ of the meta-learner before round $t$.

Source: the loss of the meta-learner of A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly
adaptive online learning*, Proceedings of the 32nd International Conference on Machine Learning,
PMLR 37, 2015; written here as the loss of the round for the weights $W_t$. -/
noncomputable def metaLoss (ℓ : ℕ × ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  metaRoundLoss ℓ (metaWeights ℓ t) t

/-! ### Decomposition of an interval -/

-- `√a + (1 + √2) √u ≤ (1 + √2) √(a + u)` for `0 ≤ u ≤ a`.
private theorem sqrt_add_le {a u : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) :
    √a + (1 + √2) * √u ≤ (1 + √2) * √(a + u) := by
  have ha : 0 ≤ a := hu.trans hua
  have hA := sqrt_nonneg a
  have hU := sqrt_nonneg u
  have hUA : √u ≤ √a := sqrt_le_sqrt hua
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hc : 0 ≤ 1 + √2 := by positivity
  have hS : √(a + u) ^ 2 = √a ^ 2 + √u ^ 2 := by
    rw [sq_sqrt (by linarith), sq_sqrt ha, sq_sqrt hu]
  have hsq : (√a + (1 + √2) * √u) ^ 2 ≤ ((1 + √2) * √(a + u)) ^ 2 := by
    rw [mul_pow, hS]
    nlinarith [mul_nonneg hA hU, mul_nonneg (sqrt_nonneg 2) (mul_nonneg hA hU),
      mul_nonneg hA (sub_nonneg.2 hUA),
      mul_nonneg (sqrt_nonneg 2) (mul_nonneg hA (sub_nonneg.2 hUA))]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

-- Decreasing exponents: the powers of two add up to less than the next power, and the sum of
-- their square roots is at most `(1 + √2)` times the square root of their sum.
private theorem pairwise_gt_bounds : ∀ l : List ℕ, l.Pairwise (· > ·) →
    (∀ K, (∀ k ∈ l, k < K) → (l.map fun k => (2 : ℝ) ^ k).sum ≤ 2 ^ K) ∧
      (l.map fun k => √((2 : ℝ) ^ k)).sum ≤ (1 + √2) * √((l.map fun k => (2 : ℝ) ^ k).sum)
  | [], _ => ⟨fun K _ => by simp, by simp⟩
  | h :: t, hl => by
    rw [List.pairwise_cons] at hl
    obtain ⟨h1, h2⟩ := pairwise_gt_bounds t hl.2
    have ht : (t.map fun k => (2 : ℝ) ^ k).sum ≤ 2 ^ h := h1 h fun k hk => hl.1 k hk
    refine ⟨fun K hK => ?_, ?_⟩
    · have hhK : h + 1 ≤ K := hK h List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      calc (2 : ℝ) ^ h + (t.map fun k => (2 : ℝ) ^ k).sum ≤ 2 ^ (h + 1) := by
            rw [pow_succ]; linarith
        _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hhK
    · simp only [List.map_cons, List.sum_cons]
      calc √((2 : ℝ) ^ h) + (t.map fun k => √((2 : ℝ) ^ k)).sum
          ≤ √((2 : ℝ) ^ h) + (1 + √2) * √((t.map fun k => (2 : ℝ) ^ k).sum) := by linarith
        _ ≤ (1 + √2) * √(2 ^ h + (t.map fun k => (2 : ℝ) ^ k).sum) :=
            sqrt_add_le (List.sum_nonneg fun x hx => by
              obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; positivity) ht

-- The binary expansion of a number of rounds below `2^m` from a round divisible by `2^m`.
private theorem chain_below (m : ℕ) : ∀ x r : ℕ, 1 ≤ x → 2 ^ m ∣ x → r < 2 ^ m →
    ∃ ks : List ℕ, IsCoveringChain x ks ∧ (ks.map (2 ^ ·)).sum = r ∧ ks.Pairwise (· > ·) ∧
      ∀ k ∈ ks, k < m := by
  induction m with
  | zero =>
    intro x r _ _ hr
    exact ⟨[], trivial, by simp; omega, List.Pairwise.nil, by simp⟩
  | succ m ih =>
    intro x r hx hdvd hr
    have hdvd' : 2 ^ m ∣ x := (pow_dvd_pow 2 (Nat.le_succ m)).trans hdvd
    by_cases hrm : r < 2 ^ m
    · obtain ⟨ks, hc, hs, hn, hlt⟩ := ih x r hx hdvd' hrm
      exact ⟨ks, hc, hs, hn, fun k hk => Nat.lt_succ_of_lt (hlt k hk)⟩
    · push Not at hrm
      have hdvd2 : 2 ^ m ∣ x + 2 ^ m := dvd_add hdvd' dvd_rfl
      have hr' : r - 2 ^ m < 2 ^ m := by rw [pow_succ] at hr; omega
      obtain ⟨ks, hc, hs, hn, hlt⟩ := ih (x + 2 ^ m) (r - 2 ^ m) (by omega) hdvd2 hr'
      refine ⟨m :: ks, ⟨hx, hdvd', hc⟩, ?_, List.pairwise_cons.2 ⟨fun k hk => hlt k hk, hn⟩, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hs]; omega
      · intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hlt k hk)

-- The greedy decomposition: increasing exponents, then a binary expansion.
private theorem chain_greedy (n : ℕ) : ∀ x : ℕ, 1 ≤ x →
    ∃ ks₁ ks₂ : List ℕ, IsCoveringChain x (ks₁ ++ ks₂) ∧ ((ks₁ ++ ks₂).map (2 ^ ·)).sum = n ∧
      ks₁.Pairwise (· < ·) ∧ ks₂.Pairwise (· > ·) ∧ ∀ m, 2 ^ m ∣ x → ∀ k ∈ ks₁, m ≤ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    have hex : ∃ m, ¬ 2 ^ (m + 1) ∣ x := ⟨x, fun h => by
      have := Nat.le_of_dvd (by omega) h
      have := Nat.lt_two_pow_self (n := x + 1)
      omega⟩
    classical
    set v := Nat.find hex with hv
    have hndvd : ¬ 2 ^ (v + 1) ∣ x := Nat.find_spec hex
    have hdvd : 2 ^ v ∣ x := by
      rcases Nat.eq_zero_or_pos v with h0 | hpos
      · rw [h0]; exact one_dvd x
      · obtain ⟨w, hw⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
        have := Nat.find_min hex (show w < v by omega)
        push Not at this
        rw [hw]; exact this
    have hmax : ∀ m, 2 ^ m ∣ x → m ≤ v := fun m hm => by
      by_contra h
      exact hndvd ((pow_dvd_pow 2 (by omega)).trans hm)
    by_cases hn : n < 2 ^ v
    · obtain ⟨ks, hc, hs, hnd, -⟩ := chain_below v x n hx hdvd hn
      exact ⟨[], ks, by simpa using hc, by simpa using hs, List.Pairwise.nil, hnd, by simp⟩
    · push Not at hn
      have hpos : 0 < 2 ^ v := by positivity
      obtain ⟨ks₁, ks₂, hc, hs, hn₁, hn₂, hge⟩ :=
        ih (n - 2 ^ v) (by omega) (x + 2 ^ v) (by omega)
      -- the next round is divisible by `2^(v+1)`
      have hnext : 2 ^ (v + 1) ∣ x + 2 ^ v := by
        obtain ⟨o, ho⟩ := hdvd
        have hodd : ¬ 2 ∣ o := fun h2 => hndvd (by
          obtain ⟨c, hc⟩ := h2; exact ⟨c, by rw [ho, hc, pow_succ]; ring⟩)
        obtain ⟨c, hc⟩ : 2 ∣ o + 1 := by omega
        exact ⟨c, by rw [ho, pow_succ, show 2 ^ v * o + 2 ^ v = 2 ^ v * (o + 1) by ring, hc]; ring⟩
      have hbig : ∀ k ∈ ks₁, v + 1 ≤ k := hge (v + 1) hnext
      refine ⟨v :: ks₁, ks₂, ⟨hx, hdvd, by simpa using hc⟩, ?_,
        List.pairwise_cons.2 ⟨fun k hk => by have := hbig k hk; omega, hn₁⟩, hn₂, ?_⟩
      · simp only [List.cons_append, List.map_cons, List.sum_cons, hs]; omega
      · intro m hm k hk
        have hmv := hmax m hm
        rcases List.mem_cons.1 hk with rfl | hk
        · exact hmv
        · have := hbig k hk; omega

/-- **Every interval of rounds is a union of consecutive covering intervals whose lengths have
square roots adding up to at most $(2 + \sqrt 2) \sqrt n$.** Let $q \ge 1$ and $n$ be natural
numbers. There are natural numbers $k_1, \dots, k_r$ such that, with $x_1 = q$ and
$x_{j+1} = x_j + 2^{k_j}$, every $2^{k_j}$ divides $x_j$, so that
$[x_j, x_j + 2^{k_j}) = [i\,2^{k_j}, (i + 1)\,2^{k_j})$ with $i = x_j / 2^{k_j} \ge 1$ is a covering
interval, the lengths add up to $\sum_j 2^{k_j} = n$, so that these intervals partition
$[q, q + n)$, and
$$\sum_{j=1}^r \sqrt{2^{k_j}} \le (2 + \sqrt 2) \sqrt n.$$
For $n = 0$ the list is empty.

Source: the decomposition of an interval into covering intervals is from A. Daniely, A. Gonen and
S. Shalev-Shwartz, *Strongly adaptive online learning*, Proceedings of the 32nd International
Conference on Machine Learning, PMLR 37, 2015. Derived here: the constant $2 + \sqrt 2$, with its
proof. -/
theorem exists_covering_decomposition {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∃ ks : List ℕ, IsCoveringChain q ks ∧ (ks.map (2 ^ ·)).sum = n ∧
      (ks.map fun k => √((2 : ℝ) ^ k)).sum ≤ (2 + √2) * √n := by
  obtain ⟨ks₁, ks₂, hc, hs, hn₁, hn₂, -⟩ := chain_greedy n q hq
  refine ⟨ks₁ ++ ks₂, hc, hs, ?_⟩
  have hb₁ := (pairwise_gt_bounds ks₁.reverse (List.pairwise_reverse.2 hn₁)).2
  have hb₂ := (pairwise_gt_bounds ks₂ hn₂).2
  rw [List.map_reverse, List.sum_reverse, List.map_reverse, List.sum_reverse] at hb₁
  set a : ℝ := (ks₁.map fun k => (2 : ℝ) ^ k).sum
  set b : ℝ := (ks₂.map fun k => (2 : ℝ) ^ k).sum
  have hab : a + b = n := by
    rw [← hs]; simp only [a, b, List.map_append, List.sum_append, Nat.cast_add, Nat.cast_list_sum,
      List.map_map, Function.comp_def, Nat.cast_pow, Nat.cast_ofNat]
  have ha : 0 ≤ a := List.sum_nonneg fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; positivity
  have hb : 0 ≤ b := List.sum_nonneg fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; positivity
  have hsq : √a + √b ≤ √2 * √n := by
    rw [← hab, ← sqrt_mul (by norm_num)]
    apply le_sqrt_of_sq_le
    nlinarith [sq_sqrt ha, sq_sqrt hb, sq_nonneg (√a - √b)]
  rw [List.map_append, List.sum_append]
  calc (ks₁.map fun k => √((2 : ℝ) ^ k)).sum + (ks₂.map fun k => √((2 : ℝ) ^ k)).sum
      ≤ (1 + √2) * (√a + √b) := by linarith
    _ ≤ (1 + √2) * (√2 * √n) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2 + √2) * √n := by
      have : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
      ring_nf; rw [sq_sqrt (by norm_num)]; ring

/-! ### The covering intervals that contain a round -/

-- Membership in a covering interval.
private theorem mem_covering_iff {t : ℕ} (ht : 1 ≤ t) (k i : ℕ) :
    (1 ≤ i ∧ t ∈ coveringInterval k i) ↔ (k ≤ Nat.log 2 t ∧ i = t / 2 ^ k) := by
  simp only [coveringInterval, mem_Ico]
  have hpos : 0 < 2 ^ k := by positivity
  constructor
  · rintro ⟨hi, h1, h2⟩
    have hi' : i = t / 2 ^ k := (Nat.div_eq_of_lt_le h1 h2).symm
    refine ⟨Nat.le_log_of_pow_le (by norm_num) ?_, hi'⟩
    calc 2 ^ k ≤ i * 2 ^ k := Nat.le_mul_of_pos_left _ hi
      _ ≤ t := h1
  · rintro ⟨hk, rfl⟩
    have h2k : 2 ^ k ≤ t :=
      (Nat.pow_le_pow_right (by norm_num) hk).trans (Nat.pow_log_le_self 2 (by omega))
    refine ⟨Nat.div_pos h2k hpos, Nat.div_mul_le_self t _, ?_⟩
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add hpos

/-- **A round $t \ge 1$ lies in exactly $\lfloor \log_2 t \rfloor + 1$ covering intervals, one of
each length $2^k$ with $2^k \le t$.** Let $t \ge 1$. For natural numbers $k$ and $i$, $i \ge 1$ and
$i\,2^k \le t < (i + 1)\,2^k$ hold exactly when $k \le \lfloor \log_2 t \rfloor$ and
$i = \lfloor t / 2^k \rfloor$; hence the number of pairs $(k, i)$ with $k, i \le t$, $i \ge 1$ and
$t \in [i\,2^k, (i + 1)\,2^k)$ is $\lfloor \log_2 t \rfloor + 1$, and every pair with these two
properties has $k, i \le t$.

Source: from A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly adaptive online learning*,
Proceedings of the 32nd International Conference on Machine Learning, PMLR 37, 2015. -/
theorem covering_intervals_containing {t : ℕ} (ht : 1 ≤ t) :
    (∀ k i, (1 ≤ i ∧ t ∈ coveringInterval k i) ↔ (k ≤ Nat.log 2 t ∧ i = t / 2 ^ k)) ∧
    (∀ k i, 1 ≤ i → t ∈ coveringInterval k i → k ≤ t ∧ i ≤ t) ∧
    ((range (t + 1) ×ˢ range (t + 1)).filter
      (fun J => 1 ≤ J.2 ∧ t ∈ coveringInterval J.1 J.2)).card = Nat.log 2 t + 1 := by
  have hbound : ∀ k i, 1 ≤ i → t ∈ coveringInterval k i → k ≤ t ∧ i ≤ t := by
    intro k i hi hmem
    obtain ⟨hk, rfl⟩ := (mem_covering_iff ht k i).1 ⟨hi, hmem⟩
    exact ⟨hk.trans (Nat.log_le_self 2 t), Nat.div_le_self t _⟩
  refine ⟨mem_covering_iff ht, hbound, ?_⟩
  rw [← card_range (Nat.log 2 t + 1)]
  symm
  refine card_nbij' (fun k => (k, t / 2 ^ k)) Prod.fst ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k ≤ Nat.log 2 t := Nat.lt_succ_iff.1 (mem_range.1 hk)
    obtain ⟨h1, h2⟩ := (mem_covering_iff ht k (t / 2 ^ k)).2 ⟨hk', rfl⟩
    obtain ⟨hb1, hb2⟩ := hbound k _ h1 h2
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq]
    exact ⟨⟨by omega, by omega⟩, h1, h2⟩
  · intro J hJ
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hJ
    have := ((mem_covering_iff ht J.1 J.2).1 hJ.2).1
    simp only [coe_range, Set.mem_Iio]
    omega
  · intro k _; rfl
  · intro J hJ
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hJ
    obtain ⟨-, h⟩ := (mem_covering_iff ht J.1 J.2).1 hJ.2
    exact Prod.ext rfl h.symm

/-! ### The weights of the meta-learner -/

-- The rates are positive and at most `1/2`.
private theorem intervalRate_pos (k : ℕ) : 0 < intervalRate k :=
  lt_min (by norm_num) (by positivity)

private theorem intervalRate_le_half (k : ℕ) : intervalRate k ≤ 1 / 2 := min_le_left _ _

-- The weight of a pair after `t` rounds as a product.
private theorem metaWeights_eq_prod (ℓ : ℕ × ℕ → ℕ → ℝ) (t : ℕ) (J : ℕ × ℕ) :
    metaWeights ℓ t J = ∏ u ∈ range t, (if 1 ≤ J.2 ∧ u ∈ coveringInterval J.1 J.2 then
      1 + intervalRate J.1 * (metaLoss ℓ u - ℓ J u) else 1) := by
  induction t with
  | zero => simp [metaWeights]
  | succ t ih =>
    rw [prod_range_succ, ← ih]
    simp only [metaWeights, metaLoss]
    split_ifs <;> ring

-- The weighted regrets of a round add up to `0`.
private theorem sum_rate_mul_regret {ℓ : ℕ × ℕ → ℕ → ℝ} {W : ℕ × ℕ → ℝ} {t : ℕ}
    (hW : ∑ j ∈ range (Nat.log 2 t + 1), intervalRate j * W (j, t / 2 ^ j) ≠ 0) :
    ∑ k ∈ range (Nat.log 2 t + 1), intervalRate k * W (k, t / 2 ^ k) *
      (metaRoundLoss ℓ W t - ℓ (k, t / 2 ^ k) t) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, metaRoundLoss, metaLaw]
  rw [sum_congr rfl fun k _ => div_mul_eq_mul_div _ _ _, ← sum_div, mul_div_cancel₀ _ hW]
  simp only [sub_self]

/-- **For losses in $[0, 1]$, the weights of the meta-learner stay positive, its law is a law and
its loss lies in $[0, 1]$.** Let $\ell_J(t)$ be real losses of the copies of a base learner on the
pairs $J = (k, i)$, and let $T$ be a natural number such that $\ell_J(t) \in [0, 1]$ for every
round $1 \le t < T$ and every covering interval $J$ with $t \in J$. Let $W_t$ be the weights of
the meta-learner before round $t$: all equal to $1$ at first, and in round $t$ the weight of every
covering interval $J = [i\,2^k, (i + 1)\,2^k)$, $i \ge 1$, that contains $t$ is multiplied by
$1 + \eta_k (a_t - \ell_J(t))$, with $\eta_k = \min(1/2, 2^{-k/2})$ and $a_t$ the loss of the
meta-learner. The meta-learner plays on the covering interval of length $2^k$ that contains $t$
the mass $p_t(k)$ proportional to $\eta_k$ times its weight, for $k \le \lfloor \log_2 t \rfloor$,
and $a_t = \sum_k p_t(k) \ell_{J_k}(t)$. Then:

1. $W_t(J) > 0$ for every $t \le T$ and every pair $J$;
2. for every round $1 \le t \le T$, $p_t(k) \ge 0$ for every $k$ and
   $\sum_{k \le \lfloor \log_2 t \rfloor} p_t(k) = 1$;
3. $0 \le a_t \le 1$ for every round $1 \le t < T$.

Source: the meta-learner of A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly adaptive online
learning*, Proceedings of the 32nd International Conference on Machine Learning, PMLR 37, 2015.
Derived here: these facts, with their proofs. -/
theorem metaWeights_pos_and_law {ℓ : ℕ × ℕ → ℕ → ℝ} {T : ℕ}
    (hℓ : ∀ t, 1 ≤ t → t < T → ∀ j ≤ Nat.log 2 t, ℓ (j, t / 2 ^ j) t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ t ≤ T, ∀ J, 0 < metaWeights ℓ t J) ∧
    (∀ t, 1 ≤ t → t ≤ T → (∀ k, 0 ≤ metaLaw (metaWeights ℓ t) t k) ∧
      ∑ k ∈ range (Nat.log 2 t + 1), metaLaw (metaWeights ℓ t) t k = 1) ∧
    (∀ t, 1 ≤ t → t < T → metaLoss ℓ t ∈ Set.Icc (0 : ℝ) 1) := by
  -- the law and the loss of a round with positive weights
  have hlaw : ∀ t (W : ℕ × ℕ → ℝ), (∀ J, 0 < W J) →
      (∀ k, 0 ≤ metaLaw W t k) ∧ ∑ k ∈ range (Nat.log 2 t + 1), metaLaw W t k = 1 := by
    intro t W hW
    have hden : 0 < ∑ j ∈ range (Nat.log 2 t + 1), intervalRate j * W (j, t / 2 ^ j) :=
      sum_pos (fun j _ => mul_pos (intervalRate_pos j) (hW _)) ⟨0, mem_range.2 (by omega)⟩
    refine ⟨fun k => div_nonneg (mul_pos (intervalRate_pos k) (hW _)).le hden.le, ?_⟩
    simp only [metaLaw]
    rw [← sum_div, div_self hden.ne']
  have hloss : ∀ t, 1 ≤ t → t < T → ∀ W : ℕ × ℕ → ℝ, (∀ J, 0 < W J) →
      metaRoundLoss ℓ W t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht1 htT W hW
    obtain ⟨h0, h1⟩ := hlaw t W hW
    refine ⟨sum_nonneg fun k hk => mul_nonneg (h0 k)
      (hℓ t ht1 htT k (Nat.lt_succ_iff.1 (mem_range.1 hk))).1, ?_⟩
    calc metaRoundLoss ℓ W t ≤ ∑ k ∈ range (Nat.log 2 t + 1), metaLaw W t k :=
          sum_le_sum fun k hk => mul_le_of_le_one_right (h0 k)
            (hℓ t ht1 htT k (Nat.lt_succ_iff.1 (mem_range.1 hk))).2
      _ = 1 := h1
  have hpos : ∀ t ≤ T, ∀ J, 0 < metaWeights ℓ t J := by
    intro t
    induction t with
    | zero => intro _ J; simp [metaWeights]
    | succ t ih =>
      intro ht J
      have ih' := ih (by omega)
      simp only [metaWeights]
      split_ifs with hJ
      · have ht1 : 1 ≤ t := by
          obtain ⟨hi, hmem⟩ := hJ
          simp only [coveringInterval, mem_Ico] at hmem
          nlinarith [Nat.one_le_two_pow (n := J.1)]
        obtain ⟨hk, hi⟩ := (mem_covering_iff ht1 J.1 J.2).1 hJ
        have hlJ := hℓ t ht1 (by omega) J.1 hk
        rw [show J = (J.1, t / 2 ^ J.1) from Prod.ext rfl hi] at hlJ ⊢
        have ha := hloss t ht1 (by omega) _ ih'
        have hr := intervalRate_le_half J.1
        have hr0 := (intervalRate_pos J.1).le
        refine mul_pos (ih' _) ?_
        nlinarith [hlJ.1, hlJ.2, ha.1, ha.2]
      · exact ih' J
  refine ⟨hpos, fun t _ htT => hlaw t _ (hpos t htT), fun t ht1 htT =>
    hloss t ht1 htT _ (hpos t htT.le)⟩

/-! ### Regret on a covering interval -/

-- The covering intervals that begin at or before round `s`.
private def startedBy (s : ℕ) : Finset (ℕ × ℕ) :=
  (range (s + 1) ×ˢ range (s + 1)).filter fun J => 1 ≤ J.2 ∧ J.2 * 2 ^ J.1 ≤ s

-- `2^a (2b + 1)` determines `a` and `b`.
private theorem pow_mul_odd_inj : ∀ a c b d : ℕ, 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1) →
    a = c ∧ b = d
  | 0, 0, b, d, h => by simp at h; omega
  | 0, c + 1, b, d, h => by
    simp only [pow_zero, one_mul] at h
    have h2 : 2 * b + 1 = 2 * (2 ^ c * (2 * d + 1)) := by rw [h, pow_succ]; ring
    omega
  | a + 1, 0, b, d, h => by
    simp only [pow_zero, one_mul] at h
    have h2 : 2 * d + 1 = 2 * (2 ^ a * (2 * b + 1)) := by rw [← h, pow_succ]; ring
    omega
  | a + 1, c + 1, b, d, h => by
    rw [pow_succ, pow_succ] at h
    obtain ⟨h1, h2⟩ := pow_mul_odd_inj a c b d (by linarith)
    exact ⟨by rw [h1], h2⟩

-- At most `2s - 1` covering intervals begin at or before round `s`.
private theorem card_startedBy_le (s : ℕ) : (startedBy s).card ≤ 2 * s - 1 := by
  calc (startedBy s).card ≤ (Icc 1 (2 * s - 1)).card := by
        refine card_le_card_of_injOn (fun J => 2 ^ J.1 * (2 * J.2 - 1)) ?_ ?_
        · intro J hJ
          simp only [startedBy, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hJ
          obtain ⟨-, hi, hs⟩ := hJ
          have hp : 1 ≤ 2 ^ J.1 := Nat.one_le_two_pow
          simp only [coe_Icc, Set.mem_Icc]
          constructor
          · exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by positivity) (by omega))
          · have : 2 ^ J.1 * (2 * J.2 - 1) + 2 ^ J.1 = 2 * (J.2 * 2 ^ J.1) := by
              rw [Nat.mul_sub, mul_one]
              have : 2 ^ J.1 ≤ 2 ^ J.1 * (2 * J.2) := Nat.le_mul_of_pos_right _ (by omega)
              rw [Nat.sub_add_cancel this]; ring
            omega
        · intro J hJ J' hJ' h
          simp only [startedBy, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hJ hJ'
          have e1 : 2 * J.2 - 1 = 2 * (J.2 - 1) + 1 := by omega
          have e2 : 2 * J'.2 - 1 = 2 * (J'.2 - 1) + 1 := by omega
          simp only [e1, e2] at h
          obtain ⟨ha, hb⟩ := pow_mul_odd_inj _ _ _ _ h
          exact Prod.ext ha (by omega)
    _ = 2 * s - 1 := by simp

-- The total weight of the covering intervals begun by round `s` does not change up to round
-- `s + 1`, as long as the weights stay positive.
private theorem sum_metaWeights_startedBy {ℓ : ℕ × ℕ → ℕ → ℝ} {s : ℕ}
    (hpos : ∀ t ≤ s, ∀ J, 0 < metaWeights ℓ t J) :
    ∀ t ≤ s + 1, ∑ J ∈ startedBy s, metaWeights ℓ t J = (startedBy s).card := by
  intro t
  induction t with
  | zero => intro _; simp [metaWeights]
  | succ t ih =>
    intro ht
    rw [← ih (by omega)]
    have hstep : ∀ J, metaWeights ℓ (t + 1) J = metaWeights ℓ t J +
        (if 1 ≤ J.2 ∧ t ∈ coveringInterval J.1 J.2 then intervalRate J.1 * metaWeights ℓ t J *
          (metaLoss ℓ t - ℓ J t) else 0) := by
      intro J
      simp only [metaWeights, metaLoss]
      split_ifs <;> ring
    simp only [hstep, sum_add_distrib, add_eq_left]
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · refine sum_eq_zero fun J _ => ite_eq_right_iff.2 fun hJ => ?_
      simp only [coveringInterval, mem_Ico] at hJ
      nlinarith [Nat.one_le_two_pow (n := J.1), hJ.1, hJ.2.1]
    rw [← sum_filter]
    have hW := hpos t (by omega)
    have hden : ∑ j ∈ range (Nat.log 2 t + 1), intervalRate j * metaWeights ℓ t (j, t / 2 ^ j) ≠
        0 := (sum_pos (fun j _ => mul_pos (intervalRate_pos j) (hW _))
          ⟨0, mem_range.2 (by omega)⟩).ne'
    rw [← sum_rate_mul_regret (ℓ := ℓ) hden]
    symm
    refine sum_nbij' (fun k => (k, t / 2 ^ k)) Prod.fst ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hk' : k ≤ Nat.log 2 t := Nat.lt_succ_iff.1 (mem_range.1 hk)
      obtain ⟨h1, h2⟩ := (mem_covering_iff ht1 k (t / 2 ^ k)).2 ⟨hk', rfl⟩
      have hb := (covering_intervals_containing ht1).2.1 k _ h1 h2
      simp only [startedBy, mem_filter, mem_product, mem_range]
      refine ⟨⟨⟨by omega, by omega⟩, h1, ?_⟩, h1, h2⟩
      simp only [coveringInterval, mem_Ico] at h2
      omega
    · intro J hJ
      simp only [mem_filter] at hJ
      have := ((mem_covering_iff ht1 J.1 J.2).1 hJ.2).1
      exact mem_range.2 (by omega)
    · intro k _; rfl
    · intro J hJ
      simp only [mem_filter] at hJ
      obtain ⟨-, h⟩ := (mem_covering_iff ht1 J.1 J.2).1 hJ.2
      exact Prod.ext rfl h.symm
    · intro k _; rfl

/-- **Regret of the meta-learner against the copy on a covering interval.** Let $\ell_J(t)$ be real
losses of the copies of a base learner on the pairs $J = (k, i)$, let $i \ge 1$ and $k$ be natural
numbers, $J = [i\,2^k, (i + 1)\,2^k)$ and $s = (i + 1)\,2^k - 1$ its last round, and assume that
$\ell_{J'}(t) \in [0, 1]$ for every round $1 \le t \le s$ and every covering interval $J'$ with
$t \in J'$. Let $a_t$ be the loss in round $t$ of the meta-learner that keeps a weight for every
covering interval, starting at $1$ and multiplied in each round $t$ of the interval $J'$ by
$1 + \eta_{k'} (a_t - \ell_{J'}(t))$, where $J'$ has $2^{k'}$ rounds and
$\eta_{k'} = \min(1/2, 2^{-k'/2})$, and that plays on the covering intervals containing $t$ masses
proportional to $\eta_{k'}$ times their weights. Then, with $\log$ the natural logarithm,

1. $\sum_{t \in J} (a_t - \ell_J(t)) \le \eta_k\, 2^k + \log(2 s - 1) / \eta_k$;
2. $\sum_{t \in J} (a_t - \ell_J(t)) \le \bigl(1 + 2 \log(2 s - 1)\bigr) \sqrt{2^k}$.

Source: a bound of this form, with other constants, is from A. Daniely, A. Gonen and
S. Shalev-Shwartz, *Strongly adaptive online learning*, Proceedings of the 32nd International
Conference on Machine Learning, PMLR 37, 2015. Derived here: the constants, with their proof. -/
theorem regret_on_covering_interval {ℓ : ℕ × ℕ → ℕ → ℝ} {k i : ℕ} (hi : 1 ≤ i)
    (hℓ : ∀ t, 1 ≤ t → t < (i + 1) * 2 ^ k →
      ∀ j ≤ Nat.log 2 t, ℓ (j, t / 2 ^ j) t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ t ∈ coveringInterval k i, (metaLoss ℓ t - ℓ (k, i) t) ≤
        intervalRate k * 2 ^ k +
          log (((2 * ((i + 1) * 2 ^ k - 1) - 1 : ℕ) : ℝ)) / intervalRate k ∧
    ∑ t ∈ coveringInterval k i, (metaLoss ℓ t - ℓ (k, i) t) ≤
        (1 + 2 * log (((2 * ((i + 1) * 2 ^ k - 1) - 1 : ℕ) : ℝ))) * √(2 ^ k) := by
  set s := (i + 1) * 2 ^ k - 1 with hs
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hT : (i + 1) * 2 ^ k = s + 1 := by
    have : 2 ≤ (i + 1) * 2 ^ k := by nlinarith
    omega
  obtain ⟨hpos, -, hloss⟩ := metaWeights_pos_and_law (T := s + 1) (by rw [← hT]; exact hℓ)
  set η := intervalRate k with hη
  have hη0 : 0 < η := intervalRate_pos k
  have hηh : η ≤ 1 / 2 := intervalRate_le_half k
  set L := log (((2 * s - 1 : ℕ) : ℝ)) with hL
  have hL0 : 0 ≤ L := log_natCast_nonneg _
  set J := coveringInterval k i with hJdef
  have hJsub : J ⊆ range (s + 1) := fun t ht => by
    simp only [hJdef, coveringInterval, mem_Ico] at ht
    exact mem_range.2 (by omega)
  have hJmem : ∀ t ∈ J, 1 ≤ t ∧ t < s + 1 := fun t ht => by
    simp only [hJdef, coveringInterval, mem_Ico] at ht
    exact ⟨by nlinarith, by omega⟩
  -- the factors of the weight of `J`
  have hfac : ∀ t ∈ J, |η * (metaLoss ℓ t - ℓ (k, i) t)| ≤ 1 / 2 ∧
      0 < 1 + η * (metaLoss ℓ t - ℓ (k, i) t) := by
    intro t ht
    obtain ⟨ht1, htT⟩ := hJmem t ht
    have ha := hloss t ht1 htT
    obtain ⟨hk, hi'⟩ := (mem_covering_iff ht1 k i).1 ⟨hi, ht⟩
    have hl := hℓ t ht1 (by omega) k hk
    rw [← hi'] at hl
    have hab : |metaLoss ℓ t - ℓ (k, i) t| ≤ 1 :=
      abs_le.2 ⟨by linarith [ha.1, hl.2], by linarith [ha.2, hl.1]⟩
    have h1 : |η * (metaLoss ℓ t - ℓ (k, i) t)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hη0]
      nlinarith [abs_nonneg (metaLoss ℓ t - ℓ (k, i) t)]
    exact ⟨h1, by linarith [neg_abs_le (η * (metaLoss ℓ t - ℓ (k, i) t))]⟩
  -- the weight of `J` after its last round
  have hWJ : metaWeights ℓ (s + 1) (k, i) = ∏ t ∈ J, (1 + η * (metaLoss ℓ t - ℓ (k, i) t)) := by
    rw [metaWeights_eq_prod]
    simp only [hi, true_and]
    rw [prod_ite_mem, inter_eq_right.2 hJsub]
  -- it is at most the number of covering intervals begun by round `s`
  have hle : metaWeights ℓ (s + 1) (k, i) ≤ ((2 * s - 1 : ℕ) : ℝ) := by
    have hmem : (k, i) ∈ startedBy s := by
      simp only [startedBy, mem_filter, mem_product, mem_range]
      refine ⟨⟨?_, ?_⟩, hi, ?_⟩
      · have : k < 2 ^ k := Nat.lt_two_pow_self
        nlinarith
      · nlinarith
      · nlinarith
    have h1 := single_le_sum (fun J _ => (hpos (s + 1) le_rfl J).le) hmem
    rw [sum_metaWeights_startedBy (fun t ht => hpos t (by omega)) (s + 1) le_rfl] at h1
    have h2 : ((startedBy s).card : ℝ) ≤ ((2 * s - 1 : ℕ) : ℝ) := by
      exact_mod_cast card_startedBy_le s
    exact h1.trans h2
  -- logarithms
  have hlog : η * ∑ t ∈ J, (metaLoss ℓ t - ℓ (k, i) t) - η ^ 2 * 2 ^ k ≤ L := by
    have hprod_pos : 0 < ∏ t ∈ J, (1 + η * (metaLoss ℓ t - ℓ (k, i) t)) :=
      prod_pos fun t ht => (hfac t ht).2
    have hup : log (∏ t ∈ J, (1 + η * (metaLoss ℓ t - ℓ (k, i) t))) ≤ L := by
      rw [← hWJ]
      exact log_le_log (by rw [hWJ]; exact hprod_pos) hle
    rw [log_prod (fun t ht => (hfac t ht).2.ne')] at hup
    have hterm : ∀ t ∈ J, η * (metaLoss ℓ t - ℓ (k, i) t) - η ^ 2 ≤
        log (1 + η * (metaLoss ℓ t - ℓ (k, i) t)) := by
      intro t ht
      obtain ⟨h1, -⟩ := hfac t ht
      have h := PolynomialWeights.le_log_one_minus_of_abs_le_half
        (y := -(η * (metaLoss ℓ t - ℓ (k, i) t))) (by rwa [abs_neg])
      rw [sub_neg_eq_add, neg_neg, neg_sq] at h
      have hsq : (η * (metaLoss ℓ t - ℓ (k, i) t)) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]
        have : |η * (metaLoss ℓ t - ℓ (k, i) t)| ≤ η := by
          rw [abs_mul, abs_of_pos hη0]
          obtain ⟨ht1, htT⟩ := hJmem t ht
          have ha := hloss t ht1 htT
          obtain ⟨hk, hi'⟩ := (mem_covering_iff ht1 k i).1 ⟨hi, ht⟩
          have hl := hℓ t ht1 (by omega) k hk
          rw [← hi'] at hl
          have : |metaLoss ℓ t - ℓ (k, i) t| ≤ 1 :=
            abs_le.2 ⟨by linarith [ha.1, hl.2], by linarith [ha.2, hl.1]⟩
          nlinarith [abs_nonneg (metaLoss ℓ t - ℓ (k, i) t)]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      linarith
    have hsum := sum_le_sum hterm
    have hcard : (J.card : ℝ) = 2 ^ k := by
      simp only [hJdef, coveringInterval, Nat.card_Ico]
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]; push_cast; ring
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard] at hsum
    linarith
  have h1 : ∑ t ∈ J, (metaLoss ℓ t - ℓ (k, i) t) ≤ η * 2 ^ k + L / η := by
    have key : η * ∑ t ∈ J, (metaLoss ℓ t - ℓ (k, i) t) ≤ η * (η * 2 ^ k + L / η) := by
      rw [mul_add, mul_div_cancel₀ _ hη0.ne']; nlinarith
    exact le_of_mul_le_mul_left key hη0
  refine ⟨h1, h1.trans ?_⟩
  -- `η 2^k ≤ √(2^k)` and `1/η ≤ 2 √(2^k)`
  have hsq : (1 : ℝ) ≤ √(2 ^ k) := one_le_sqrt.2 (one_le_pow₀ (by norm_num))
  have hsqpos : 0 < √((2 : ℝ) ^ k) := by positivity
  have hsq2 : √((2 : ℝ) ^ k) * √(2 ^ k) = 2 ^ k := mul_self_sqrt (by positivity)
  have hηsq : η * √(2 ^ k) ≤ 1 := by
    have : η ≤ 1 / √(2 ^ k) := min_le_right _ _
    rw [le_div_iff₀ hsqpos] at this; linarith
  have hηinv : 1 ≤ 2 * √(2 ^ k) * η := by
    have hmin : η = min (1 / 2) (1 / √(2 ^ k)) := rfl
    rcases min_choice (1 / 2 : ℝ) (1 / √(2 ^ k)) with h | h
    · rw [hmin, h]; nlinarith
    · rw [hmin, h]; field_simp; linarith
  have hA : η * 2 ^ k ≤ √(2 ^ k) :=
    calc η * 2 ^ k = (η * √(2 ^ k)) * √(2 ^ k) := by rw [mul_assoc, hsq2]
      _ ≤ 1 * √(2 ^ k) := mul_le_mul_of_nonneg_right hηsq hsqpos.le
      _ = √(2 ^ k) := one_mul _
  have hB : L / η ≤ 2 * L * √(2 ^ k) := by
    rw [div_le_iff₀ hη0]; nlinarith
  linarith

/-! ### Regret on every interval -/

/-- **Regret of the meta-learner on every interval of rounds.** Let $\ell_J(t)$ be real losses of
the copies of a base learner on the pairs $J = (k, i)$ and $c_t$ real numbers, the losses of a
comparator, for instance $c_t = f_t(u)$ for a fixed choice $u$ and loss functions $f_t$; the
comparator may be another one for every interval. Let $q \ge 1$ and $n$ be natural numbers,
$I = [q, q + n)$ and $s = q + n - 1$, assume that $\ell_J(t) \in [0, 1]$ for every round
$1 \le t \le s$ and every covering interval $J$ with $t \in J$, and let $C \ge 0$ be such that
the copy on every covering interval $J = [i\,2^k, (i + 1)\,2^k) \subseteq I$, $i \ge 1$, has regret
$\sum_{t \in J} (\ell_J(t) - c_t) \le C \sqrt{2^k}$ against the comparator. Let $a_t$ be the loss
in round $t$ of the meta-learner that keeps a weight for every covering interval, starting at $1$
and multiplied in each round $t$ of the interval $J'$ by $1 + \eta_{k'} (a_t - \ell_{J'}(t))$,
where $J'$ has $2^{k'}$ rounds and $\eta_{k'} = \min(1/2, 2^{-k'/2})$, and that plays on the
covering intervals containing $t$ masses proportional to $\eta_{k'}$ times their weights. Then,
with $\log$ the natural logarithm and $\log 0 = 0$,
$$\sum_{t \in I} (a_t - c_t) \le (2 + \sqrt 2)\bigl(C + 1 + 2 \log(2 s - 1)\bigr) \sqrt n.$$

Source: the regret on every interval is the notion of E. Hazan and C. Seshadhri, *Efficient learning
algorithms for changing environments*, Proceedings of the 26th International Conference on Machine
Learning, 2009. A bound of this form, with other constants, is from A. Daniely, A. Gonen and
S. Shalev-Shwartz, *Strongly adaptive online learning*, Proceedings of the 32nd International
Conference on Machine Learning, PMLR 37, 2015. Derived here: the constants, with their proof. -/
theorem regret_on_every_interval {ℓ : ℕ × ℕ → ℕ → ℝ} {q n : ℕ} (hq : 1 ≤ q) (c : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hℓ : ∀ t, 1 ≤ t → t < q + n → ∀ j ≤ Nat.log 2 t, ℓ (j, t / 2 ^ j) t ∈ Set.Icc (0 : ℝ) 1)
    (hbase : ∀ k i, 1 ≤ i → q ≤ i * 2 ^ k → (i + 1) * 2 ^ k ≤ q + n →
      ∑ t ∈ coveringInterval k i, (ℓ (k, i) t - c t) ≤ C * √(2 ^ k)) :
    ∑ t ∈ Ico q (q + n), (metaLoss ℓ t - c t) ≤
      (2 + √2) * (C + 1 + 2 * log (((2 * (q + n - 1) - 1 : ℕ) : ℝ))) * √n := by
  set F := C + 1 + 2 * log (((2 * (q + n - 1) - 1 : ℕ) : ℝ)) with hF
  have hF0 : 0 ≤ F := by have := log_natCast_nonneg (2 * (q + n - 1) - 1); linarith
  -- the bound along a chain of covering intervals inside `I`
  have hchain : ∀ ks : List ℕ, ∀ x, IsCoveringChain x ks → q ≤ x →
      x + (ks.map (2 ^ ·)).sum ≤ q + n →
      ∑ t ∈ Ico x (x + (ks.map (2 ^ ·)).sum), (metaLoss ℓ t - c t) ≤
        F * (ks.map fun k => √((2 : ℝ) ^ k)).sum := by
    intro ks
    induction ks with
    | nil => intro x _ _ _; simp
    | cons k ks ih =>
      intro x hc hqx hxn
      obtain ⟨hx, hdvd, hc'⟩ := hc
      simp only [List.map_cons, List.sum_cons] at hxn ⊢
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      obtain ⟨i, hi⟩ := hdvd
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, mul_zero] at hi; omega
        · exact h
      have hJ : coveringInterval k i = Ico x (x + 2 ^ k) := by
        simp only [coveringInterval, hi]; congr 1 <;> ring
      rw [← add_assoc, ← sum_Ico_consecutive _ (by omega : x ≤ x + 2 ^ k) (by omega), ← hJ]
      have hrest := ih (x + 2 ^ k) hc' (by omega) (by omega)
      -- the first interval
      have hend : (i + 1) * 2 ^ k ≤ q + n := by rw [add_mul, one_mul, mul_comm, ← hi]; omega
      have hstart : q ≤ i * 2 ^ k := by rw [mul_comm, ← hi]; exact hqx
      have hreg := (regret_on_covering_interval (k := k) hi1
        (fun t ht1 ht j hj => hℓ t ht1 (by omega) j hj)).2
      have hcopy := hbase k i hi1 hstart hend
      have hlogle : log (((2 * ((i + 1) * 2 ^ k - 1) - 1 : ℕ) : ℝ)) ≤
          log (((2 * (q + n - 1) - 1 : ℕ) : ℝ)) := by
        have h1 : 1 ≤ 2 * ((i + 1) * 2 ^ k - 1) - 1 := by
          have : 2 ≤ (i + 1) * 2 ^ k := by nlinarith
          omega
        exact log_le_log (by exact_mod_cast h1) (by exact_mod_cast (by omega))
      have hfirst : ∑ t ∈ coveringInterval k i, (metaLoss ℓ t - c t) ≤ F * √(2 ^ k) := by
        have e : ∑ t ∈ coveringInterval k i, (metaLoss ℓ t - c t) =
            ∑ t ∈ coveringInterval k i, (metaLoss ℓ t - ℓ (k, i) t) +
              ∑ t ∈ coveringInterval k i, (ℓ (k, i) t - c t) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring
        rw [e, hF]
        have hs0 : 0 ≤ √((2 : ℝ) ^ k) := sqrt_nonneg _
        nlinarith
      rw [mul_add]
      linarith
  obtain ⟨ks, hc, hs, hb⟩ := exists_covering_decomposition hq n
  have h := hchain ks q hc le_rfl (by rw [hs])
  rw [hs] at h
  calc ∑ t ∈ Ico q (q + n), (metaLoss ℓ t - c t) ≤ F * (ks.map fun k => √((2 : ℝ) ^ k)).sum := h
    _ ≤ F * ((2 + √2) * √n) := mul_le_mul_of_nonneg_left hb hF0
    _ = (2 + √2) * F * √n := by ring

end Cslib.MachineLearning.EveryIntervalRegret
