/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.KolmogorovCycleNecessity
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rare mistakes and the risk-dominant convention

$N$ players repeatedly play a symmetric game with two actions $A$ and $B$. At each step one
player, drawn uniformly, revises: with probability $1 - \varepsilon$ it plays a best response to
the other $N - 1$ players, and with probability $\varepsilon$ it picks one of the two actions
uniformly. Which convention does the long run select when mistakes are rare?

**Setting.** The state is the number $z \in \{0, \dots, N\}$ of players of $A$. With payoffs $u(A,
A) = a$, $u(A, B) = b$, $u(B, A) = c$ and $u(B, B) = d$, a player who meets $k$ players of $A$ among
the other $N - 1$ finds $A$ a best response when $k c + (N - 1 - k) d \le k a + (N - 1 - k) b$; a
tied player goes to $A$. For a threshold $m$, the count goes up by one with probability $\frac{N -
z}{N}([m \le z](1 - \varepsilon) + \varepsilon / 2)$, down by one with probability $\frac{z}{N}([z
\le m](1 - \varepsilon) + \varepsilon / 2)$, and stays otherwise, where $[P]$ is $1$ if $P$ holds
and $0$ otherwise. For $N \ge 1$ and $0 \le \varepsilon \le 1$, $\varepsilon$ is the probability of
a mistake, a uniformly drawn action, so that the drawn player departs from its best response with
probability $\varepsilon / 2$; outside this range the chain is only the formula. The long run is the
stationary law of the chain, and the limit is then taken as $\varepsilon \to 0^+$.

* `upProb`, `downProb`, `revisionKernel`: the probabilities that the count goes up or down, and
  the stochastic matrix of the chain for $0 \le \varepsilon \le 2$, the birth-and-death chain
  with these step probabilities.
* `stationaryWeight`, `stationaryLaw`: the weights $\binom{N}{z} \rho^{2 \min(z, m) - z}$ with
  $\rho = \varepsilon / (2 - \varepsilon)$, and the normalized weights.
* `threshold`: the number of counts $k < N$ at which $B$ pays strictly more than $A$.
* `stationaryLaw_spec`: for $0 < \varepsilon < 2$, the normalized weights are positive with sum
  one, they are the only stationary distribution of the chain, they are in detailed balance with
  it, and the $n$-step transition probabilities from every state tend to them.
* `tendsto_stationaryLaw`: as $\varepsilon \to 0^+$, the normalized weights tend to the point mass
  at all-$A$ ($z = N$) if $2m < N$, to the point mass at all-$B$ ($z = 0$) if $2m > N$, and to the
  mean of these two point masses if $2m = N$.
* `riskDominant_selected`: for $(a - c) + (d - b) > 0$, $A$ is a best response at $k$ exactly when
  the threshold is at most $k$; the normalized weights of the threshold tend to the point mass at
  all-$A$ when $d - b < a - c$ and $2(a - c) \le N((a - c) - (d - b))$, and to the point mass at
  all-$B$ when $a - c < d - b$ and $2(d - b) < N((d - b) - (a - c))$.

**Reading.** The long run comes first: for fixed $\varepsilon \in (0, 2)$ the law of the count after
$n$ steps tends to the stationary law from every start, and only then $\varepsilon \to 0^+$. In a
coordination game, $a > c$ and $d > b$, the action $A$ is risk dominant when $a - c > d - b$.
Whenever $a - c > d - b$, $(a - c) + (d - b) > 0$ and $N((a - c) - (d - b)) \ge 2(a - c)$, the
stationary law tends to the point mass at all-$A$. In the stag hunt with Hare as $A$ ($a = b = 3$,
$c = 0$, $d = 4$) this holds for every $N \ge 3$, although all-Stag pays more; for $N = 2$ the
threshold is $1$ and the limit puts one half on each convention. A lone player ($N = 1$) meets
nobody, both actions are tied, the threshold is $0$, and the limit is the point mass at all-$A$. The
hypothesis $(a - c) + (d - b) > 0$ also allows $a - c \le 0$ or $d - b \le 0$, games that are not
coordination games. Other revision rules, games with more actions and the time to leave a convention
are not treated here.

## References

* M. Kandori, G. J. Mailath and R. Rob, *Learning, Mutation, and Long Run Equilibria in Games*,
  Econometrica 61 (1993).
* H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993).
* J. C. Harsanyi and R. Selten, *A General Theory of Equilibrium Selection in Games*, MIT Press,
  1988.
* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society, 2017.
* K. Sigman, *Continuous-Time Markov Chains*, §1.13.
-/

@[expose] public section

open Finset Filter Topology StochasticMatrix
open MathlibExt.Probability (BirthDeathChain.prob BirthDeathChain.of_prob_nonneg
  BirthDeathChain.sum_prob_mul)

namespace MathlibExt.GameTheory.RiskDominanceSelection


/-- **Probability that the count of players of $A$ goes up.** For $N, m \in \mathbb{N}$, a real
number $\varepsilon$ and $z \in \mathbb{N}$, the number $\frac{N - z}{N} \bigl([m \le z](1 -
\varepsilon) + \varepsilon / 2\bigr)$, where $[m \le z]$ is $1$ if $m \le z$ and $0$ otherwise, and
$x / 0 = 0$. For $N \ge 1$, $z \le N$ and $0 \le \varepsilon \le 1$ it stands for the probability
that, among $N$ players of whom $z$ play $A$, a uniformly drawn player is a player of $B$ and
switches to $A$, when the drawn player, who meets $z$ players of $A$ among the others, plays with
probability $1 - \varepsilon$ the action $A$ if $m \le z$ and $B$ otherwise, and with probability
$\varepsilon$ one of the two actions drawn uniformly; for other $\varepsilon$ it is only the
formula.

Source: the revision of best responses with uniform mistakes is the subject of M. Kandori, G. J.
Mailath and R. Rob, *Learning, Mutation, and Long Run Equilibria in Games*, Econometrica 61 (1993),
and of H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993); written here with one
revising player per step and ties broken towards $A$. -/
noncomputable def upProb (N m : ℕ) (ε : ℝ) (z : ℕ) : ℝ :=
  (N - z : ℝ) / N * ((if m ≤ z then 1 - ε else 0) + ε / 2)

/-- **Probability that the count of players of $A$ goes down.** For $N, m \in \mathbb{N}$, a real
number $\varepsilon$ and $z \in \mathbb{N}$, the number $\frac{z}{N} \bigl([z \le m](1 -
\varepsilon) + \varepsilon / 2\bigr)$, where $[z \le m]$ is $1$ if $z \le m$ and $0$ otherwise, and
$x / 0 = 0$; it is $0$ for $z = 0$. For $1 \le z \le N$ and $0 \le \varepsilon \le 1$ it stands
for the probability that, among $N$ players of whom $z$ play $A$, a uniformly drawn player is a
player of $A$ and switches to $B$, when the drawn player, who meets $z - 1$ players of $A$ among
the others, plays with probability $1 - \varepsilon$ the action $A$ if $m \le z - 1$ and $B$
otherwise, and with probability $\varepsilon$ one of the two actions drawn uniformly; for other
$\varepsilon$ it is only the formula.

Source: the revision of best responses with uniform mistakes is the subject of M. Kandori, G. J.
Mailath and R. Rob, *Learning, Mutation, and Long Run Equilibria in Games*, Econometrica 61 (1993),
and of H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993); written here with one
revising player per step and ties broken towards $A$. -/
noncomputable def downProb (N m : ℕ) (ε : ℝ) (z : ℕ) : ℝ :=
  (z : ℝ) / N * ((if z ≤ m then 1 - ε else 0) + ε / 2)

/-! ### The kernel -/

-- The factor of the switching probabilities lies in `[0, 1]`.
private theorem factor_mem {ε : ℝ} (h0 : 0 ≤ ε) (h2 : ε ≤ 2) (P : Prop) [Decidable P] :
    0 ≤ (if P then 1 - ε else 0) + ε / 2 ∧ (if P then 1 - ε else 0) + ε / 2 ≤ 1 := by
  split_ifs <;> constructor <;> linarith

-- The probability of going up is nonnegative.
private theorem upProb_nonneg (N m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h2 : ε ≤ 2) {z : ℕ}
    (hz : z ≤ N) : 0 ≤ upProb N m ε z := by
  have := (factor_mem h0 h2 (m ≤ z)).1
  have hN : (0 : ℝ) ≤ (N - z : ℝ) := by
    have : (z : ℝ) ≤ N := by exact_mod_cast hz
    linarith
  unfold upProb
  positivity

-- The probability of going down is nonnegative.
private theorem downProb_nonneg (N m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h2 : ε ≤ 2) (z : ℕ) :
    0 ≤ downProb N m ε z := by
  have := (factor_mem h0 h2 (z ≤ m)).1
  unfold downProb
  positivity

-- The probabilities of going up and down add up to at most one.
private theorem upProb_add_downProb_le (N m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h2 : ε ≤ 2) {z : ℕ}
    (hz : z ≤ N) : upProb N m ε z + downProb N m ε z ≤ 1 := by
  obtain ⟨a0, a1⟩ := factor_mem h0 h2 (m ≤ z)
  obtain ⟨b0, b1⟩ := factor_mem h0 h2 (z ≤ m)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [upProb, downProb]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hzr : (z : ℝ) ≤ N := by exact_mod_cast hz
  unfold upProb downProb
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_one hNr]
  nlinarith

-- The count cannot go up from `N`.
private theorem upProb_top (N m : ℕ) (ε : ℝ) : upProb N m ε N = 0 := by
  simp [upProb]

-- The count cannot go down from `0`.
private theorem downProb_zero (N m : ℕ) (ε : ℝ) : downProb N m ε 0 = 0 := by
  simp [downProb]

-- The step probabilities are nonnegative with sum at most one at every state.
private theorem step_mem (N m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h2 : ε ≤ 2) :
    ∀ i ≤ N, 0 ≤ upProb N m ε i ∧ 0 ≤ downProb N m ε i ∧
      upProb N m ε i + downProb N m ε i ≤ 1 :=
  fun i hi => ⟨upProb_nonneg N m h0 h2 hi, downProb_nonneg N m h0 h2 i,
    upProb_add_downProb_le N m h0 h2 hi⟩

-- The entries of a birth–death chain as a sum of its three moves.
private theorem prob_eq (a b : ℕ → ℝ) (N : ℕ) (i j : Fin (N + 1)) :
    BirthDeathChain.prob a b N i j = (if (j : ℕ) = i + 1 then a i else 0) +
      (if (j : ℕ) + 1 = i then b i else 0) + (if j = i then 1 - a i - b i else 0) := by
  have hv : j = i ↔ (j : ℕ) = i := Fin.val_inj.symm
  unfold BirthDeathChain.prob
  by_cases h1 : (j : ℕ) = i + 1
  · have h2 : ¬ (j : ℕ) + 1 = i := by omega
    have h3 : ¬ j = i := fun h => by rw [hv] at h; omega
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
    ring
  · by_cases h2 : (j : ℕ) + 1 = i
    · have h3 : ¬ j = i := fun h => by rw [hv] at h; omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      ring

-- The rows at the two ends sum to one when the chain cannot go down from `0` nor up from `N`.
private theorem sum_prob_end (a b : ℕ → ℝ) {N : ℕ} (hb0 : b 0 = 0) (haN : a N = 0)
    (i : Fin (N + 1)) (hi : (i : ℕ) = 0 ∨ (i : ℕ) = N) :
    ∑ j, BirthDeathChain.prob a b N i j = 1 := by
  simp only [prob_eq, Finset.sum_add_distrib]
  have e1 : ∑ j : Fin (N + 1), (if (j : ℕ) = i + 1 then a i else 0) =
      if (i : ℕ) < N then a i else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k = (i : ℕ) + 1 then a i else 0),
      Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    congr 1
    exact propext (by omega)
  have e2 : ∑ j : Fin (N + 1), (if (j : ℕ) + 1 = i then b i else 0) =
      if 0 < (i : ℕ) then b i else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k + 1 = (i : ℕ) then b i else 0)]
    split_ifs with h
    · rw [Finset.sum_eq_single ((i : ℕ) - 1)]
      · exact ite_eq_left (by omega)
      · intro k _ hk
        exact ite_eq_right (by omega)
      · intro hk
        exact absurd (Finset.mem_range.2 (by omega)) hk
    · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)
  rw [e1, e2, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rcases hi with h | h
  · have hb : b i = 0 := by rw [show (i : ℕ) = 0 from h] at *; simpa [h] using hb0
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have ha : a i = 0 := by rw [show (i : ℕ) = N by omega]; exact haN
      simp [ha, hb]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), hb]
      ring
  · have ha : a i = 0 := by rw [h]; exact haN
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have hb : b i = 0 := by rw [show (i : ℕ) = 0 by omega]; exact hb0
      simp [ha, hb]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ha]
      ring

/-- **The revision chain as a stochastic matrix.** For $N, m \in \mathbb{N}$ and $0 \le \varepsilon
\le 2$, the birth-and-death chain on the states $\{0, \dots, N\}$ that goes up from $z$ with
probability $u(z) = \frac{N - z}{N}([m \le z](1 - \varepsilon) + \varepsilon / 2)$, down with
probability $v(z) = \frac{z}{N}([z \le m](1 - \varepsilon) + \varepsilon / 2)$ and stays otherwise:
its matrix has the entry $u(z)$ at $(z, z + 1)$ for $z < N$, $v(z)$ at $(z, z - 1)$ for $z > 0$,
$1 - u(z) - v(z)$ at $(z, z)$ and $0$ elsewhere; its entries are nonnegative and its rows sum to
one. For $N = 0$ the only state keeps its count with probability one.

Source: the revision of best responses with uniform mistakes is the subject of M. Kandori, G. J.
Mailath and R. Rob, *Learning, Mutation, and Long Run Equilibria in Games*, Econometrica 61 (1993),
and of H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993); written here with one
revising player per step and ties broken towards $A$. -/
noncomputable def revisionKernel (N m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h2 : ε ≤ 2) :
    StochasticMatrix N where
  prob := BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N
  nonneg := by exact BirthDeathChain.of_prob_nonneg (step_mem N m h0 h2)
  row_sum z := by
    have hz := Nat.lt_succ_iff.1 z.isLt
    rcases Nat.eq_zero_or_pos (z : ℕ) with hz0 | hz0
    · exact sum_prob_end _ _ (downProb_zero N m ε) (upProb_top N m ε) z (Or.inl hz0)
    rcases eq_or_lt_of_le hz with hzN | hzN
    · exact sum_prob_end _ _ (downProb_zero N m ε) (upProb_top N m ε) z (Or.inr hzN)
    simpa using BirthDeathChain.sum_prob_mul z hz0 hzN (fun _ => 1)

/-! ### The stationary law -/

/-- **Weights of the stationary law of the revision chain.** For $N, m \in \mathbb{N}$, a real
number $\varepsilon$ and a count $z \in \{0, \dots, N\}$, the number
$\binom{N}{z} \rho^{2 \min(z, m) - z}$ with $\rho = \varepsilon / (2 - \varepsilon)$, an integer
power, with $x / 0 = 0$ and $0$ to a negative power equal to $0$.

Source: the product form of the stationary law of a birth-and-death chain, in substance in D. A.
Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017; written here in closed form for this chain. -/
noncomputable def stationaryWeight (N m : ℕ) (ε : ℝ) (z : Fin (N + 1)) : ℝ :=
  N.choose z * (ε / (2 - ε)) ^ (2 * (min (z : ℕ) m : ℤ) - z)

/-- **Normalized weights of the revision chain.** For $N, m \in \mathbb{N}$, a real number
$\varepsilon$ and a count $z \in \{0, \dots, N\}$, the number $w(z) / \sum_y w(y)$, the sum over $y
\in \{0, \dots, N\}$, with $w(y) = \binom{N}{y} \rho^{2 \min(y, m) - y}$ and $\rho = \varepsilon /
(2 - \varepsilon)$ (an integer power). For $0 < \varepsilon < 2$ these numbers are positive with sum
one; for other $\varepsilon$ they are only the formula, with $x / 0 = 0$ and $0$ to a negative power
equal to $0$.

Source: the stationary law of a birth-and-death chain, in substance in D. A. Levin, Y. Peres and
E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017;
written here in closed form for this chain. -/
noncomputable def stationaryLaw (N m : ℕ) (ε : ℝ) (z : Fin (N + 1)) : ℝ :=
  stationaryWeight N m ε z / ∑ y, stationaryWeight N m ε y

-- The exponent of the weight of the state `n`.
private def expo (m n : ℕ) : ℤ := 2 * (min n m : ℤ) - n

-- The weights indexed by natural numbers.
private noncomputable def weight (N m : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  N.choose n * (ε / (2 - ε)) ^ expo m n

-- The weights of the states are the weights indexed by natural numbers.
private theorem stationaryWeight_eq (N m : ℕ) (ε : ℝ) (z : Fin (N + 1)) :
    stationaryWeight N m ε z = weight N m ε z := rfl

-- The weight of the state `0` is one.
private theorem weight_zero (N m : ℕ) (ε : ℝ) : weight N m ε 0 = 1 := by
  simp [weight, expo]

-- The weights are positive.
private theorem weight_pos (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) {n : ℕ} (hn : n ≤ N) :
    0 < weight N m ε n := by
  have hρ : 0 < ε / (2 - ε) := div_pos h0 (by linarith)
  have hc : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  exact mul_pos hc (zpow_pos hρ _)

-- The count goes down from every positive count with positive probability.
private theorem downProb_pos (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) {n : ℕ}
    (hn : n < N) : 0 < downProb N m ε (n + 1) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hf : 0 < (if n + 1 ≤ m then 1 - ε else 0) + ε / 2 := by
    split_ifs <;> linarith
  unfold downProb
  push_cast
  positivity

-- The weights balance the flows between adjacent states.
private theorem weight_up (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) {n : ℕ} (hn : n < N) :
    weight N m ε n * upProb N m ε n = weight N m ε (n + 1) * downProb N m ε (n + 1) := by
  have hρ : ε / (2 - ε) ≠ 0 := (div_pos h0 (by linarith)).ne'
  have h2ε : (2 : ℝ) - ε ≠ 0 := by linarith
  have hρ' : ε / (2 - ε) * ((1 - ε) + ε / 2) = ε / 2 := by
    field_simp
    ring
  have hc : (N.choose (n + 1) : ℝ) * (n + 1) = N.choose n * (N - n) := by
    have h := Nat.choose_succ_right_eq N n
    rw [← Nat.cast_sub hn.le]
    exact_mod_cast h
  unfold weight upProb downProb
  rcases lt_or_ge n m with h | h
  · have e1 : expo m (n + 1) = expo m n + 1 := by unfold expo; omega
    have hnm : ¬ m ≤ n := by omega
    have hnm' : n + 1 ≤ m := by omega
    rw [e1, zpow_add_one₀ hρ]
    simp only [hnm, hnm', ↓reduceIte, zero_add]
    set R := (ε / (2 - ε)) ^ expo m n
    push_cast
    linear_combination (-(R / N) * (ε / 2)) * hc + (-(N.choose (n + 1) * (n + 1) * R / N)) * hρ'
  · have e1 : expo m n = expo m (n + 1) + 1 := by unfold expo; omega
    have hnm : ¬ n + 1 ≤ m := by omega
    rw [e1, zpow_add_one₀ hρ]
    simp only [h, hnm, ↓reduceIte, zero_add]
    set R := (ε / (2 - ε)) ^ expo m (n + 1)
    push_cast
    linear_combination (-(R / N) * (ε / 2)) * hc + (R * (N.choose n * (N - n)) / N) * hρ'

-- The total weight is positive.
private theorem sum_weight_pos (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) :
    0 < ∑ y : Fin (N + 1), stationaryWeight N m ε y :=
  Finset.sum_pos (fun y _ => weight_pos N m h0 h2 (Nat.lt_succ_iff.1 y.isLt))
    Finset.univ_nonempty

-- The weights satisfy detailed balance with the kernel.
private theorem weight_balance (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2)
    (i j : Fin (N + 1)) :
    weight N m ε i * BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N i j =
      weight N m ε j * BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N j i := by
  unfold BirthDeathChain.prob
  by_cases h1 : (j : ℕ) = i + 1
  · have h2' : ¬ (i : ℕ) = j + 1 := by omega
    have h3 : (i : ℕ) + 1 = j := h1.symm
    rw [ite_eq_left h1, ite_eq_right h2', ite_eq_left h3, h1]
    exact weight_up N m h0 h2 (by omega)
  · by_cases h2' : (j : ℕ) + 1 = i
    · have h3 : (i : ℕ) = j + 1 := h2'.symm
      rw [ite_eq_right h1, ite_eq_left h2', ite_eq_left h3, h3]
      exact (weight_up N m h0 h2 (by omega)).symm
    · have h3 : ¬ (i : ℕ) = j + 1 := fun h => h2' h.symm
      have h4 : ¬ (i : ℕ) + 1 = j := fun h => h1 h.symm
      rw [ite_eq_right h1, ite_eq_right h2', ite_eq_right h3, ite_eq_right h4]
      by_cases h5 : j = i
      · subst h5
        rfl
      · rw [ite_eq_right h5, ite_eq_right (fun h => h5 h.symm), mul_zero, mul_zero]

private theorem upProb_pos (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) {z : ℕ} (hz : z < N) :
    0 < upProb N m ε z := by
  have hN : (0 : ℝ) < (N - z : ℝ) := by
    have : (z : ℝ) < N := by exact_mod_cast hz
    linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hz)
  have hf : 0 < (if m ≤ z then 1 - ε else 0) + ε / 2 := by
    split_ifs <;> linarith
  unfold upProb
  positivity

-- Every state keeps its count with positive probability.
private theorem stay_pos (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) {z : ℕ} (hz : z ≤ N) :
    0 < 1 - upProb N m ε z - downProb N m ε z := by
  have a1 : (if m ≤ z then 1 - ε else 0) + ε / 2 < 1 := by split_ifs <;> linarith
  have b1 : (if z ≤ m then 1 - ε else 0) + ε / 2 < 1 := by split_ifs <;> linarith
  have a0 := (factor_mem h0.le h2.le (m ≤ z)).1
  have b0 := (factor_mem h0.le h2.le (z ≤ m)).1
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [upProb, downProb]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hzr : (z : ℝ) ≤ N := by exact_mod_cast hz
  have hlt : upProb N m ε z + downProb N m ε z < 1 := by
    unfold upProb downProb
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_one hNr]
    rcases eq_or_lt_of_le (Nat.zero_le z) with hz0 | hz0
    · subst hz0
      simp only [CharP.cast_eq_zero, sub_zero, zero_mul, add_zero]
      nlinarith
    · have : (0 : ℝ) < z := by exact_mod_cast hz0
      nlinarith
  linarith

-- The kernel as a row-stochastic matrix.
private theorem mem_rowStochastic (N m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h2 : ε ≤ 2) :
    Matrix.of (BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N) ∈
      Matrix.rowStochastic ℝ (Fin (N + 1)) :=
  Matrix.mem_rowStochastic_iff_sum.2
    ⟨(revisionKernel N m h0 h2).nonneg, (revisionKernel N m h0 h2).row_sum⟩

-- Every entry of the `n`-th power between states at distance at most `n` is positive.
private theorem pow_entry_pos (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) :
    ∀ n (i j : Fin (N + 1)),
      0 ≤ (Matrix.of (BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N) ^ n) i j ∧
      ((i : ℕ) ≤ j + n → (j : ℕ) ≤ i + n →
        0 < (Matrix.of (BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N) ^ n) i j) := by
  set A := Matrix.of (BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N) with hA
  have hnn : ∀ i j, 0 ≤ A i j := (revisionKernel N m h0.le h2.le).nonneg
  intro n
  induction n with
  | zero =>
    intro i j
    refine ⟨by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num, fun h1 h2' => ?_⟩
    have : i = j := Fin.ext (by omega)
    subst this
    simp
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    have hsum_nn : ∀ w, 0 ≤ (A ^ n) i w * A w j := fun w => mul_nonneg (ih i w).1 (hnn w j)
    refine ⟨Finset.sum_nonneg fun w _ => hsum_nn w, fun h1 h2' => ?_⟩
    have key : ∃ w : Fin (N + 1), 0 < (A ^ n) i w * A w j := by
      have hj := j.isLt
      have hi := i.isLt
      by_cases hc : (i : ℕ) ≤ j + n ∧ (j : ℕ) ≤ i + n
      · refine ⟨j, mul_pos ((ih i j).2 hc.1 hc.2) ?_⟩
        change 0 < BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N j j
        unfold BirthDeathChain.prob
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        exact stay_pos N m h0 h2 (by omega)
      · by_cases hij : (j : ℕ) > i + n
        · refine ⟨⟨j - 1, by omega⟩, mul_pos ((ih i _).2 (by simp; omega) (by simp; omega)) ?_⟩
          change 0 < BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N ⟨j - 1, _⟩ j
          unfold BirthDeathChain.prob
          rw [ite_eq_left (by simp; omega)]
          exact upProb_pos N m h0 h2 (by simp; omega)
        · refine ⟨⟨j + 1, by omega⟩, mul_pos ((ih i _).2 (by simp; omega) (by simp; omega)) ?_⟩
          change 0 < BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N ⟨j + 1, _⟩ j
          unfold BirthDeathChain.prob
          rw [ite_eq_right (by simp; omega), ite_eq_left (by simp)]
          exact downProb_pos N m h0 h2 (by omega)
    obtain ⟨w, hw⟩ := key
    exact lt_of_lt_of_le hw (Finset.single_le_sum (fun w _ => hsum_nn w) (Finset.mem_univ w))

-- Some power of the kernel has positive entries.
private theorem isPrimitive (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) :
    (Matrix.of (BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N)).IsPrimitive :=
  ⟨(revisionKernel N m h0.le h2.le).nonneg,
    ⟨N + 1, by omega, fun i j => (pow_entry_pos N m h0 h2 (N + 1) i j).2 (by omega) (by omega)⟩⟩

-- The matrix powers of the kernel.
private theorem matPow_eq (N m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h2 : ε ≤ 2) (n : ℕ) :
    (revisionKernel N m h0 h2).matPow n =
      Matrix.of (BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N) ^ n := by
  induction n with
  | zero =>
    funext i j
    simp [StochasticMatrix.matPow, Matrix.one_apply]
  | succ n ih =>
    funext i j
    rw [pow_succ', Matrix.mul_apply, StochasticMatrix.matPow, ih]
    rfl

/-- **For $0 < \varepsilon < 2$, the normalized weights are the only stationary distribution of the
revision chain, are in detailed balance with it, and are the limit of its $n$-step transition
probabilities from every state.** Let $N, m \in \mathbb{N}$, $0 < \varepsilon < 2$,
$\rho = \varepsilon / (2 - \varepsilon)$, $w(z) = \binom{N}{z} \rho^{2 \min(z, m) - z}$ and
$\pi_\varepsilon(z) = w(z) / \sum_y w(y)$ for $z \in \{0, \dots, N\}$. Let $P$ be the matrix on
$\{0, \dots, N\}$ with $P(z, z + 1) = u(z) = \frac{N - z}{N}([m \le z](1 - \varepsilon) +
\varepsilon / 2)$, $P(z, z - 1) = v(z) = \frac{z}{N}([z \le m](1 - \varepsilon) +
\varepsilon / 2)$, $P(z, z) = 1 - u(z) - v(z)$ and all other entries $0$. Then:

1. $\pi_\varepsilon(z) > 0$ for every $z$, and $\sum_z \pi_\varepsilon(z) = 1$;
2. a probability distribution $\pi$ on $\{0, \dots, N\}$ satisfies
   $\sum_y \pi(y) P(y, z) = \pi(z)$ for every $z$ if and only if $\pi = \pi_\varepsilon$, and
   $\pi_\varepsilon(y) P(y, z) = \pi_\varepsilon(z) P(z, y)$ for all $y, z$;
3. $(P^n)(x, z) \to \pi_\varepsilon(z)$ as $n \to \infty$, for all $x, z$.

Source: in substance, the stationary law of a birth-and-death chain and, for the uniqueness in item
2 and for item 3, the convergence theorem for a chain with a power of positive entries, D. A. Levin,
Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society,
2017, Theorem 4.9. For $\varepsilon = 1$ the chain is the lazy Ehrenfest urn and $\pi_1$ is the
binomial law with parameter $1/2$: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing
Times*, 2nd ed., American Mathematical Society, 2017, Section 2.3. Item 2 also follows, through the
rate matrix $P - I$, from the stationary law of a finite birth-and-death chain in continuous time
(not formalized): K. Sigman, *Continuous-Time Markov Chains*, §1.13, item 2. Derived here: the
closed form of $\pi_\varepsilon$ for this chain, with its proof. -/
theorem stationaryLaw_spec (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) :
    (∀ z, 0 < stationaryLaw N m ε z) ∧ ∑ z, stationaryLaw N m ε z = 1 ∧
    (∀ π : Distribution N,
      ((revisionKernel N m h0.le h2.le).IsStationary π ↔ π.val = stationaryLaw N m ε) ∧
      (π.val = stationaryLaw N m ε → (revisionKernel N m h0.le h2.le).DetailedBalance π)) ∧
    ∀ x z : Fin (N + 1), Tendsto (fun n => (revisionKernel N m h0.le h2.le).matPow n x z) atTop
      (𝓝 (stationaryLaw N m ε z)) := by
  have hS := sum_weight_pos N m h0 h2
  have hpos : ∀ z, 0 < stationaryLaw N m ε z :=
    fun z => div_pos (weight_pos N m h0 h2 (Nat.lt_succ_iff.1 z.isLt)) hS
  have hsum : ∑ z, stationaryLaw N m ε z = 1 := by
    simp only [stationaryLaw]
    rw [← Finset.sum_div, div_self hS.ne']
  let μ : Distribution N := ⟨stationaryLaw N m ε, fun z => (hpos z).le, hsum⟩
  have hdb : ∀ π : Distribution N, π.val = stationaryLaw N m ε →
      (revisionKernel N m h0.le h2.le).DetailedBalance π := by
    intro π hπ i j
    change π.val i * BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N i j =
      π.val j * BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N j i
    rw [hπ]
    simp only [stationaryLaw, stationaryWeight_eq, div_mul_eq_mul_div]
    rw [weight_balance N m h0 h2 i j]
  have hμ : Matrix.vecMul (stationaryLaw N m ε)
      (Matrix.of (BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N)) =
      stationaryLaw N m ε := by
    funext j
    exact (revisionKernel N m h0.le h2.le).detailedBalance_isStationary μ (hdb μ rfl) j
  have hP := mem_rowStochastic N m h0.le h2.le
  have hprim := isPrimitive N m h0 h2
  refine ⟨hpos, hsum, fun π => ⟨⟨fun hst => ?_, fun hπ =>
      (revisionKernel N m h0.le h2.le).detailedBalance_isStationary π (hdb π hπ)⟩, hdb π⟩,
    fun x z => ?_⟩
  · have hst' : Matrix.vecMul π.val
        (Matrix.of (BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N)) = π.val :=
      funext hst
    exact (MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique hP hprim
      (fun z => (hpos z).le) hsum hμ π.sum_one hst').symm
  · rw [show (fun n => (revisionKernel N m h0.le h2.le).matPow n x z) =
        fun n => (Matrix.of (BirthDeathChain.prob (upProb N m ε) (downProb N m ε) N) ^ n) x z from
      funext fun n => by rw [matPow_eq]]
    exact MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply hP hprim
      (fun z => (hpos z).le) hsum hμ x z

/-! ### The limit of rare mistakes -/

-- With a common shift of the exponents, the law is a ratio of polynomials in `ε / (2 - ε)`.
private theorem stationaryLaw_eq_shift (N m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2)
    (k : Fin (N + 1) → ℕ) (s : ℤ) (he : ∀ z : Fin (N + 1), expo m z = k z + s)
    (z : Fin (N + 1)) :
    stationaryLaw N m ε z = (N.choose z : ℝ) * (ε / (2 - ε)) ^ k z /
      ∑ y : Fin (N + 1), (N.choose y : ℝ) * (ε / (2 - ε)) ^ k y := by
  have hr : ε / (2 - ε) ≠ 0 := (div_pos h0 (by linarith)).ne'
  have hw : ∀ y : Fin (N + 1), stationaryWeight N m ε y =
      (N.choose y : ℝ) * (ε / (2 - ε)) ^ k y * (ε / (2 - ε)) ^ s := by
    intro y
    rw [stationaryWeight_eq, weight, he y, zpow_add₀ hr, zpow_natCast, mul_assoc]
  simp only [stationaryLaw, hw, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (zpow_ne_zero s hr)

-- The limit as `ε → 0+` when the shifted exponents vanish somewhere.
private theorem tendsto_of_expo (N m : ℕ) (k : Fin (N + 1) → ℕ) (s : ℤ)
    (he : ∀ z : Fin (N + 1), expo m z = k z + s) (hk : ∃ y, k y = 0) :
    Tendsto (stationaryLaw N m) (𝓝[>] 0) (𝓝 (fun z => (N.choose z : ℝ) * 0 ^ k z /
      ∑ y : Fin (N + 1), (N.choose y : ℝ) * 0 ^ k y)) := by
  set G : ℝ → Fin (N + 1) → ℝ := fun r z => (N.choose z : ℝ) * r ^ k z /
    ∑ y : Fin (N + 1), (N.choose y : ℝ) * r ^ k y with hG
  have hden : (∑ y : Fin (N + 1), (N.choose y : ℝ) * 0 ^ k y) ≠ 0 := by
    obtain ⟨y₀, hy₀⟩ := hk
    refine (Finset.sum_pos' (fun y _ => by positivity) ⟨y₀, Finset.mem_univ _, ?_⟩).ne'
    rw [hy₀, pow_zero, mul_one]
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 y₀.isLt)
  have hGc : ContinuousAt G 0 := by
    refine continuousAt_pi.2 fun z => ?_
    have hnum : ContinuousAt (fun r : ℝ => (N.choose z : ℝ) * r ^ k z) 0 :=
      (continuous_const.mul (continuous_pow _)).continuousAt
    have hd : ContinuousAt (fun r : ℝ => ∑ y : Fin (N + 1), (N.choose y : ℝ) * r ^ k y) 0 :=
      (continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_pow _)).continuousAt
    exact hnum.div hd hden
  have hr : Tendsto (fun ε : ℝ => ε / (2 - ε)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun ε : ℝ => ε / (2 - ε)) 0 :=
      ContinuousAt.div continuousAt_id (continuousAt_const.sub continuousAt_id)
        (show (2 : ℝ) - 0 ≠ 0 by norm_num)
    have h := this.tendsto
    simp only [sub_zero, zero_div] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hlim := hGc.tendsto.comp hr
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with ε hε
  funext z
  exact (stationaryLaw_eq_shift N m hε.1 hε.2 k s he z).symm

/-- **As $\varepsilon \to 0^+$, the normalized weights tend to the point mass at all-$A$ if $2m <
N$, to the point mass at all-$B$ if $2m > N$, and to the mean of these two point masses if $2m =
N$.** Let $N, m \in \mathbb{N}$ and, for every real $\varepsilon$, $\pi_\varepsilon(z) = w(z) /
\sum_y w(y)$ for $z \in \{0, \dots, N\}$, with $w(z) = \binom{N}{z} \rho^{2 \min(z, m) - z}$ and
$\rho = \varepsilon / (2 - \varepsilon)$. As $\varepsilon \to 0$ through positive values,
$\pi_\varepsilon$ tends to the point mass at $z = N$ if $2m < N$, to the point mass at $z = 0$ if
$2m > N$, and to the law with mass $1/2$ at $z = 0$ and $1/2$ at $z = N$ if $2m = N$. For $N = 0$
the only state is $z = 0 = N$, and the limit is the point mass there.

Source: in substance, the selection as mistakes vanish of the convention with the larger basin of
attraction is in M. Kandori, G. J. Mailath and R. Rob, *Learning, Mutation, and Long Run Equilibria
in Games*, Econometrica 61 (1993), for their process. Derived here: this form for one revising
player per step, with the tie at $2m = N$, with its proof. -/
theorem tendsto_stationaryLaw (N m : ℕ) :
    (2 * m < N → Tendsto (stationaryLaw N m) (𝓝[>] 0) (𝓝 (Pi.single (Fin.last N) 1))) ∧
    (N < 2 * m → Tendsto (stationaryLaw N m) (𝓝[>] 0) (𝓝 (Pi.single 0 1))) ∧
    (2 * m = N → Tendsto (stationaryLaw N m) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) • (Pi.single 0 1 + Pi.single (Fin.last N) 1)))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · set k : Fin (N + 1) → ℕ := fun z => if m ≤ (z : ℕ) then N - z else N - 2 * m + z with hk
    have he : ∀ z : Fin (N + 1), expo m z = k z + ((2 * m : ℕ) - N : ℤ) := by
      intro z
      have := z.isLt
      simp only [hk, expo]
      split_ifs <;> omega
    have hval : ∀ y : Fin (N + 1), (N.choose y : ℝ) * 0 ^ k y =
        if y = Fin.last N then 1 else 0 := by
      intro y
      by_cases hy : y = Fin.last N
      · subst hy
        simp [hk, show m ≤ N by omega]
      · have hyN : (y : ℕ) ≠ N := fun h' => hy (Fin.ext (by simp [h']))
        have hky : k y ≠ 0 := by
          have := y.isLt
          simp only [hk]
          split_ifs <;> omega
        rw [zero_pow hky, mul_zero, ite_eq_right hy]
    have h1 := tendsto_of_expo N m k _ he ⟨Fin.last N, by simp [hk, show m ≤ N by omega]⟩
    convert h1 using 2
    funext z
    rw [hval, Finset.sum_congr rfl fun y _ => hval y, Finset.sum_ite_eq']
    simp [Pi.single_apply]
  · set k : Fin (N + 1) → ℕ := fun z => if (z : ℕ) ≤ m then z else 2 * m - z with hk
    have he : ∀ z : Fin (N + 1), expo m z = k z + 0 := by
      intro z
      have := z.isLt
      simp only [hk, expo]
      split_ifs <;> omega
    have hval : ∀ y : Fin (N + 1), (N.choose y : ℝ) * 0 ^ k y = if y = 0 then 1 else 0 := by
      intro y
      by_cases hy : y = 0
      · subst hy
        simp [hk]
      · have hy0 : (y : ℕ) ≠ 0 := fun h' => hy (Fin.ext (by simp [h']))
        have hky : k y ≠ 0 := by
          have := y.isLt
          simp only [hk]
          split_ifs <;> omega
        rw [zero_pow hky, mul_zero, ite_eq_right hy]
    have h1 := tendsto_of_expo N m k _ he ⟨0, by simp [hk]⟩
    convert h1 using 2
    funext z
    rw [hval, Finset.sum_congr rfl fun y _ => hval y, Finset.sum_ite_eq']
    simp [Pi.single_apply]
  · set k : Fin (N + 1) → ℕ := fun z => if (z : ℕ) ≤ m then z else N - z with hk
    have he : ∀ z : Fin (N + 1), expo m z = k z + 0 := by
      intro z
      have := z.isLt
      simp only [hk, expo]
      split_ifs <;> omega
    have h1 := tendsto_of_expo N m k _ he ⟨0, by simp [hk]⟩
    convert h1 using 2
    funext z
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hm : m = 0 := by omega
      subst hm
      have hz : z = 0 := Fin.ext (by have := z.isLt; simp)
      subst hz
      simp [hk]
      norm_num
    · have hne : (0 : Fin (N + 1)) ≠ Fin.last N := fun h' => by
        have := congrArg Fin.val h'
        simp at this
        omega
      have hval : ∀ y : Fin (N + 1), (N.choose y : ℝ) * 0 ^ k y =
          (if y = 0 then 1 else 0) + (if y = Fin.last N then 1 else 0) := by
        intro y
        by_cases hy : y = 0
        · subst hy
          simp [hk, hne]
        · by_cases hy' : y = Fin.last N
          · subst hy'
            simp [hk, hy, show ¬ N ≤ m by omega]
          · have hy0 : (y : ℕ) ≠ 0 := fun h' => hy (Fin.ext (by simp [h']))
            have hyN : (y : ℕ) ≠ N := fun h' => hy' (Fin.ext (by simp [h']))
            have hky : k y ≠ 0 := by
              have := y.isLt
              simp only [hk]
              split_ifs <;> omega
            rw [zero_pow hky, mul_zero, ite_eq_right hy, ite_eq_right hy', add_zero]
      rw [hval, Finset.sum_congr rfl fun y _ => hval y, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, Pi.smul_apply, Pi.add_apply, Pi.single_apply,
        smul_eq_mul]
      ring

/-! ### Payoffs and the threshold -/

/-- **Number of counts at which $B$ pays strictly more than $A$.** For real numbers $a, b, c, d$
and $N \in \mathbb{N}$, the number of $k \in \{0, \dots, N - 1\}$ with
$k(a - c) < (N - 1 - k)(d - b)$. With payoffs $u(A, A) = a$, $u(A, B) = b$, $u(B, A) = c$ and
$u(B, B) = d$, these are the numbers $k$ of players of $A$ among the other $N - 1$ players at which
$B$ pays strictly more than $A$.

Source: the threshold of the best responses in the process of M. Kandori, G. J. Mailath and R. Rob,
*Learning, Mutation, and Long Run Equilibria in Games*, Econometrica 61 (1993); written here as a
count. -/
noncomputable def threshold (a b c d : ℝ) (N : ℕ) : ℕ :=
  #{k ∈ range N | ((k : ℕ) : ℝ) * (a - c) < (N - 1 - (k : ℕ)) * (d - b)}

-- The threshold is at most `k` exactly when `A` is a best response at `k`.
private theorem threshold_le_iff {a b c d : ℝ} (h : 0 < (a - c) + (d - b)) {N k : ℕ}
    (hk : k < N) :
    threshold a b c d N ≤ k ↔ (N - 1 - k : ℝ) * (d - b) ≤ k * (a - c) := by
  have mono : ∀ i j : ℕ, i ≤ j → (j : ℝ) * (a - c) - (N - 1 - j) * (d - b) -
      ((i : ℝ) * (a - c) - (N - 1 - i) * (d - b)) = ((j : ℝ) - i) * ((a - c) + (d - b)) :=
    fun i j _ => by ring
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hsub : range (k + 1) ⊆
        {j ∈ range N | ((j : ℕ) : ℝ) * (a - c) < (N - 1 - (j : ℕ)) * (d - b)} := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      have e := mono j k hjk
      have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
      nlinarith
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    unfold threshold at hle
    omega
  · intro hge
    have hsub :
        {j ∈ range N | ((j : ℕ) : ℝ) * (a - c) < (N - 1 - (j : ℕ)) * (d - b)} ⊆ range k := by
      intro j hj
      obtain ⟨-, hj2⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_range.2 ?_
      by_contra hkj
      push Not at hkj
      have e := mono k j hkj
      have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
      nlinarith
    have := Finset.card_le_card hsub
    simpa [threshold] using this

/-- **For payoffs with $(a - c) + (d - b) > 0$, $A$ is a best response at $k$ exactly when the
threshold is at most $k$; as $\varepsilon \to 0^+$ the normalized weights of the threshold tend to
the point mass at all-$A$ when $d - b < a - c$ and $2(a - c) \le N((a - c) - (d - b))$, and to the
point mass at all-$B$ when $a - c < d - b$ and $2(d - b) < N((d - b) - (a - c))$.** Let
$a, b, c, d$ be real numbers with $(a - c) + (d - b) > 0$, let $N \in \mathbb{N}$, and let $m$ be
the number of $k \in \{0, \dots, N - 1\}$ with $k(a - c) < (N - 1 - k)(d - b)$. For every real
$\varepsilon$ let $\pi_\varepsilon(z) = w(z) / \sum_y w(y)$ for $z \in \{0, \dots, N\}$, with
$w(z) = \binom{N}{z} \rho^{2 \min(z, m) - z}$ and $\rho = \varepsilon / (2 - \varepsilon)$. Then:

1. for every $k < N$, $m \le k$ if and only if $k c + (N - 1 - k) d \le k a + (N - 1 - k) b$;
2. if $d - b < a - c$ and $2(a - c) \le N((a - c) - (d - b))$, then $\pi_\varepsilon$ tends to the
   point mass at $z = N$ as $\varepsilon \to 0$ through positive values;
3. if $a - c < d - b$ and $2(d - b) < N((d - b) - (a - c))$, then $\pi_\varepsilon$ tends to the
   point mass at $z = 0$ as $\varepsilon \to 0$ through positive values.

With payoffs $u(A, A) = a$, $u(A, B) = b$, $u(B, A) = c$ and $u(B, B) = d$, item 1 says that a
player who meets $k$ players of $A$ among the other $N - 1$ finds $A$ a best response, ties
included, exactly when $m \le k$. The hypothesis allows $a - c \le 0$ or $d - b \le 0$, games that
are not coordination games.

Source: in a coordination game, $a > c$ and $d > b$, risk dominance of $A$ in the sense of J. C.
Harsanyi and R. Selten, *A General Theory of Equilibrium Selection in Games*, MIT Press, 1988, is
$a - c > d - b$; in substance, the selection of the risk-dominant convention in large populations as
mistakes vanish is in M. Kandori, G. J. Mailath and R. Rob, *Learning, Mutation, and Long Run
Equilibria in Games*, Econometrica 61 (1993), and in H. P. Young, *The Evolution of Conventions*,
Econometrica 61 (1993). Derived here: the conditions on $N$, with their proofs. -/
theorem riskDominant_selected {a b c d : ℝ} (h : 0 < (a - c) + (d - b)) (N : ℕ) :
    (∀ k < N, threshold a b c d N ≤ k ↔
      (k : ℝ) * c + (N - 1 - k) * d ≤ k * a + (N - 1 - k) * b) ∧
    (d - b < a - c → 2 * (a - c) ≤ N * ((a - c) - (d - b)) →
      Tendsto (stationaryLaw N (threshold a b c d N)) (𝓝[>] 0)
        (𝓝 (Pi.single (Fin.last N) 1))) ∧
    (a - c < d - b → 2 * (d - b) < N * ((d - b) - (a - c)) →
      Tendsto (stationaryLaw N (threshold a b c d N)) (𝓝[>] 0) (𝓝 (Pi.single 0 1))) := by
  refine ⟨fun k hk => ?_, fun hab hN => ?_, fun hab hN => ?_⟩
  · rw [threshold_le_iff h hk]
    constructor <;> intro h' <;> linarith
  · refine (tendsto_stationaryLaw N _).1 ?_
    obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' N
    · subst hq
      have hq1 : 1 ≤ q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        push_cast at hN
        linarith
      have hle : threshold a b c d (2 * q) ≤ q - 1 := by
        rw [threshold_le_iff h (by omega)]
        have hc : ((q - 1 : ℕ) : ℝ) = q - 1 := by
          rw [Nat.cast_sub hq1]
          simp
        rw [hc]
        push_cast at hN ⊢
        nlinarith
      omega
    · subst hq
      have hle : threshold a b c d (2 * q + 1) ≤ q := by
        rw [threshold_le_iff h (by omega)]
        push_cast
        have hq0 : (0 : ℝ) ≤ q := by positivity
        nlinarith
      omega
  · refine (tendsto_stationaryLaw N _).2.1 ?_
    obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' N
    · subst hq
      have hq1 : 1 ≤ q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        push_cast at hN
        linarith
      have hgt : ¬ threshold a b c d (2 * q) ≤ q := by
        rw [threshold_le_iff h (by omega)]
        push_cast at hN ⊢
        push Not
        nlinarith
      omega
    · subst hq
      have hq1 : 1 ≤ q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        push_cast at hN
        linarith
      have hgt : ¬ threshold a b c d (2 * q + 1) ≤ q := by
        rw [threshold_le_iff h (by omega)]
        push_cast
        push Not
        have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        nlinarith
      omega

end MathlibExt.GameTheory.RiskDominanceSelection
