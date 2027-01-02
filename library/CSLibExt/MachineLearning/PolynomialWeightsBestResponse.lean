/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PolynomialWeightsMinimax
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Multiplicative weights against best responses solve zero-sum games

A matrix game $M : I \to J \to [0, 1]$ on finite nonempty sets, with $|I| = n \ge 1$, makes the row
player pay $M(i, j)$ to the column player: the row player minimizes and the column player
maximizes. A mixed strategy $p$ of the row player concedes $\max_j \sum_i p(i) M(i, j)$
(`colValue`), and a mixed strategy $q$ of the column player secures $\min_i \sum_j q(j) M(i, j)$
(`rowValue`). A value of the game is a number $v$ with
$\min_i \sum_j q(j) M(i, j) \le v \le \max_j \sum_i p(i) M(i, j)$ for all mixed strategies $p$ and
$q$, and `exists_value` gives one.

In round $t$ the row player plays $p_t$ of the multiplicative weights (polynomial weights)
algorithm with rate $\varepsilon/2$ (`polynomialWeights`) on the losses $i \mapsto M(i, j_s)$ of
the earlier rounds $s < t$, and the column player answers with a best response $j_t$ to $p_t$.
For $0 < \varepsilon \le 1$, $T \ge 1$ and $T \ge 4 \log n / \varepsilon^2$:

* the average $\bar p = \frac1T \sum_{t < T} p_t$ concedes at most $v + \varepsilon$;
* the empirical law $\bar q$ of $j_0, \dots, j_{T-1}$ secures at least $v - \varepsilon$;
* the average payoff $\frac1T \sum_{t < T} \sum_i p_t(i) M(i, j_t)$ lies between $v$ and
  $v + \varepsilon$.

Every game and every rate have such a run (`exists_bestResponses`). The proof uses the regret
bound $\eta \sum_t |\ell_t(i)| + \log n / \eta$ of `polynomialWeights_regret` with
$\eta = \varepsilon/2$.

In `minimax_of_selfPlay` both players run polynomial weights, with the capped rate
$\min(\sqrt{\log n / T}, 1/2)$ on losses rescaled by the range of $M$, and the bound is on the
duality gap of the two averages. There the column player learns and does not best respond, so that
theorem gives neither the empirical law of the best responses nor the average payoff, and not the
rate $\varepsilon/2$ with $T \ge 4 \log n / \varepsilon^2$ rounds.

* `exists_bestResponses`: a run with best responses exists for every game and every rate.
* `exists_value`: every real matrix game has a value.
* `bestResponse_gap`: the three bounds.

**Reading.** In matching pennies, where the row player pays $1$ when the two choices are equal and
$0$ otherwise, the value is $1/2$. With $\varepsilon = 1/4$ and $T = 45 \ge 64 \log 2$ rounds, the
average strategy concedes at most $3/4$, the empirical law of the best responses secures at least
$1/4$, and the average payoff lies between $1/2$ and $3/4$.
-/

@[expose] public section

namespace Cslib.MachineLearning.PolynomialWeights

open Finset Convexity

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

-- A column that maximizes the expected entry against the row strategy `p`.
private noncomputable def bestCol (M : I → J → ℝ) (p : I → ℝ) : J :=
  Classical.choose (exists_max_image univ (fun j => ∑ i, p i * M i j) univ_nonempty)

omit [Nonempty I] in
-- The column `bestCol M p` is a best response to `p`.
private theorem le_bestCol (M : I → J → ℝ) (p : I → ℝ) (j : J) :
    ∑ i, p i * M i j ≤ ∑ i, p i * M i (bestCol M p) :=
  (Classical.choose_spec
    (exists_max_image univ (fun j => ∑ i, p i * M i j) univ_nonempty)).2 j (mem_univ j)

-- The row player's weights when the column player best responds in every round.
private noncomputable def brWeights (M : I → J → ℝ) (η : ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun i => brWeights M η t i *
      (1 - η * M i (bestCol M fun i' => brWeights M η t i' / ∑ k, brWeights M η t k))

omit [Nonempty I] [Fintype J] in
/-- **For every real matrix game $M : I \to J \to \mathbb{R}$ on finite nonempty sets and every rate
$\eta$, there is a sequence of columns $j_0, j_1, \dots$ in which every $j_t$ is a best response to
the play $p_t$ of multiplicative weights with rate $\eta$ on the losses $i \mapsto M(i, j_s)$ of the
rounds $s < t$.** Here $p_t(i) = w_t(i) / \sum_k w_t(k)$, with $w_0 = 1$ and
$w_{s+1}(i) = w_s(i) (1 - \eta M(i, j_s))$, and a best response $j_t$ maximizes
$\sum_i p_t(i) M(i, j)$ over the columns $j$.

Source: derived here. -/
theorem exists_bestResponses [Finite J] (M : I → J → ℝ) (η : ℝ) :
    ∃ col : ℕ → J, ∀ t j,
      ∑ i, polynomialWeights η (fun s i => M i (col s)) t i * M i j ≤
        ∑ i, polynomialWeights η (fun s i => M i (col s)) t i * M i (col t) := by
  have := Fintype.ofFinite J
  set col : ℕ → J := fun t => bestCol M fun i => brWeights M η t i / ∑ k, brWeights M η t k
    with hcol
  have hw : ∀ t, weight η (fun s i => M i (col s)) t = brWeights M η t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i
      simp only [weight]
      rw [ih]
      rfl
  refine ⟨col, fun t j => ?_⟩
  have hp : polynomialWeights η (fun s i => M i (col s)) t =
      fun i => brWeights M η t i / ∑ k, brWeights M η t k := by
    funext i
    simp only [polynomialWeights, hw]
  rw [hp]
  exact le_bestCol M _ j

/-- **Every real matrix game $M : I \to J \to \mathbb{R}$ on finite nonempty sets has a value: a
number $v$ with $\min_i \sum_j q(j) M(i, j) \le v \le \max_j \sum_i p(i) M(i, j)$ for all mixed
strategies $p$ of the row player and $q$ of the column player.** The row player pays $M(i, j)$, and
a mixed strategy is a point of the probability simplex.

Source: derived here, from the minimax theorem for matrix games. -/
theorem exists_value (M : I → J → ℝ) :
    ∃ v : ℝ, ∀ (p : StdSimplex ℝ I) (q : StdSimplex ℝ J),
      rowValue M q.weights ≤ v ∧ v ≤ colValue M p.weights := by
  obtain ⟨p, q, hp, hq⟩ := exists_selfPlay M 1
  obtain ⟨-, qstar, pstar, hq', hp', heq, -⟩ :=
    minimax_of_selfPlay M le_rfl p q (fun t _ => hp t) (fun t _ => hq t)
  exact ⟨rowValue M qstar.weights, fun p' q' => ⟨hq' q', heq.le.trans (hp' p')⟩⟩

/-- **For $M : I \to J \to [0, 1]$, $|I| = n \ge 1$, $J$ finite nonempty, $0 < \varepsilon \le 1$
and $T \ge 4 \log n / \varepsilon^2$, $T \ge 1$, multiplicative weights with rate $\varepsilon/2$
against best responses solve the zero-sum game to accuracy $\varepsilon$: the average strategy
concedes at most $v + \varepsilon$, the empirical law of the best responses secures at least
$v - \varepsilon$, and the average payoff lies between $v$ and $v + \varepsilon$.** Here the row
player pays $M(i, j)$ and $v$ is a value of the game. For $t < T$, $p_t$ is the play of
multiplicative weights with rate $\varepsilon/2$ on the losses $i \mapsto M(i, j_s)$ of the rounds
$s < t$, and $j_t$ is a best response to $p_t$. Write $\bar p = \frac1T \sum_{t < T} p_t$ and
$\bar q(j)$ for the fraction of the rounds $t < T$ with $j_t = j$. Then
$\max_j \sum_i \bar p(i) M(i, j) \le v + \varepsilon$,
$\min_i \sum_j \bar q(j) M(i, j) \ge v - \varepsilon$ and
$v \le \frac1T \sum_{t < T} \sum_i p_t(i) M(i, j_t) \le v + \varepsilon$.

Source: in substance, Y. Freund and R. E. Schapire, Adaptive game playing using multiplicative
weights, Games and Economic Behavior 29 (1999), and S. Arora, E. Hazan and S. Kale, The
multiplicative weights update method: a meta-algorithm and applications, Theory of Computing 8
(2012). -/
theorem bestResponse_gap [DecidableEq J] (M : I → J → ℝ) (hM : ∀ i j, M i j ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ} (hT : 1 ≤ T)
    (hTε : 4 * Real.log (Fintype.card I) / ε ^ 2 ≤ T) (p : ℕ → I → ℝ) (col : ℕ → J)
    (hp : ∀ t < T, p t = polynomialWeights (ε / 2) (fun s i => M i (col s)) t)
    (hcol : ∀ t < T, ∀ j, ∑ i, p t i * M i j ≤ ∑ i, p t i * M i (col t)) {v : ℝ}
    (hv : ∀ (p' : StdSimplex ℝ I) (q' : StdSimplex ℝ J),
      rowValue M q'.weights ≤ v ∧ v ≤ colValue M p'.weights) :
    colValue M (fun i => (∑ t ∈ range T, p t i) / T) ≤ v + ε ∧
      v - ε ≤ rowValue M (fun j => (#{t ∈ range T | col t = j} : ℝ) / T) ∧
      v ≤ (∑ t ∈ range T, ∑ i, p t i * M i (col t)) / T ∧
      (∑ t ∈ range T, ∑ i, p t i * M i (col t)) / T ≤ v + ε := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set S := ∑ t ∈ range T, ∑ i, p t i * M i (col t) with hS
  -- every factor of the weights is positive, so the plays are mixed strategies
  have hlt : ∀ s < T, ∀ i, ε / 2 * M i (col s) < 1 := fun s _ i => by
    have := hM i (col s)
    nlinarith [this.1, this.2]
  have hpmem : ∀ t < T, (∀ i, 0 ≤ p t i) ∧ ∑ i, p t i = 1 := by
    intro t ht
    have hlt' : ∀ s < t, ∀ i, ε / 2 * M i (col s) < 1 := fun s hs => hlt s (by omega)
    rw [hp t ht]
    refine ⟨fun i => div_nonneg (weight_pos hlt' i).le
      (sum_pos (fun j _ => weight_pos hlt' j) univ_nonempty).le, sum_polynomialWeights hlt'⟩
  -- the best response pays at least the value in every round
  have hround : ∀ t < T, v ≤ ∑ i, p t i * M i (col t) := by
    intro t ht
    obtain ⟨h0, h1⟩ := hpmem t ht
    have h := (hv (StdSimplex.ofWeights (p t) h0 h1) (StdSimplex.single (Classical.arbitrary J))).2
    rw [show ⇑(StdSimplex.ofWeights (p t) h0 h1).weights = p t from
      funext (StdSimplex.ofWeights_weights _ h0 h1)] at h
    exact h.trans (sup'_le _ _ fun j _ => hcol t ht j)
  have hlow : (T : ℝ) * v ≤ S := by
    have h := sum_le_sum fun t ht => hround t (mem_range.1 ht)
    simpa [sum_const, card_range, nsmul_eq_mul] using h
  -- the regret of polynomial weights against every row
  have hreg : ∀ i₀, S ≤ ∑ t ∈ range T, M i₀ (col t) + ε * T := by
    intro i₀
    have h := polynomialWeights_regret.1 (ε / 2) (fun s i => M i (col s)) T i₀ (by positivity)
      (by linarith) (fun t _ j => ⟨by linarith [(hM j (col t)).1], (hM j (col t)).2⟩)
    have hS' : S = ∑ t ∈ range T, ∑ j, polynomialWeights (ε / 2) (fun s i => M i (col s)) t j *
        M j (col t) := sum_congr rfl fun t ht => by rw [hp t (mem_range.1 ht)]
    have habs : ∑ t ∈ range T, |M i₀ (col t)| ≤ T := by
      calc ∑ t ∈ range T, |M i₀ (col t)| ≤ ∑ t ∈ range T, (1 : ℝ) :=
            sum_le_sum fun t _ => by
              rw [abs_of_nonneg (hM i₀ (col t)).1]
              exact (hM i₀ (col t)).2
        _ = T := by simp
    have hl : 0 ≤ Real.log (Fintype.card I) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hlog : Real.log (Fintype.card I) / (ε / 2) ≤ ε * T / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hTε
      have : ε * T / 2 * (ε / 2) = T * ε ^ 2 / 4 := by ring
      linarith
    have h1 : ε / 2 * ∑ t ∈ range T, |M i₀ (col t)| ≤ ε / 2 * T :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    linarith
  -- the empirical law of the best responses
  set q : J → ℝ := fun j => (#{t ∈ range T | col t = j} : ℝ) / T with hq
  have hqsum : ∀ i, ∑ j, q j * M i j = (∑ t ∈ range T, M i (col t)) / T := by
    intro i
    rw [← sum_fiberwise (range T) col (fun t => M i (col t)), sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul, hq]
    ring
  have hq0 : ∀ j, 0 ≤ q j := fun j => div_nonneg (Nat.cast_nonneg _) hTpos.le
  have hq1 : ∑ j, q j = 1 := by
    have h := sum_fiberwise (range T) col (fun _ => (1 : ℝ))
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h
    simp only [hq, ← sum_div, h, div_self hTpos.ne']
  have hrow : S / T - ε ≤ rowValue M q := by
    refine le_inf' _ _ fun i _ => ?_
    rw [hqsum i]
    have h : S / T - ε = (S - ε * T) / T := by field_simp
    rw [h]
    exact div_le_div_of_nonneg_right (by linarith [hreg i]) hTpos.le
  have hqv : rowValue M q ≤ v := by
    have h := (hv (StdSimplex.single (Classical.arbitrary I)) (StdSimplex.ofWeights q hq0 hq1)).1
    rwa [show ⇑(StdSimplex.ofWeights q hq0 hq1).weights = q from
      funext (StdSimplex.ofWeights_weights _ hq0 hq1)] at h
  -- the average of the row player's plays concedes at most the average payoff
  have hcolbar : colValue M (fun i => (∑ t ∈ range T, p t i) / T) ≤ S / T := by
    refine sup'_le _ _ fun j _ => ?_
    have h : ∑ i, (∑ t ∈ range T, p t i) / T * M i j =
        (∑ t ∈ range T, ∑ i, p t i * M i j) / T := by
      simp only [div_mul_eq_mul_div, sum_mul, ← sum_div]
      rw [sum_comm]
    rw [h]
    exact div_le_div_of_nonneg_right (sum_le_sum fun t ht => hcol t (mem_range.1 ht) j)
      hTpos.le
  have hvS : v ≤ S / T := by
    rw [le_div_iff₀ hTpos]
    linarith
  exact ⟨by linarith, by linarith, hvS, by linarith⟩

end Cslib.MachineLearning.PolynomialWeights
