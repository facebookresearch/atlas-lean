/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FictitiousPlay.SamePayoff
import MathlibExt.GameTheory.FictitiousPlay.Robinson
import MathlibExt.GameTheory.PublicLotteryRepeatedGame
import Mathlib.Tactic

/-!
# Fictitious play in two-by-two games: the gain gap tends to zero and limit points are equilibria

In a game in which each of two players has two actions, the row player receives $A(i, j)$ and the
column player $B(i, j)$ when the row $i$ and the column $j$ are played. Suppose that no player is
indifferent between its two actions against a pure action of the opponent: $A(0, j) \ne A(1, j)$ for
each column $j$ and $B(i, 0) \ne B(i, 1)$ for each row $i$. Consider a run of fictitious play
(`Run`): each player starts with a prior distribution on the actions of the other and a positive
prior count, and in every round chooses a pure best reply to its belief, with ties broken in any
way. Then the sum of the gains of the two players from their best pure deviations, at the empirical
frequencies of the plays, tends to $0$, and every limit point of the pair of empirical frequencies
is a Nash equilibrium. The reason is that such a game is, for best replies, of one of three kinds: a
player has a strictly dominant action, or the payoff differences of the two players are, up to a
positive factor for each player, those of a zero-sum game, or those of a game in which both players
receive the same payoff. A run of fictitious play depends only on these differences, so it is a run
of the simpler game, where the theorems of Robinson and of Monderer and Shapley apply.

* `gainGap`, `gainGap_self`: the sum of the two players' gains from their best pure deviations,
  which is the Nash gap `nashGap` when both players receive the same payoff.
* `exists_run_of_sub_eq_mul`: if the payoff differences of each player are a positive multiple of
  those of another game, every run of fictitious play is a run of that game, with the same priors,
  prior counts and plays.
* `isBimatrixNash_of_tendsto_gainGap`: in every finite game, when the gain gap at the empirical
  frequencies tends to $0$, every limit point of the frequencies is a Nash equilibrium.
* `reduction`: the three kinds of two-by-two games in which no player is indifferent between its
  two actions against a pure action of the opponent.
* `tendsto_gainGap_frequency`: in these games the gain gap at the empirical frequencies tends to
  $0$ and every limit point of the frequencies is a Nash equilibrium.

**Reading.** The game with $A = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ and
$B = \begin{pmatrix} 0 & 3 \\ 1 & 0 \end{pmatrix}$ is neither zero-sum nor of common payoff, but its
row differences are those of $Z = \begin{pmatrix} 2 & -1/4 \\ 0 & 3/4 \end{pmatrix}$ and its column
differences $4/3$ times those of $-Z$; in it the gain gap at the empirical frequencies of fictitious
play tends to $0$, and the pair in which the row player plays its first action with probability
$1/4$ and the column player with probability $1/3$ is a Nash equilibrium. The battle of the sexes,
$A = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ and
$B = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$, has the payoff differences of the game in which
both players receive $\begin{pmatrix} 0 & -1 \\ -2 & 0 \end{pmatrix}$.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FictitiousPlay.TwoByTwo

open Finset Filter Topology Convexity
open MathlibExt.GameTheory.FictitiousPlay MathlibExt.GameTheory.LemkeHowsonWanted

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **Gain gap.** For payoffs $A(i, j)$ of the row player and $B(i, j)$ of the column player on
nonempty finite sets of rows and columns, and real weights $x(i)$ on the rows and $y(j)$ on the
columns, the number

$$
\Bigl(\max_i \sum_j A(i, j)\, y(j) - \sum_i \sum_j x(i)\, A(i, j)\, y(j)\Bigr) +
\Bigl(\max_j \sum_i x(i)\, B(i, j) - \sum_i \sum_j x(i)\, B(i, j)\, y(j)\Bigr);
$$

for mixed strategies $x$ and $y$, it is the sum of the gains of the row player and of the column
player from their best pure deviations.

Source: introduced here as notation. -/
noncomputable def gainGap [Nonempty I] [Nonempty J] (A B : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    ℝ :=
  (univ.sup' univ_nonempty (fun i => ∑ j, A i j * y j) - ∑ i, ∑ j, x i * A i j * y j) +
    (univ.sup' univ_nonempty (fun j => ∑ i, x i * B i j) - ∑ i, ∑ j, x i * B i j * y j)

omit [DecidableEq I] [DecidableEq J] in
/-- **When both players receive the same payoff, the gain gap is the Nash gap.** For a payoff
$u(i, j)$ of both players on nonempty finite sets of rows and columns and real weights $x$ and $y$,
the gain gap of the game $(u, u)$ at $(x, y)$ equals the Nash gap of $u$ at $(x, y)$.

Source: derived here. -/
theorem gainGap_self [Nonempty I] [Nonempty J] (u : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    gainGap u u x y = nashGap u x y := by
  simp only [gainGap, nashGap]
  ring

/-! ### Frequencies and gains -/

-- The counts of the rounds sum to the number of rounds.
omit [DecidableEq J] in
private theorem sum_card_filter (act : ℕ → I) (t : ℕ) :
    ∑ i, (#{s ∈ range t | act s = i} : ℝ) = t := by
  have h := card_eq_sum_card_fiberwise (f := act) (s := range t) (t := univ)
    (fun _ _ => mem_univ _)
  rw [card_range] at h
  exact_mod_cast h.symm

-- A sum along the plays is a sum against the counts.
omit [DecidableEq J] in
private theorem sum_range_comp (act : ℕ → I) (v : I → ℝ) (t : ℕ) :
    ∑ s ∈ range t, v (act s) = ∑ i, (#{s ∈ range t | act s = i} : ℝ) * v i := by
  rw [← sum_fiberwise (range t) act fun s => v (act s)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul]

-- Frequencies are nonnegative.
omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem frequency_nonneg (act : ℕ → I) (t : ℕ) (i : I) : 0 ≤ frequency act t i := by
  unfold frequency
  positivity

-- After at least one round, the frequencies sum to one.
omit [DecidableEq J] in
private theorem sum_frequency (act : ℕ → I) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i, frequency act t i = 1 := by
  simp only [frequency, ← sum_div, sum_card_filter]
  exact div_self (by positivity)

-- The gain of the row player from its best pure deviation.
private noncomputable def rowGain [Nonempty I] (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => ∑ j, A i j * y j) - ∑ i, ∑ j, x i * A i j * y j

-- The gain of the column player from its best pure deviation.
private noncomputable def colGain [Nonempty J] (B : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun j => ∑ i, x i * B i j) - ∑ i, ∑ j, x i * B i j * y j

-- The gain gap is the sum of the two gains.
omit [DecidableEq I] [DecidableEq J] in
private theorem gainGap_eq [Nonempty I] [Nonempty J] (A B : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    gainGap A B x y = rowGain A x y + colGain B x y := rfl

-- The payoff as an average of the rows.
omit [DecidableEq I] [DecidableEq J] in
private theorem pay_eq_rows (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    ∑ i, ∑ j, x i * A i j * y j = ∑ i, x i * ∑ j, A i j * y j := by
  simp only [mul_sum, mul_assoc]

-- The payoff as an average of the columns.
omit [DecidableEq I] [DecidableEq J] in
private theorem pay_eq_cols (B : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    ∑ i, ∑ j, x i * B i j * y j = ∑ j, y j * ∑ i, x i * B i j := by
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

-- The row gain is nonnegative at a mixed strategy of the row player.
omit [DecidableEq I] [DecidableEq J] in
private theorem rowGain_nonneg [Nonempty I] (A : I → J → ℝ) {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) (y : J → ℝ) : 0 ≤ rowGain A x y := by
  rw [rowGain, pay_eq_rows, sub_nonneg]
  exact PublicLotteryRepeatedGame.sum_mul_le_of_le hx0 hx1 fun i =>
    le_sup' (fun i => ∑ j, A i j * y j) (mem_univ i)

-- The column gain is nonnegative at a mixed strategy of the column player.
omit [DecidableEq I] [DecidableEq J] in
private theorem colGain_nonneg [Nonempty J] (B : I → J → ℝ) (x : I → ℝ) {y : J → ℝ}
    (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∑ j, y j = 1) : 0 ≤ colGain B x y := by
  rw [colGain, pay_eq_cols, sub_nonneg]
  exact PublicLotteryRepeatedGame.sum_mul_le_of_le hy0 hy1 fun j =>
    le_sup' (fun j => ∑ i, x i * B i j) (mem_univ j)

-- The largest of `c f(i) + K` over a nonempty finite set, for `c ≥ 0`.
omit [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem sup'_mul_add [Nonempty I] (f : I → ℝ) {c : ℝ} (hc : 0 ≤ c) (K : ℝ) :
    univ.sup' univ_nonempty (fun i => c * f i + K) =
      c * univ.sup' univ_nonempty f + K := by
  rw [mul₀_sup' hc, sup'_add]

-- Rows whose payoff differences are `c` times those of `A'` have `c` times its gain.
omit [DecidableEq I] [DecidableEq J] in
private theorem rowGain_of_sub_eq_mul [Nonempty I] {A A' : I → J → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i i' j, A i j - A i' j = c * (A' i j - A' i' j)) {x : I → ℝ}
    (hx1 : ∑ i, x i = 1) (y : J → ℝ) : rowGain A x y = c * rowGain A' x y := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  set K := ∑ j, (A i₀ j - c * A' i₀ j) * y j
  have hrow : ∀ i, ∑ j, A i j * y j = c * ∑ j, A' i j * y j + K := by
    intro i
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    linear_combination (y j) * hA i i₀ j
  rw [rowGain, rowGain, pay_eq_rows, pay_eq_rows]
  simp only [hrow]
  rw [sup'_mul_add _ hc]
  have : ∑ i, x i * (c * ∑ j, A' i j * y j + K) = c * ∑ i, x i * ∑ j, A' i j * y j + K := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hx1, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [this]
  ring

-- Columns whose payoff differences are `d` times those of `B'` have `d` times its gain.
omit [DecidableEq I] [DecidableEq J] in
private theorem colGain_of_sub_eq_mul [Nonempty J] {B B' : I → J → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ i j j', B i j - B i j' = d * (B' i j - B' i j')) (x : I → ℝ) {y : J → ℝ}
    (hy1 : ∑ j, y j = 1) : colGain B x y = d * colGain B' x y := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  set L := ∑ i, x i * (B i j₀ - d * B' i j₀)
  have hcol : ∀ j, ∑ i, x i * B i j = d * ∑ i, x i * B' i j + L := by
    intro j
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    linear_combination (x i) * hB i j j₀
  rw [colGain, colGain, pay_eq_cols, pay_eq_cols]
  simp only [hcol]
  rw [sup'_mul_add _ hd]
  have : ∑ j, y j * (d * ∑ i, x i * B' i j + L) = d * ∑ j, y j * ∑ i, x i * B' i j + L := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hy1, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [this]
  ring

-- Score differences scale with payoff differences.
private theorem score_sub_eq_mul {X Y : Type*} [Fintype Y] {u u' : X → Y → ℝ} {c : ℝ}
    (h : ∀ a a' b, u a b - u a' b = c * (u' a b - u' a' b)) (p : StdSimplex ℝ Y) (m : ℝ)
    (obs : ℕ → Y) (t : ℕ) (a a' : X) :
    score u p m obs t a - score u p m obs t a' =
      c * (score u' p m obs t a - score u' p m obs t a') := by
  simp only [score]
  have h1 : ∑ y, u a y * p.weights y - ∑ y, u a' y * p.weights y =
      c * (∑ y, u' a y * p.weights y - ∑ y, u' a' y * p.weights y) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun y _ => by rw [← sub_mul, ← sub_mul, h]; ring
  have h2 : ∑ s ∈ range t, u a (obs s) - ∑ s ∈ range t, u a' (obs s) =
      c * (∑ s ∈ range t, u' a (obs s) - ∑ s ∈ range t, u' a' (obs s)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun s _ => h _ _ _
  linear_combination m * h1 + h2

-- The score of the negated payoff.
private theorem score_neg {X Y : Type*} [Fintype Y] (u : X → Y → ℝ) (p : StdSimplex ℝ Y) (m : ℝ)
    (obs : ℕ → Y) (t : ℕ) (a : X) :
    score (fun a b => -u a b) p m obs t a = -score u p m obs t a := by
  simp only [score, neg_mul, sum_neg_distrib]
  ring

omit [DecidableEq I] [DecidableEq J] in
/-- **Fictitious play sees only the payoff differences of each player, up to a positive factor.** In
finite two-player games $(A, B)$ and $(A', B')$, suppose that for some $c > 0$ and $d > 0$ the row
payoffs satisfy $A(i, j) - A(i', j) = c\,(A'(i, j) - A'(i', j))$ for all rows $i, i'$ and columns
$j$, and the column payoffs satisfy $B(i, j) - B(i, j') = d\,(B'(i, j) - B'(i, j'))$ for all rows
$i$ and columns $j, j'$. Then every run of fictitious play of $(A, B)$, in which each player starts
with a prior distribution on the actions of the other and a positive prior count, and in every round
chooses a pure best reply to its belief, with ties broken in any way, is a run of fictitious play of
$(A', B')$ with the same priors, prior counts and plays.

Source: derived here. -/
theorem exists_run_of_sub_eq_mul {A B A' B' : I → J → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hA : ∀ i i' j, A i j - A i' j = c * (A' i j - A' i' j))
    (hB : ∀ i j j', B i j - B i j' = d * (B' i j - B' i j')) (r : Run A B) :
    ∃ r' : Run A' B', r'.row = r.row ∧ r'.col = r.col ∧ r'.priorRow = r.priorRow ∧
      r'.priorCol = r.priorCol ∧ r'.massRow = r.massRow ∧ r'.massCol = r.massCol := by
  refine ⟨{ r with row_best := fun t i => ?_, col_best := fun t j => ?_ }, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  · have h1 := r.row_best t i
    have h2 := score_sub_eq_mul hA r.priorRow r.massRow r.col t i (r.row t)
    by_contra hn
    push Not at hn
    have := mul_pos hc (sub_pos.2 hn)
    linarith
  · have h1 := r.col_best t j
    have h2 := score_sub_eq_mul (u := Function.swap B) (u' := Function.swap B') (c := d)
      (fun j j' i => hB i j j') r.priorCol r.massCol r.row t j (r.col t)
    by_contra hn
    push Not at hn
    have := mul_pos hd (sub_pos.2 hn)
    linarith

/-- **When the gain gap of fictitious play tends to $0$, every limit point of the empirical
frequencies is a Nash equilibrium.** In a finite two-player game in which the row player receives
$A(i, j)$ and the column player $B(i, j)$, consider a run of fictitious play, in which each player
starts with a prior distribution on the actions of the other and a positive prior count, and in
every round chooses a pure best reply to its belief, with ties broken in any way, and let $x_t$ and
$y_t$ be the empirical frequencies of the rows and of the columns over the first $t$ rounds. If the
gain gap at $(x_t, y_t)$ tends to $0$, then every pair of mixed strategies $(x, y)$ such that for
every $\varepsilon > 0$ and every $N$ some $t \ge N$ has $|x_t(i) - x(i)| < \varepsilon$ for every
row $i$ and $|y_t(j) - y(j)| < \varepsilon$ for every column $j$ is a Nash equilibrium of the game.

Source: derived here. -/
theorem isBimatrixNash_of_tendsto_gainGap [Nonempty I] [Nonempty J] {A B : I → J → ℝ}
    (r : Run A B)
    (h : Tendsto (fun t => gainGap A B (frequency r.row t) (frequency r.col t)) atTop (𝓝 0))
    (x : StdSimplex ℝ I) (y : StdSimplex ℝ J)
    (hxy : ∀ ε > 0, ∀ N : ℕ, ∃ t ≥ N, (∀ i, |frequency r.row t i - x.weights i| < ε) ∧
      ∀ j, |frequency r.col t j - y.weights j| < ε) :
    IsBimatrixNash A B x y := by
  have hfreq : ∀ n : ℕ, ∃ᶠ t in atTop,
      (∀ i, |frequency r.row t i - x.weights i| < 1 / ((n : ℝ) + 1)) ∧
        ∀ j, |frequency r.col t j - y.weights j| < 1 / ((n : ℝ) + 1) :=
    fun n => frequently_atTop.2 fun N => hxy _ (by positivity) N
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hfreq
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have conv : ∀ (f : ℕ → ℝ) (a : ℝ), (∀ n, |f n - a| < 1 / ((n : ℝ) + 1)) →
      Tendsto f atTop (𝓝 a) := by
    intro f a hf
    have h0 : Tendsto (fun n => f n - a) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hf n).le) hsmall
    simpa using h0.add_const a
  have hx : ∀ i, Tendsto (fun n => frequency r.row (φ n) i) atTop (𝓝 (x.weights i)) :=
    fun i => conv _ _ fun n => (hφP n).1 i
  have hy : ∀ j, Tendsto (fun n => frequency r.col (φ n) j) atTop (𝓝 (y.weights j)) :=
    fun j => conv _ _ fun n => (hφP n).2 j
  have hg := h.comp hφ.tendsto_atTop
  have hpay : Tendsto (fun n => ∑ i, ∑ j, frequency r.row (φ n) i * A i j *
      frequency r.col (φ n) j) atTop (𝓝 (∑ i, ∑ j, x.weights i * A i j * y.weights j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hx i).mul_const _).mul (hy j)
  have hpayB : Tendsto (fun n => ∑ i, ∑ j, frequency r.row (φ n) i * B i j *
      frequency r.col (φ n) j) atTop (𝓝 (∑ i, ∑ j, x.weights i * B i j * y.weights j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hx i).mul_const _).mul (hy j)
  have hone : ∀ᶠ n in atTop, 1 ≤ φ n :=
    eventually_atTop.2 ⟨1, fun n hn => hn.trans (hφ.id_le n)⟩
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hrow : Tendsto (fun n => ∑ j, A i j * frequency r.col (φ n) j) atTop
        (𝓝 (∑ j, A i j * y.weights j)) :=
      tendsto_finsetSum _ fun j _ => (hy j).const_mul _
    have hle : ∑ j, A i j * y.weights j - ∑ i, ∑ j, x.weights i * A i j * y.weights j ≤ 0 := by
      refine le_of_tendsto_of_tendsto (hrow.sub hpay) hg (hone.mono fun n hn => ?_)
      simp only [Function.comp, gainGap_eq]
      have h1 := le_sup' (fun i => ∑ j, A i j * frequency r.col (φ n) j) (mem_univ i)
      have h2 := colGain_nonneg B (frequency r.row (φ n)) (frequency_nonneg r.col (φ n))
        (sum_frequency r.col hn)
      simp only [rowGain]
      linarith
    have e1 : bilinPayoff A (StdSimplex.single i) y = ∑ j, A i j * y.weights j := by
      simp [bilinPayoff, StdSimplex.weights_single, Finsupp.single_apply, ite_mul]
    rw [e1, bilinPayoff]
    linarith
  · have hcol : Tendsto (fun n => ∑ i, frequency r.row (φ n) i * B i j) atTop
        (𝓝 (∑ i, x.weights i * B i j)) :=
      tendsto_finsetSum _ fun i _ => (hx i).mul_const _
    have hle : ∑ i, x.weights i * B i j - ∑ i, ∑ j, x.weights i * B i j * y.weights j ≤ 0 := by
      refine le_of_tendsto_of_tendsto (hcol.sub hpayB) hg (hone.mono fun n hn => ?_)
      simp only [Function.comp, gainGap_eq]
      have h1 := le_sup' (fun j => ∑ i, frequency r.row (φ n) i * B i j) (mem_univ j)
      have h2 := rowGain_nonneg A (frequency_nonneg r.row (φ n)) (sum_frequency r.row hn)
        (frequency r.col (φ n))
      simp only [colGain]
      linarith
    have e1 : bilinPayoff B x (StdSimplex.single j) = ∑ i, x.weights i * B i j := by
      simp [bilinPayoff, StdSimplex.weights_single, Finsupp.single_apply]
    rw [e1, bilinPayoff]
    linarith

/-! ### The three cases -/

-- In a game whose best replies are those of a zero-sum game, the gain gap tends to `0`.
private theorem tendsto_gainGap_of_zeroSum {m n : ℕ} [NeZero m] [NeZero n]
    {A B Z : Fin m → Fin n → ℝ} {d : ℝ} (hd : 0 < d)
    (hA : ∀ i i' j, A i j - A i' j = Z i j - Z i' j)
    (hB : ∀ i j j', B i j - B i j' = d * (Z i j' - Z i j)) (r : Run A B) :
    Tendsto (fun t => gainGap A B (frequency r.row t) (frequency r.col t)) atTop (𝓝 0) := by
  obtain ⟨r', hrow, hcol, -⟩ := exists_run_of_sub_eq_mul (A' := Z) (B' := fun i j => -Z i j)
    one_pos hd (fun i i' j => by rw [one_mul]; exact hA i i' j)
    (fun i j j' => by linear_combination hB i j j') r
  rw [← hrow, ← hcol]
  set V : ℕ → Fin m → ℝ := fun t i => score Z r'.priorRow r'.massRow r'.col t i with hV
  set U : ℕ → Fin n → ℝ := fun t j => score (Function.swap Z) r'.priorCol r'.massCol r'.row t j
    with hU
  have hR : IsRobinsonPlay Z U V r'.row r'.col := by
    refine ⟨fun t i => r'.row_best t i, fun t j => ?_, fun t j => ?_, fun t i => ?_⟩
    · have h1 := r'.col_best t j
      have e : ∀ k, score (Function.swap fun i j => -Z i j) r'.priorCol r'.massCol r'.row t k =
          -U t k := fun k => score_neg (Function.swap Z) _ _ _ _ _
      rw [e, e] at h1
      linarith
    · simp only [hU, score_succ, Function.swap]
    · simp only [hV, score_succ]
  have hgap := hR.tendsto_gap_div_of_any
  set a : Fin m → ℝ := fun i => r'.massRow * ∑ j, Z i j * r'.priorRow.weights j
  set b : Fin n → ℝ := fun j => r'.massCol * ∑ i, Z i j * r'.priorCol.weights i
  set C := ∑ i, |a i| + ∑ j, |b j| with hC
  have hVf : ∀ t i, V t i = a i + t * ∑ j, Z i j * frequency r'.col t j := by
    intro t i
    simp only [hV, score, sum_range_comp r'.col (Z i), frequency, a]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have : (t : ℝ) ≠ 0 := by positivity
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by field_simp
  have hUf : ∀ t j, U t j = b j + t * ∑ i, frequency r'.row t i * Z i j := by
    intro t j
    simp only [hU, score, Function.swap, sum_range_comp r'.row (fun i => Z i j), frequency, b]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have : (t : ℝ) ≠ 0 := by positivity
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by field_simp
  have hbound : ∀ t : ℕ, 1 ≤ t →
      gainGap A B (frequency r'.row t) (frequency r'.col t) ≤
        max 1 d * ((V t (r'.row t) - U t (r'.col t)) / t + C / t) := by
    intro t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    set x := frequency r'.row t
    set y := frequency r'.col t
    have hx1 := sum_frequency r'.row ht
    have hy1 := sum_frequency r'.col ht
    have hrowA : rowGain A x y = 1 * rowGain Z x y :=
      rowGain_of_sub_eq_mul (A := A) (A' := Z) zero_le_one
        (fun i i' j => by rw [one_mul]; exact hA i i' j) hx1 y
    have hcolB : colGain B x y = d * colGain (fun i j => -Z i j) x y :=
      colGain_of_sub_eq_mul (B := B) (B' := fun i j => -Z i j) hd.le
        (fun i j j' => by linear_combination hB i j j') x hy1
    have h0r := rowGain_nonneg Z (frequency_nonneg r'.row t) hx1 y
    have h0c := colGain_nonneg (fun i j => -Z i j) x (frequency_nonneg r'.col t) hy1
    have hsupr : univ.sup' univ_nonempty (fun i => ∑ j, Z i j * y j) ≤
        (V t (r'.row t) + ∑ i, |a i|) / t := by
      refine sup'_le _ _ fun i _ => ?_
      rw [le_div_iff₀ htpos]
      have h1 := r'.row_best t i
      have h2 := hVf t i
      have h3 : -a i ≤ ∑ i, |a i| :=
        (neg_le_abs _).trans (single_le_sum (fun k _ => abs_nonneg (a k)) (mem_univ i))
      change V t i ≤ V t (r'.row t) at h1
      nlinarith
    have hsupc : univ.sup' univ_nonempty (fun j => ∑ i, x i * -Z i j) ≤
        (-U t (r'.col t) + ∑ j, |b j|) / t := by
      refine sup'_le _ _ fun j _ => ?_
      rw [le_div_iff₀ htpos]
      have h1 : U t (r'.col t) ≤ U t j := hR.col_best t j
      have h2 := hUf t j
      have h3 : b j ≤ ∑ j, |b j| :=
        (le_abs_self _).trans (single_le_sum (fun k _ => abs_nonneg (b k)) (mem_univ j))
      have e : ∑ i, x i * -Z i j = -∑ i, x i * Z i j := by
        simp only [mul_neg, sum_neg_distrib]
      rw [e]
      nlinarith
    have hS : rowGain Z x y + colGain (fun i j => -Z i j) x y ≤
        (V t (r'.row t) - U t (r'.col t)) / t + C / t := by
      have e : ∑ i, ∑ j, x i * -Z i j * y j = -∑ i, ∑ j, x i * Z i j * y j := by
        simp only [mul_neg, neg_mul, sum_neg_distrib]
      simp only [rowGain, colGain, e]
      have : (V t (r'.row t) + ∑ i, |a i|) / t + (-U t (r'.col t) + ∑ j, |b j|) / t =
          (V t (r'.row t) - U t (r'.col t)) / t + C / t := by
        rw [hC]
        ring
      linarith
    rw [gainGap_eq, hrowA, hcolB]
    have hm1 := le_max_left 1 d
    have hm2 := le_max_right 1 d
    nlinarith
  refine squeeze_zero' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
    (eventually_atTop.2 ⟨1, hbound⟩) ?_
  · rw [gainGap_eq]
    exact add_nonneg (rowGain_nonneg A (frequency_nonneg _ t) (sum_frequency _ ht) _)
      (colGain_nonneg B _ (frequency_nonneg _ t) (sum_frequency _ ht))
  · have := (hgap.add (tendsto_const_div_atTop_nhds_zero_nat C)).const_mul (max 1 d)
    simpa using this

-- In a game whose best replies are those of a common-payoff game, the gain gap tends to `0`.
private theorem tendsto_gainGap_of_common [Nonempty I] [Nonempty J] {A B C : I → J → ℝ}
    {d : ℝ} (hd : 0 < d) (hA : ∀ i i' j, A i j - A i' j = C i j - C i' j)
    (hB : ∀ i j j', B i j - B i j' = d * (C i j - C i j')) (r : Run A B) :
    Tendsto (fun t => gainGap A B (frequency r.row t) (frequency r.col t)) atTop (𝓝 0) := by
  obtain ⟨r', hrow, hcol, -⟩ := exists_run_of_sub_eq_mul (A' := C) (B' := C) one_pos hd
    (fun i i' j => by rw [one_mul]; exact hA i i' j) hB r
  have h := (tendsto_nashGap_frequency r').1
  rw [hrow, hcol] at h
  refine squeeze_zero' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
    (eventually_atTop.2 ⟨1, fun t ht => ?_⟩) (by simpa using h.const_mul (max 1 d))
  · rw [gainGap_eq]
    exact add_nonneg (rowGain_nonneg A (frequency_nonneg _ t) (sum_frequency _ ht) _)
      (colGain_nonneg B _ (frequency_nonneg _ t) (sum_frequency _ ht))
  · have hx1 := sum_frequency r.row ht
    have hy1 := sum_frequency r.col ht
    have hrowA := rowGain_of_sub_eq_mul (A := A) (A' := C) zero_le_one
      (fun i i' j => by rw [one_mul]; exact hA i i' j) hx1 (frequency r.col t)
    have hcolB := colGain_of_sub_eq_mul hd.le hB (frequency r.row t) hy1
    have h0r := rowGain_nonneg C (frequency_nonneg r.row t) hx1 (frequency r.col t)
    have h0c := colGain_nonneg C (frequency r.row t) (frequency_nonneg r.col t) hy1
    rw [gainGap_eq, hrowA, hcolB, ← gainGap_self, gainGap_eq]
    have hm1 := le_max_left 1 d
    have hm2 := le_max_right 1 d
    nlinarith

-- When the row player has a strictly dominant action `i₀` and the column player a unique best
-- reply `j₀` to it, the gain gap tends to `0`.
private theorem tendsto_gainGap_of_dominant [Nonempty I] [Nonempty J] {A B : I → J → ℝ}
    {i₀ : I} {j₀ : J} (hA : ∀ i ≠ i₀, ∀ j, A i j < A i₀ j) (hB : ∀ j ≠ j₀, B i₀ j < B i₀ j₀)
    (r : Run A B) :
    Tendsto (fun t => gainGap A B (frequency r.row t) (frequency r.col t)) atTop (𝓝 0) := by
  have hrow : ∀ t, r.row t = i₀ := by
    intro t
    by_contra hne
    have h1 := r.row_best t i₀
    have hpos : ∃ j, 0 < r.priorRow.weights j := by
      by_contra hc
      push Not at hc
      have h0 : ∑ j, r.priorRow.weights j = 0 :=
        sum_eq_zero fun j _ => le_antisymm (hc j) (r.priorRow.weights_nonneg j)
      rw [r.priorRow.total_of_fintype] at h0
      norm_num at h0
    obtain ⟨j₁, hj₁⟩ := hpos
    have h2 : 0 < ∑ j, (A i₀ j - A (r.row t) j) * r.priorRow.weights j :=
      sum_pos' (fun j _ => mul_nonneg (sub_nonneg.2 (hA _ hne j).le)
        (r.priorRow.weights_nonneg j)) ⟨j₁, mem_univ _, mul_pos (sub_pos.2 (hA _ hne j₁)) hj₁⟩
    have h3 : 0 ≤ ∑ s ∈ range t, (A i₀ (r.col s) - A (r.row t) (r.col s)) :=
      sum_nonneg fun s _ => sub_nonneg.2 (hA _ hne _).le
    have h4 : score A r.priorRow r.massRow r.col t i₀ -
        score A r.priorRow r.massRow r.col t (r.row t) =
          r.massRow * ∑ j, (A i₀ j - A (r.row t) j) * r.priorRow.weights j +
            ∑ s ∈ range t, (A i₀ (r.col s) - A (r.row t) (r.col s)) := by
      simp only [score, sub_mul, sum_sub_distrib]
      ring
    have := mul_pos r.massRow_pos h2
    linarith
  have hcol : ∀ᶠ t in atTop, r.col t = j₀ := by
    have hall : ∀ j, ∀ᶠ t in atTop, j ≠ j₀ → r.col t ≠ j := by
      intro j
      by_cases hj : j = j₀
      · exact Eventually.of_forall fun _ h => absurd hj h
      · have hδ : 0 < B i₀ j₀ - B i₀ j := sub_pos.2 (hB j hj)
        set K := r.massCol * ∑ i, (B i j₀ - B i j) * r.priorCol.weights i
        obtain ⟨N, hN⟩ := exists_nat_gt (-K / (B i₀ j₀ - B i₀ j))
        refine eventually_atTop.2 ⟨N, fun t ht _ hcj => ?_⟩
        have h1 := r.col_best t j₀
        rw [hcj] at h1
        have h4 : score (Function.swap B) r.priorCol r.massCol r.row t j₀ -
            score (Function.swap B) r.priorCol r.massCol r.row t j =
              K + t * (B i₀ j₀ - B i₀ j) := by
          simp only [score, Function.swap, hrow, sum_const, card_range, nsmul_eq_mul, K,
            sub_mul, sum_sub_distrib]
          ring
        have h5 := (div_lt_iff₀ hδ).1 hN
        have hNt : (N : ℝ) ≤ t := by exact_mod_cast ht
        nlinarith
    exact (eventually_all.2 hall).mono fun t ht => by
      by_contra hne
      exact ht (r.col t) hne rfl
  obtain ⟨T, hT⟩ := eventually_atTop.1 hcol
  set M := ∑ j, |B i₀ j₀ - B i₀ j| * T
  have hbound : ∀ t : ℕ, 1 ≤ t →
      gainGap A B (frequency r.row t) (frequency r.col t) ≤ M / t := by
    intro t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    have hx : ∀ i, frequency r.row t i = if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · simp only [hi, ↓reduceIte]
        rw [frequency, filter_true_of_mem (fun s _ => hrow s),
          card_range]
        exact div_self htpos.ne'
      · simp only [hi, ↓reduceIte]
        rw [frequency,
          filter_false_of_mem (fun s _ => by rw [hrow s]; exact Ne.symm hi), card_empty]
        simp
    have hy0 := frequency_nonneg r.col t
    have hy1 := sum_frequency r.col ht
    have hpay : ∀ C : I → J → ℝ, ∑ i, ∑ j, frequency r.row t i * C i j * frequency r.col t j =
        ∑ j, C i₀ j * frequency r.col t j := by
      intro C
      rw [pay_eq_rows]
      simp only [hx, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq']
      simp
    have hr : rowGain A (frequency r.row t) (frequency r.col t) ≤ 0 := by
      rw [rowGain, hpay, sub_nonpos]
      refine sup'_le _ _ fun i _ => sum_le_sum fun j _ => ?_
      by_cases hi : i = i₀
      · rw [hi]
      · exact mul_le_mul_of_nonneg_right (hA i hi j).le (hy0 j)
    have hc : colGain B (frequency r.row t) (frequency r.col t) ≤ M / t := by
      rw [colGain, hpay]
      have hs : univ.sup' univ_nonempty (fun j => ∑ i, frequency r.row t i * B i j) ≤
          B i₀ j₀ := by
        refine sup'_le _ _ fun j _ => ?_
        simp only [hx, ite_mul, one_mul, zero_mul]
        rw [sum_ite_eq']
        simp only [mem_univ, ite_true]
        by_cases hj : j = j₀
        · rw [hj]
        · exact (hB j hj).le
      have hterm : ∀ j, (B i₀ j₀ - B i₀ j) * frequency r.col t j ≤
          |B i₀ j₀ - B i₀ j| * T / t := by
        intro j
        rw [frequency, ← mul_div_assoc, div_le_div_iff_of_pos_right htpos]
        by_cases hj : j = j₀
        · rw [hj, sub_self, abs_zero, zero_mul, zero_mul]
        · have hcard : (#{s ∈ range t | r.col s = j} : ℝ) ≤ T := by
            have : {s ∈ range t | r.col s = j} ⊆ range T := by
              intro s hs
              rw [mem_filter] at hs
              rw [mem_range]
              by_contra hsT
              push Not at hsT
              exact hj (hs.2 ▸ hT s hsT)
            exact_mod_cast (card_le_card this).trans (card_range T).le
          exact mul_le_mul (le_abs_self _) hcard (by positivity) (abs_nonneg _)
      have hsum : B i₀ j₀ - ∑ j, B i₀ j * frequency r.col t j =
          ∑ j, (B i₀ j₀ - B i₀ j) * frequency r.col t j := by
        simp only [sub_mul, sum_sub_distrib, ← mul_sum, hy1, mul_one]
      have : ∑ j, (B i₀ j₀ - B i₀ j) * frequency r.col t j ≤ M / t := by
        rw [show M / t = ∑ j, |B i₀ j₀ - B i₀ j| * T / t by rw [sum_div]]
        exact sum_le_sum fun j _ => hterm j
      linarith
    rw [gainGap_eq]
    linarith
  refine squeeze_zero' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
    (eventually_atTop.2 ⟨1, hbound⟩) (tendsto_const_div_atTop_nhds_zero_nat M)
  rw [gainGap_eq]
  exact add_nonneg (rowGain_nonneg A (frequency_nonneg _ t) (sum_frequency _ ht) _)
    (colGain_nonneg B _ (frequency_nonneg _ t) (sum_frequency _ ht))

-- The run seen from the column player.
private def transposeRun {A B : I → J → ℝ} (r : Run A B) :
    Run (Function.swap B) (Function.swap A) where
  row := r.col
  col := r.row
  priorRow := r.priorCol
  priorCol := r.priorRow
  massRow := r.massCol
  massCol := r.massRow
  massRow_pos := r.massCol_pos
  massCol_pos := r.massRow_pos
  row_best := r.col_best
  col_best := r.row_best

-- The gain gap of the transposed game.
omit [DecidableEq I] [DecidableEq J] in
private theorem gainGap_swap [Nonempty I] [Nonempty J] (A B : I → J → ℝ) (x : I → ℝ)
    (y : J → ℝ) : gainGap (Function.swap B) (Function.swap A) y x = gainGap A B x y := by
  simp only [gainGap, Function.swap]
  have h1 : (fun j => ∑ i, B i j * x i) = fun j => ∑ i, x i * B i j :=
    funext fun j => sum_congr rfl fun i _ => mul_comm _ _
  have h2 : (fun i => ∑ j, y j * A i j) = fun i => ∑ j, A i j * y j :=
    funext fun i => sum_congr rfl fun j _ => mul_comm _ _
  have h3 : ∑ j, ∑ i, y j * B i j * x i = ∑ i, ∑ j, x i * B i j * y j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h4 : ∑ j, ∑ i, y j * A i j * x i = ∑ i, ∑ j, x i * A i j * y j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3, h4]
  ring

-- Row differences of `2 × 2` matrices are those between the two rows.
private theorem rows_of_two {A Z : Fin 2 → Fin 2 → ℝ} (h : ∀ j, A 0 j - A 1 j = Z 0 j - Z 1 j) :
    ∀ i i' j, A i j - A i' j = Z i j - Z i' j := by
  intro i i' j
  match i, i' with
  | 0, 0 => simp
  | 0, 1 => exact h j
  | 1, 0 => linear_combination -(h j)
  | 1, 1 => simp

-- Column differences of `2 × 2` matrices, up to a factor, are those between the two columns.
private theorem cols_of_two {B Z : Fin 2 → Fin 2 → ℝ} {d : ℝ}
    (h : ∀ i, B i 0 - B i 1 = d * (Z i 0 - Z i 1)) :
    ∀ i j j', B i j - B i j' = d * (Z i j - Z i j') := by
  intro i j j'
  match j, j' with
  | 0, 0 => simp
  | 0, 1 => exact h i
  | 1, 0 => linear_combination -(h i)
  | 1, 1 => simp

/-- **A two-by-two game in which no player is indifferent between its two actions against a pure
action of the opponent has either a strictly dominant action, or the best replies of a zero-sum
game, or those of a game in which both players receive the same payoff.** Let $A$ and $B$ be the
payoffs of the row and column players of a game with two actions each, with $A(0, j) \ne A(1, j)$
for each column $j$ and $B(i, 0) \ne B(i, 1)$ for each row $i$. Then one of the following holds: the
first or the second row is strictly better for the row player against both columns; the first or the
second column is strictly better for the column player against both rows; for some $d > 0$ and some
$Z$, $A(i, j) - A(i', j) = Z(i, j) - Z(i', j)$ and $B(i, j) - B(i, j') = d\,(Z(i, j') - Z(i, j))$
for all rows and columns, so that the column differences are $d$ times those of $-Z$; or for some
$d > 0$ and some $C$, $A(i, j) - A(i', j) = C(i, j) - C(i', j)$ and
$B(i, j) - B(i, j') = d\,(C(i, j) - C(i, j'))$ for all rows and columns. The zero-sum case occurs
when $(a_0 - a_1)(b_0 - b_1) < 0$ and the common-payoff case when $(a_0 - a_1)(b_0 - b_1) > 0$,
where $a_j = A(0, j) - A(1, j)$ and $b_i = B(i, 0) - B(i, 1)$, once neither player has a strictly
dominant action.

Source: derived here. -/
theorem reduction (A B : Fin 2 → Fin 2 → ℝ) (hA : ∀ j, A 0 j ≠ A 1 j)
    (hB : ∀ i, B i 0 ≠ B i 1) :
    (∀ j, A 1 j < A 0 j) ∨ (∀ j, A 0 j < A 1 j) ∨ (∀ i, B i 1 < B i 0) ∨
      (∀ i, B i 0 < B i 1) ∨
      (∃ d > 0, ∃ Z : Fin 2 → Fin 2 → ℝ, (∀ i i' j, A i j - A i' j = Z i j - Z i' j) ∧
        ∀ i j j', B i j - B i j' = d * (Z i j' - Z i j)) ∨
      (∃ d > 0, ∃ C : Fin 2 → Fin 2 → ℝ, (∀ i i' j, A i j - A i' j = C i j - C i' j) ∧
        ∀ i j j', B i j - B i j' = d * (C i j - C i j')) := by
  have ha0 : A 0 0 - A 1 0 ≠ 0 := sub_ne_zero.2 (hA 0)
  have ha1 : A 0 1 - A 1 1 ≠ 0 := sub_ne_zero.2 (hA 1)
  have hb0 : B 0 0 - B 0 1 ≠ 0 := sub_ne_zero.2 (hB 0)
  have hb1 : B 1 0 - B 1 1 ≠ 0 := sub_ne_zero.2 (hB 1)
  by_cases h1 : 0 < A 0 0 - A 1 0 ∧ 0 < A 0 1 - A 1 1
  · left
    intro j
    match j with
    | 0 => linarith [h1.1]
    | 1 => linarith [h1.2]
  by_cases h2 : A 0 0 - A 1 0 < 0 ∧ A 0 1 - A 1 1 < 0
  · right; left
    intro j
    match j with
    | 0 => linarith [h2.1]
    | 1 => linarith [h2.2]
  by_cases h3 : 0 < B 0 0 - B 0 1 ∧ 0 < B 1 0 - B 1 1
  · right; right; left
    intro i
    match i with
    | 0 => linarith [h3.1]
    | 1 => linarith [h3.2]
  by_cases h4 : B 0 0 - B 0 1 < 0 ∧ B 1 0 - B 1 1 < 0
  · right; right; right; left
    intro i
    match i with
    | 0 => linarith [h4.1]
    | 1 => linarith [h4.2]
  right; right; right; right
  obtain ⟨α, hα⟩ : ∃ α, α = (A 0 0 - A 1 0) - (A 0 1 - A 1 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (B 0 0 - B 0 1) - (B 1 0 - B 1 1) := ⟨_, rfl⟩
  have hα0 : α ≠ 0 := by
    rw [hα]
    rcases lt_or_gt_of_ne ha0 with h | h <;> rcases lt_or_gt_of_ne ha1 with h' | h'
    · exact absurd ⟨h, h'⟩ h2
    · linarith
    · linarith
    · exact absurd ⟨h, h'⟩ h1
  have hβ0 : β ≠ 0 := by
    rw [hβ]
    rcases lt_or_gt_of_ne hb0 with h | h <;> rcases lt_or_gt_of_ne hb1 with h' | h'
    · exact absurd ⟨h, h'⟩ h4
    · linarith
    · linarith
    · exact absurd ⟨h, h'⟩ h3
  have hα2 : 0 < α ^ 2 := by positivity
  rcases lt_or_gt_of_ne (mul_ne_zero hα0 hβ0) with hneg | hpos
  · left
    obtain ⟨d, hd⟩ : ∃ d, d = -β / α := ⟨_, rfl⟩
    have hdα : d * α = -β := by rw [hd]; field_simp
    have hdpos : 0 < d := by
      have : d * α ^ 2 = -(α * β) := by rw [sq, ← mul_assoc, hdα]; ring
      nlinarith
    have hd0 : d ≠ 0 := hdpos.ne'
    have hβd : (B 0 0 - B 0 1) / d - (B 1 0 - B 1 1) / d = -α := by
      rw [div_sub_div_same, div_eq_iff hd0]
      linear_combination hdα - hβ
    refine ⟨d, hdpos, ![![A 0 0 - A 1 0, A 0 0 - A 1 0 + (B 0 0 - B 0 1) / d],
      ![0, (B 1 0 - B 1 1) / d]], rows_of_two fun j => ?_, fun i j j' => ?_⟩
    · match j with
      | 0 => simp
      | 1 =>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination hα - hβd
    · have h := cols_of_two (B := B) (Z := fun i j => -![![A 0 0 - A 1 0,
        A 0 0 - A 1 0 + (B 0 0 - B 0 1) / d], ![0, (B 1 0 - B 1 1) / d]] i j) (d := d)
        (fun i => ?_) i j j'
      · linear_combination h
      · match i with
        | 0 =>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp
          ring
        | 1 =>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp
          ring
  · right
    obtain ⟨d, hd⟩ : ∃ d, d = β / α := ⟨_, rfl⟩
    have hdα : d * α = β := by rw [hd]; field_simp
    have hdpos : 0 < d := by
      have : d * α ^ 2 = α * β := by rw [sq, ← mul_assoc, hdα]; ring
      nlinarith
    have hd0 : d ≠ 0 := hdpos.ne'
    have hβd : (B 0 0 - B 0 1) / d - (B 1 0 - B 1 1) / d = α := by
      rw [div_sub_div_same, div_eq_iff hd0]
      linear_combination -hdα - hβ
    refine ⟨d, hdpos, ![![A 0 0 - A 1 0, A 0 0 - A 1 0 - (B 0 0 - B 0 1) / d],
      ![0, -(B 1 0 - B 1 1) / d]], rows_of_two fun j => ?_, cols_of_two fun i => ?_⟩
    · match j with
      | 0 => simp
      | 1 =>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination hβd + hα
    · match i with
      | 0 =>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring
      | 1 =>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring

/-- **In a two-by-two game in which no player is indifferent between its two actions against a pure
action of the opponent, fictitious play with positive prior counts has empirical frequencies whose
gain gap tends to $0$, and every limit point of these frequencies is a Nash equilibrium.** Let $A$
and $B$ be the payoffs of the row and column players of a game with two actions each, with
$A(0, j) \ne A(1, j)$ for each column $j$ and $B(i, 0) \ne B(i, 1)$ for each row $i$. Consider a run
of fictitious play, in which each player starts with a prior distribution on the actions of the
other and a positive prior count, and in every round chooses a pure best reply to its belief, with
ties broken in any way, and let $x_t$ and $y_t$ be the empirical frequencies of the rows and of the
columns over the first $t$ rounds. Then:

1. the gain gap at $(x_t, y_t)$, the sum of the two players' gains from their best pure
   deviations, tends to $0$;

2. every pair of mixed strategies $(x, y)$ such that for every $\varepsilon > 0$ and every $N$
   some $t \ge N$ has $|x_t(i) - x(i)| < \varepsilon$ for every row $i$ and
   $|y_t(j) - y(j)| < \varepsilon$ for every column $j$ is a Nash equilibrium of the game.

Both statements are about the empirical frequencies, not about the plays themselves.

Source: in substance, K. Miyasawa, *On the convergence of the learning process in a 2 × 2
non-zero-sum two-person game*, Econometric Research Program, Princeton University, Research
Memorandum 33 (1961), for the theorem. Derived here: this form, with prior counts and arbitrary
ties, by a reduction of the game to a zero-sum game, solved by J. Robinson, *An iterative method of
solving a game*, Ann. of Math. (2) 54 (1951), or to a game in which both players receive the same
payoff, solved in substance by D. Monderer and L. S. Shapley, *Fictitious Play Property for Games
with Identical Interests*, Journal of Economic Theory 68 (1996). -/
theorem tendsto_gainGap_frequency {A B : Fin 2 → Fin 2 → ℝ} (hA : ∀ j, A 0 j ≠ A 1 j)
    (hB : ∀ i, B i 0 ≠ B i 1) (r : Run A B) :
    Tendsto (fun t => gainGap A B (frequency r.row t) (frequency r.col t)) atTop (𝓝 0) ∧
    ∀ (x : StdSimplex ℝ (Fin 2)) (y : StdSimplex ℝ (Fin 2)),
      (∀ ε > 0, ∀ N : ℕ, ∃ t ≥ N, (∀ i, |frequency r.row t i - x.weights i| < ε) ∧
        ∀ j, |frequency r.col t j - y.weights j| < ε) →
      IsBimatrixNash A B x y := by
  have arg : ∀ b : Fin 2 → ℝ, b 0 ≠ b 1 → ∃ k : Fin 2, ∀ k' ≠ k, b k' < b k := by
    intro b hb
    rcases lt_or_gt_of_ne hb with h | h
    · refine ⟨1, fun k' hk' => ?_⟩
      match k' with
      | 0 => exact h
      | 1 => exact absurd rfl hk'
    · refine ⟨0, fun k' hk' => ?_⟩
      match k' with
      | 0 => exact absurd rfl hk'
      | 1 => exact h
  have hgap : Tendsto (fun t => gainGap A B (frequency r.row t) (frequency r.col t)) atTop
      (𝓝 0) := by
    rcases reduction A B hA hB with h | h | h | h | ⟨d, hd, Z, hZA, hZB⟩ | ⟨d, hd, C, hCA, hCB⟩
    · obtain ⟨j₀, hj₀⟩ := arg (fun j => B 0 j) (hB 0)
      refine tendsto_gainGap_of_dominant (i₀ := 0) (fun i hi j => ?_) hj₀ r
      match i with
      | 0 => exact absurd rfl hi
      | 1 => exact h j
    · obtain ⟨j₀, hj₀⟩ := arg (fun j => B 1 j) (hB 1)
      refine tendsto_gainGap_of_dominant (i₀ := 1) (fun i hi j => ?_) hj₀ r
      match i with
      | 0 => exact h j
      | 1 => exact absurd rfl hi
    · obtain ⟨i₀, hi₀⟩ := arg (fun i => A i 0) (hA 0)
      have := tendsto_gainGap_of_dominant (A := Function.swap B) (B := Function.swap A)
        (i₀ := 0) (j₀ := i₀) (fun j hj i => ?_) hi₀ (transposeRun r)
      · simp only [gainGap_swap] at this
        exact this
      · match j with
        | 0 => exact absurd rfl hj
        | 1 => exact h i
    · obtain ⟨i₀, hi₀⟩ := arg (fun i => A i 1) (hA 1)
      have := tendsto_gainGap_of_dominant (A := Function.swap B) (B := Function.swap A)
        (i₀ := 1) (j₀ := i₀) (fun j hj i => ?_) hi₀ (transposeRun r)
      · simp only [gainGap_swap] at this
        exact this
      · match j with
        | 0 => exact h i
        | 1 => exact absurd rfl hj
    · exact tendsto_gainGap_of_zeroSum hd hZA hZB r
    · exact tendsto_gainGap_of_common hd hCA hCB r
  exact ⟨hgap, fun x y hxy => isBimatrixNash_of_tendsto_gainGap r hgap x y hxy⟩

end MathlibExt.GameTheory.FictitiousPlay.TwoByTwo
