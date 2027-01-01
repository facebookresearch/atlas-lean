/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryEloUpdate

/-!
# Average calibration of Elo predictions for two players who play only each other

Elo ratings predict who wins: with ratings $s_i$, $s_j$ the predicted score of $i$ against $j$ is
$p(s_i - s_j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, and after a game with result $x \in [0, 1]$ for
$i$ (1 a win, 1/2 a draw, 0 a loss) the rating of $i$ changes by $K(x - p(s_i - s_j))$ and that of
$j$ by the opposite. A usual check compares the mean predicted score with the mean observed score,
counting a draw as half a point (for wins and losses only, the observed mean is the share of wins).
If the two agree, is this evidence that the rating model is right?

* `resultUpdate`: the update after a game with any result.
* `ratings`: the ratings after the first $t$ games of a schedule.
* `playerScore`: the score of a player in a game, $x$ for the first player, $1 - x$ for the second
  and $0$ for the others.
* `resultUpdate_eq`: the update with a win is the Elo update of the winner, with a loss that of the
  opponent, and listing the game the other way round with the complementary result gives the same
  update.
* `ratings_eq_add_score_sub_predicted`: for every schedule of games between distinct players and all
  real results, the change of each rating is $K$ times the total score minus the total predicted
  score, and the sum of the ratings does not change.
* `two_players_average_calibration`: for $K, \sigma > 0$ and two distinct players who play only each
  other, with every result and prediction taken from the perspective of the same player, and for
  every sequence of results in $[0, 1]$, the rating difference $D_n$ after $n$ games satisfies
  $D_0 - \sigma \log(1 + \kappa n e^{D_0/\sigma}) \le D_n \le D_0 + \sigma \log(1 + \kappa n
  e^{-D_0/\sigma})$, and the mean predicted score of the first $n$ games differs from the mean
  observed score by at most $\frac{\sigma}{2Kn}\log(1 + \kappa n e^{|D_0|/\sigma})$, where $\kappa =
  e^{2K/\sigma} - 1$ and $D_0$ is the initial difference.
* `two_cycle`: for all $K, \sigma > 0$ there is exactly one $d > 0$ with $K p(d) = d$; if two
  players win in turn and the first winner starts $d$ below the other, every winner had a predicted
  probability below $1/2$, while over $2m$ games the errors sum to zero: for $m \ge 1$ the mean
  predicted and the mean observed score are both $1/2$.

**Reading.** For two players who play only each other and results in $[0, 1]$, the bound on the gap
between the mean predicted score and the mean observed score holds for every sequence of results,
whatever produces them. In the two-cycle the two means are both $1/2$ at every positive even number
of games, while every winner had the predicted probability $p(-d) < 1/2$: the first player's
prediction $p(-d)$ always receives the score $1$, and its prediction $p(d) = 1 - p(-d) > 1/2$ always
receives the score $0$. Not claimed: convergence of the ratings, more than two players beyond the
bookkeeping identity, or calibration for each predicted value.

## References

* A. E. Elo, *The Rating of Chessplayers, Past and Present*, Arco, New York, 1978 (not read;
  unverified): the rating update by the step times the score minus the predicted score.
-/

@[expose] public section

namespace Cslib.MachineLearning.EloRating

open Real Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Update after a game with any result.** Let $\iota$ be a finite set of players with ratings
$s \in \mathbb{R}^\iota$, $\sigma$ a real scale and $K$ a real step. After a game of $i$ against $j$
with result $y$ for $i$, with $E = 1/(1 + e^{-(s_i - s_j)/\sigma})$ ($E = 1/2$ at $\sigma = 0$), the
ratings become $s + K(y - E)(e_i - e_j)$: $i$ gains $K(y - E)$, $j$ loses as much, and the other
ratings stay. For $i = j$ nothing changes.

Source: the rating update of A. E. Elo, *The Rating of Chessplayers, Past and Present*, Arco, New
York, 1978 (not read; unverified), with a draw counted as one half; adapted: here with the logistic
predicted score and any real result. -/
noncomputable def resultUpdate (K σ : ℝ) (i j : ι) (y : ℝ) (s : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  s + (K * (y - winProb σ s i j)) • gameDir i j

/-- **Ratings along a schedule.** For a real scale $\sigma$, a real step $K$, games
$g_t = (i_t, j_t)$ and results $x_t$ for $i_t$, $t = 0, 1, 2, \dots$, and starting ratings $s_0$,
the ratings $s_t$ before game $t$: $s_{t+1}$ is the update of $s_t$ after game $t$ with result
$x_t$.

Source: introduced here. -/
noncomputable def ratings (K σ : ℝ) (g : ℕ → ι × ι) (x : ℕ → ℝ) (s₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => s₀
  | t + 1 => resultUpdate K σ (g t).1 (g t).2 (x t) (ratings K σ g x s₀ t)

/-- **Score of a player in a game.** In a game of $i$ against $j$ with result $y$ for $i$, the score
of player $k$ is $y$ if $k = i$, $1 - y$ if $k = j \ne i$, and $0$ otherwise. Applied to the
predicted score of $i$ it gives the predicted score of $k$.

Source: introduced here. -/
def playerScore (i j k : ι) (y : ℝ) : ℝ := if k = i then y else if k = j then 1 - y else 0

/-! ### The update -/

omit [Fintype ι] in
/-- **The update after a game with result $y$ is the Elo update of the winner for $y = 1$, of the
opponent for $y = 0$, and the same update when the game is listed the other way round with result
$1 - y$.** Let $\iota$ be a set of players with ratings $s \in \mathbb{R}^\iota$, $\sigma$ a real
scale, $K$ a real step, $i, j$ players and $y$ a real. Then:

1. the update after a game of $i$ against $j$ with result $1$ is the Elo update after $i$ beats $j$,
   which moves $K(1 - P_s(i \succ j))$ points from $j$ to $i$,
   $P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$;
2. the update with result $0$ is the Elo update after $j$ beats $i$;
3. the update after a game of $j$ against $i$ with result $1 - y$ equals the update after a game of
   $i$ against $j$ with result $y$.

Source: derived here. -/
theorem resultUpdate_eq (K σ : ℝ) (i j : ι) (y : ℝ) (s : EuclideanSpace ℝ ι) :
    resultUpdate K σ i j 1 s = eloUpdate K σ i j s ∧
    resultUpdate K σ i j 0 s = eloUpdate K σ j i s ∧
    resultUpdate K σ j i (1 - y) s = resultUpdate K σ i j y s := by
  have hdir : gameDir (ι := ι) j i = -gameDir i j := by simp [gameDir]
  refine ⟨rfl, ?_, ?_⟩
  · rw [resultUpdate, eloUpdate, winProb_swap, hdir, smul_neg, ← neg_smul]
    congr 2
    ring
  · rw [resultUpdate, resultUpdate, winProb_swap, hdir, smul_neg, ← neg_smul]
    congr 2
    ring

omit [Fintype ι] in
-- The coordinates of the update.
private theorem resultUpdate_apply (K σ : ℝ) (i j : ι) (y : ℝ) (s : EuclideanSpace ℝ ι) (k : ι) :
    resultUpdate K σ i j y s k = s k + K * (y - winProb σ s i j) *
      ((if k = i then 1 else 0) - (if k = j then 1 else 0)) := by
  simp [resultUpdate, gameDir, PiLp.single_apply]

/-! ### Bookkeeping -/

/-- **For every schedule of games between distinct players and every sequence of real results, each
rating changes by $K$ times the total score of its player minus the total predicted score, and the
sum of the ratings does not change.** Let $\iota$ be a finite set of players, $\sigma$ a real scale,
$K$ a real step, $g_t = (i_t, j_t)$ games with $i_t \ne j_t$, $x_t$ real results for $i_t$ and $s_t$
the ratings before game $t$, starting from $s_0$. Let
$p_t = 1/(1 + e^{-(s_t(i_t) - s_t(j_t))/\sigma})$ be the predicted score of $i_t$, so that $1 - p_t$
is that of $j_t$. Then for every $n$ and every player $k$,
$$s_n(k) = s_0(k) + K \sum_{t < n} \bigl(c_t(k) - q_t(k)\bigr),$$
where the score $c_t(k)$ of $k$ in game $t$ is $x_t$ if $k = i_t$, $1 - x_t$ if $k = j_t$ and $0$
otherwise, and the predicted score $q_t(k)$ is $p_t$, $1 - p_t$ or $0$ in the same cases; moreover
$\sum_k s_n(k) = \sum_k s_0(k)$.

Source: derived here. -/
theorem ratings_eq_add_score_sub_predicted (K σ : ℝ) (g : ℕ → ι × ι)
    (hg : ∀ t, (g t).1 ≠ (g t).2) (x : ℕ → ℝ) (s₀ : EuclideanSpace ℝ ι) (n : ℕ) :
    (∀ k, ratings K σ g x s₀ n k = s₀ k + K * ∑ t ∈ range n,
      (playerScore (g t).1 (g t).2 k (x t) -
        playerScore (g t).1 (g t).2 k (winProb σ (ratings K σ g x s₀ t) (g t).1 (g t).2))) ∧
    ∑ k, ratings K σ g x s₀ n k = ∑ k, s₀ k := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · induction n with
    | zero => simp [ratings]
    | succ n ih =>
      rw [ratings, resultUpdate_apply, ih, sum_range_succ, mul_add]
      have hne := hg n
      by_cases h1 : k = (g n).1
      · have h2 : k ≠ (g n).2 := fun h ↦ hne (h1.symm.trans h)
        simp only [playerScore, h1, ite_true]
        simp only [← h1, h2, ite_false]
        ring
      · by_cases h2 : k = (g n).2
        · simp only [playerScore, h2, ite_true, Ne.symm hne, ite_false]
          ring
        · simp only [playerScore, h1, h2, ite_false]
          ring
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [ratings, ← ih]
      simp only [resultUpdate_apply, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_eq',
        mem_univ, ite_true, sub_self, mul_zero, add_zero]

/-! ### Two players -/

omit [Fintype ι] in
-- One step of the rating difference of two players.
private theorem diff_succ (K σ : ℝ) {a b : ι} (hab : a ≠ b) (x : ℕ → ℝ) (s₀ : EuclideanSpace ℝ ι)
    (t : ℕ) :
    ratings K σ (fun _ ↦ (a, b)) x s₀ (t + 1) a - ratings K σ (fun _ ↦ (a, b)) x s₀ (t + 1) b =
      (ratings K σ (fun _ ↦ (a, b)) x s₀ t a - ratings K σ (fun _ ↦ (a, b)) x s₀ t b) +
        2 * K * (x t - winProb σ (ratings K σ (fun _ ↦ (a, b)) x s₀ t) a b) := by
  rw [ratings, resultUpdate_apply, resultUpdate_apply]
  simp only [ite_true, hab, hab.symm, ite_false]
  ring

omit [Fintype ι] in
-- The difference moves by `2K` times the sum of the scores minus the predictions.
private theorem diff_eq_add_sum (K σ : ℝ) {a b : ι} (hab : a ≠ b) (x : ℕ → ℝ)
    (s₀ : EuclideanSpace ℝ ι) (n : ℕ) :
    ratings K σ (fun _ ↦ (a, b)) x s₀ n a - ratings K σ (fun _ ↦ (a, b)) x s₀ n b =
      (s₀ a - s₀ b) + 2 * K * ∑ t ∈ range n,
        (x t - winProb σ (ratings K σ (fun _ ↦ (a, b)) x s₀ t) a b) := by
  induction n with
  | zero => simp [ratings]
  | succ n ih => rw [diff_succ K σ hab, ih, sum_range_succ]; ring

-- A step up by at most `c` times `1 - sigmoid y` adds at most `e^c - 1` to `e^y`.
private theorem exp_step_le {c y y' : ℝ} (hc : 0 ≤ c) (h : y' ≤ y + c * (1 - sigmoid y)) :
    exp y' ≤ exp y + (exp c - 1) := by
  set u := 1 - sigmoid y with hu
  have hu0 : 0 ≤ u := by rw [hu]; linarith [sigmoid_lt_one y]
  have hu1 : u ≤ 1 := by rw [hu]; linarith [sigmoid_pos y]
  have hconv : exp (c * u) ≤ 1 + u * (exp c - 1) := by
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ c) (by linarith : 0 ≤ 1 - u) hu0
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    rw [mul_comm c u]
    linarith
  have hEu : exp y * u ≤ 1 := by
    have : u = (1 + exp y)⁻¹ := by rw [hu, ← sigmoid_neg, sigmoid_def, neg_neg]
    rw [this, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have hk : 0 ≤ exp c - 1 := by linarith [one_le_exp hc]
  calc exp y' ≤ exp (y + c * u) := exp_le_exp.2 h
    _ = exp y * exp (c * u) := exp_add _ _
    _ ≤ exp y * (1 + u * (exp c - 1)) := mul_le_mul_of_nonneg_left hconv (exp_pos y).le
    _ = exp y + (exp y * u) * (exp c - 1) := by ring
    _ ≤ exp y + 1 * (exp c - 1) := by gcongr
    _ = exp y + (exp c - 1) := by ring

-- Iterating the step bound.
private theorem exp_iter_le {c : ℝ} (hc : 0 ≤ c) (y : ℕ → ℝ)
    (h : ∀ t, y (t + 1) ≤ y t + c * (1 - sigmoid (y t))) (n : ℕ) :
    exp (y n) ≤ exp (y 0) + n * (exp c - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := exp_step_le hc (h n)
    push_cast
    linarith

-- `log (e^y + κ') = y + log (1 + κ' e^{-y})`.
private theorem log_exp_add (y κn : ℝ) (h : 0 ≤ κn) :
    log (exp y + κn) = y + log (1 + κn * exp (-y)) := by
  have h1 : exp y + κn = exp y * (1 + κn * exp (-y)) := by
    rw [mul_add, mul_one, mul_comm κn, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [h1, log_mul (exp_pos y).ne' (by positivity), log_exp]

-- From `e^{y'} ≤ e^y + κ'` to `σ y' ≤ σ y + σ log (1 + κ' e^{-y})`.
private theorem le_of_exp_le {y y' κn σ : ℝ} (hσ : 0 < σ) (hκn : 0 ≤ κn)
    (h : exp y' ≤ exp y + κn) : σ * y' ≤ σ * y + σ * log (1 + κn * exp (-y)) := by
  have h1 := (le_log_iff_exp_le (by positivity)).2 h
  rw [log_exp_add _ _ hκn] at h1
  nlinarith

omit [Fintype ι] in
/-- **For two distinct players who play only each other, with every result and prediction taken for
the same player, and for every sequence of results in $[0, 1]$, the mean predicted score of the
first $n$ games differs from the mean observed score by at most
$\frac{\sigma}{2Kn}\log(1 + \kappa n e^{|D_0|/\sigma})$, $\kappa = e^{2K/\sigma} - 1$, where $D_0$
is the initial rating difference, $\sigma > 0$ and $K > 0$.** Let $\sigma > 0$ and $K > 0$ be reals,
$p(D) = 1/(1 + e^{-D/\sigma})$, and let two distinct players $a$ and $b$ play games
$t = 0, 1, 2, \dots$ against each other with results $x_t \in [0, 1]$ for $a$, chosen in any way.
Before game $t$ the ratings differ by $D_t = s_t(a) - s_t(b)$, the predicted score of $a$ is
$p(D_t)$, and after it $a$ gains $K(x_t - p(D_t))$ and $b$ loses as much. All games are represented
as games of $a$ against $b$, with $x_t$ the score of $a$: a game listed as $b$ against $a$ with
score $y$ for $b$ has score $1 - y$ for $a$ and gives the same update as the game of $a$ against $b$
with score $1 - y$. Let $\kappa = e^{2K/\sigma} - 1$. Then for every $n$:

1. $D_n \le D_0 + \sigma \log(1 + \kappa n e^{-D_0/\sigma})$;
2. $D_n \ge D_0 - \sigma \log(1 + \kappa n e^{D_0/\sigma})$;
3. $\bigl|\frac1n \sum_{t < n} (x_t - p(D_t))\bigr| \le \frac{\sigma}{2Kn} L_n$ with
   $L_n = \log(1 + \kappa n e^{|D_0|/\sigma})$; for $n = 0$ both sides are $0$, with the convention
   $u/0 = 0$.

Source: derived here. -/
theorem two_players_average_calibration {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) {a b : ι}
    (hab : a ≠ b) (x : ℕ → ℝ) (hx : ∀ t, x t ∈ Set.Icc 0 1) (s₀ : EuclideanSpace ℝ ι) (n : ℕ) :
    let s := ratings K σ (fun _ ↦ (a, b)) x s₀
    let D := fun t ↦ s t a - s t b
    let κ := exp (2 * K / σ) - 1
    D n ≤ D 0 + σ * log (1 + κ * n * exp (-(D 0) / σ)) ∧
    D 0 - σ * log (1 + κ * n * exp (D 0 / σ)) ≤ D n ∧
    |(∑ t ∈ range n, (x t - winProb σ (s t) a b)) / n| ≤
      σ / (2 * K * n) * log (1 + κ * n * exp (|D 0| / σ)) := by
  intro s D κ
  have hc : 0 ≤ 2 * K / σ := by positivity
  have hκ : 0 ≤ κ := by simp only [κ]; linarith [one_le_exp hc]
  have hstep : ∀ t, D (t + 1) = D t + 2 * K * (x t - sigmoid (D t / σ)) := fun t ↦
    diff_succ K σ hab x s₀ t
  -- the scaled difference and its opposite both satisfy the step bound
  have hup : ∀ t, D (t + 1) / σ ≤ D t / σ + 2 * K / σ * (1 - sigmoid (D t / σ)) := by
    intro t
    have e : D (t + 1) / σ = D t / σ + 2 * K / σ * (x t - sigmoid (D t / σ)) := by
      rw [hstep]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left (by linarith [(hx t).2] :
      x t - sigmoid (D t / σ) ≤ 1 - sigmoid (D t / σ)) hc
    linarith
  have hdown : ∀ t, -D (t + 1) / σ ≤ -D t / σ + 2 * K / σ * (1 - sigmoid (-D t / σ)) := by
    intro t
    have e : -D (t + 1) / σ = -(D t / σ) - 2 * K / σ * (x t - sigmoid (D t / σ)) := by
      rw [hstep]; field_simp; ring
    rw [e, neg_div, sigmoid_neg]
    nlinarith [mul_nonneg hc (hx t).1]
  have hE1 := exp_iter_le hc (fun t ↦ D t / σ) hup n
  have hE2 := exp_iter_le hc (fun t ↦ -D t / σ) hdown n
  simp only at hE1 hE2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hκn : (0 : ℝ) ≤ n * (exp (2 * K / σ) - 1) := mul_nonneg hn hκ
  have hb1 : D n ≤ D 0 + σ * log (1 + κ * n * exp (-(D 0) / σ)) := by
    have key := le_of_exp_le hσ hκn hE1
    have e : (n : ℝ) * (exp (2 * K / σ) - 1) * exp (-(D 0 / σ)) = κ * n * exp (-(D 0) / σ) := by
      simp only [κ]; rw [neg_div]; ring
    rw [e, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne'] at key
    exact key
  have hb2 : D 0 - σ * log (1 + κ * n * exp (D 0 / σ)) ≤ D n := by
    have key := le_of_exp_le hσ hκn hE2
    have e : (n : ℝ) * (exp (2 * K / σ) - 1) * exp (-(-D 0 / σ)) = κ * n * exp (D 0 / σ) := by
      simp only [κ]; rw [neg_div, neg_neg]; ring
    rw [e, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne'] at key
    linarith
  refine ⟨hb1, hb2, ?_⟩
  -- the mean of the scores minus the predictions
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp
  have hsum : ∑ t ∈ range n, (x t - winProb σ (s t) a b) = (D n - D 0) / (2 * K) := by
    have h := diff_eq_add_sum K σ hab x s₀ n
    have h0 : D 0 = s₀ a - s₀ b := rfl
    field_simp
    simp only [D, s] at h0 ⊢
    rw [h0, h]
    ring
  have hL : |D n - D 0| ≤ σ * log (1 + κ * n * exp (|D 0| / σ)) := by
    have hmono : ∀ e, e ≤ exp (|D 0| / σ) → σ * log (1 + κ * n * e) ≤
        σ * log (1 + κ * n * exp (|D 0| / σ)) ∨ e < 0 := by
      intro e he
      rcases lt_or_ge e 0 with h | h
      · exact Or.inr h
      · left
        refine mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) hσ.le
        have := mul_le_mul_of_nonneg_left he (mul_nonneg hκ hn)
        linarith
    have e1 : exp (-(D 0) / σ) ≤ exp (|D 0| / σ) :=
      exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_abs _) hσ.le)
    have e2 : exp (D 0 / σ) ≤ exp (|D 0| / σ) :=
      exp_le_exp.2 (div_le_div_of_nonneg_right (le_abs_self _) hσ.le)
    rcases hmono _ e1 with h1 | h1
    · rcases hmono _ e2 with h2 | h2
      · rw [abs_le]; constructor <;> linarith
      · exact absurd h2 (not_lt.2 (exp_pos _).le)
    · exact absurd h1 (not_lt.2 (exp_pos _).le)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  rw [hsum, div_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * K * n), div_le_iff₀
    (by positivity), div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity : (2 * K * n : ℝ) ≠ 0)]
  exact hL

/-! ### Right on average, wrong in every game -/

-- `d ↦ d (1 + e^{-d/σ})` is strictly increasing.
private theorem strictMono_mul_one_add_exp {σ : ℝ} (hσ : 0 < σ) :
    StrictMono fun d : ℝ ↦ d * (1 + exp (-d / σ)) := by
  apply strictMono_of_deriv_pos
  intro d
  have h1 : HasDerivAt (fun d : ℝ ↦ -d / σ) (-1 / σ) d := by
    simpa using (hasDerivAt_id d).neg.div_const σ
  have hd : HasDerivAt (fun d : ℝ ↦ d * (1 + exp (-d / σ)))
      (1 * (1 + exp (-d / σ)) + d * (exp (-d / σ) * (-1 / σ))) d :=
    (hasDerivAt_id' d).mul (h1.exp.const_add 1)
  rw [hd.deriv]
  have hE : exp (-d / σ) * exp (d / σ) = 1 := by rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
  have hy : d / σ + 1 ≤ exp (d / σ) := add_one_le_exp _
  have key : ∀ E F : ℝ, E * F = 1 → 1 * (1 + E) + d * (E * (-1 / σ)) = E * (F + 1 - d / σ) := by
    intro E F h
    field_simp
    linear_combination (-σ) * h
  rw [key _ _ hE]
  exact mul_pos (exp_pos _) (by linarith)

-- The fixed-point equation `K p(d) = d` in the form `d (1 + e^{-d/σ}) = K`.
private theorem fixed_iff {K σ d : ℝ} :
    K * sigmoid (d / σ) = d ↔ d * (1 + exp (-d / σ)) = K := by
  have hpos : 0 < 1 + exp (-d / σ) := by positivity
  rw [sigmoid_def, ← neg_div, ← div_eq_mul_inv, div_eq_iff hpos.ne']
  exact eq_comm

omit [Fintype ι] in
/-- **For all $K, \sigma > 0$ there is exactly one $d > 0$ with $K p(d) = d$, where
$p(D) = 1/(1 + e^{-D/\sigma})$, and $K/2 < d < K$; if two players win in turn and the first winner
starts $d$ below the other, the rating difference alternates between $-d$ and $d$, every winner had
the predicted probability $p(-d) < 1/2$, and over every positive even number of games the mean
predicted and the mean observed score are both $1/2$.** Let $\sigma > 0$ and $K > 0$ be reals,
$p(D) = 1/(1 + e^{-D/\sigma})$, and let two distinct players $a$ and $b$ play games
$t = 0, 1, 2, \dots$ against each other with results $x_t$ for $a$. Before game $t$ the ratings
differ by $D_t = s_t(a) - s_t(b)$, the predicted score of $a$ is $p(D_t)$, and after it $a$ gains
$K(x_t - p(D_t))$ and $b$ loses as much. Then:

1. there is exactly one $d > 0$ with $K p(d) = d$;
2. for this $d$, $K/2 < d < K$; and if $D_0 = -d$ and $x_t = 1$ for even $t$ and $x_t = 0$ for odd
   $t$, then $D_t = -d$ for even $t$ and $D_t = d$ for odd $t$, the predicted score of the winner of
   each game, $p(D_t)$ for even $t$ and $1 - p(D_t)$ for odd $t$, equals $p(-d) < 1/2$, and
   $\sum_{t < 2m}(x_t - p(D_t)) = 0$ for every $m \ge 0$; so for $m \ge 1$ the mean score and the
   mean prediction of the first $2m$ games are both $1/2$.

Source: derived here. -/
theorem two_cycle {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    (∃! d : ℝ, 0 < d ∧ K * sigmoid (d / σ) = d) ∧
    ∀ d, 0 < d → K * sigmoid (d / σ) = d → K / 2 < d ∧ d < K ∧
      ∀ {a b : ι}, a ≠ b → ∀ s₀ : EuclideanSpace ℝ ι, s₀ a - s₀ b = -d →
        let x : ℕ → ℝ := fun t ↦ if Even t then 1 else 0
        let s := ratings K σ (fun _ ↦ (a, b)) x s₀
        (∀ t, s t a - s t b = if Even t then -d else d) ∧
        (∀ t, (if Even t then winProb σ (s t) a b else 1 - winProb σ (s t) a b) =
          sigmoid (-d / σ)) ∧ sigmoid (-d / σ) < 1 / 2 ∧
        ∀ m, ∑ t ∈ range (2 * m), (x t - winProb σ (s t) a b) = 0 := by
  have hmono := strictMono_mul_one_add_exp hσ
  refine ⟨?_, fun d hd hfix ↦ ?_⟩
  · -- existence by the intermediate value theorem on `[K/2, K]`, uniqueness by monotonicity
    have hcont : ContinuousOn (fun d : ℝ ↦ d * (1 + exp (-d / σ))) (Set.Icc (K / 2) K) := by
      fun_prop
    have hlo : K / 2 * (1 + exp (-(K / 2) / σ)) < K := by
      have : exp (-(K / 2) / σ) < 1 := exp_lt_one_iff.2 (by
        have : 0 < K / 2 / σ := by positivity
        rw [neg_div]; linarith)
      nlinarith
    have hhi : K < K * (1 + exp (-K / σ)) := by
      have := exp_pos (-K / σ)
      nlinarith
    obtain ⟨d, ⟨hd1, -⟩, hd⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hlo, hhi⟩
    refine ⟨d, ⟨by linarith, fixed_iff.2 hd⟩, fun d' ⟨_, h'⟩ ↦ ?_⟩
    exact hmono.injective ((fixed_iff.1 h').trans hd.symm)
  -- the bounds `K/2 < d < K`
  have hhalf : (1 : ℝ) / 2 < sigmoid (d / σ) := by
    rw [one_div, ← sigmoid_zero]; exact sigmoid_strictMono (by positivity)
  have hlt : d < K := by rw [← hfix]; nlinarith [sigmoid_lt_one (d / σ)]
  refine ⟨by rw [← hfix]; nlinarith, hlt, fun {a b} hab s₀ h₀ ↦ ?_⟩
  intro x s
  have hsn : sigmoid (-d / σ) = 1 - sigmoid (d / σ) := by rw [neg_div, sigmoid_neg]
  -- the differences alternate between `-d` and `d`
  have hD : ∀ t, s t a - s t b = if Even t then -d else d := by
    intro t
    induction t with
    | zero => simpa [s, ratings] using h₀
    | succ t ih =>
      have hstep := diff_succ K σ hab x s₀ t
      have hw : winProb σ (ratings K σ (fun _ ↦ (a, b)) x s₀ t) a b =
          sigmoid ((s t a - s t b) / σ) := rfl
      simp only [s] at ih ⊢
      rw [hstep, hw, ih]
      rcases Nat.even_or_odd t with he | ho
      · have hne : ¬Even (t + 1) := Nat.not_even_iff_odd.2 he.add_one
        simp only [he, ite_true, hne, ite_false, x, hsn]
        linarith
      · have hne : Even (t + 1) := ho.add_one
        have hno : ¬Even t := Nat.not_even_iff_odd.2 ho
        simp only [hno, ite_false, hne, ite_true, x]
        linarith
  refine ⟨hD, fun t ↦ ?_, ?_, fun m ↦ ?_⟩
  · have hw : winProb σ (s t) a b = sigmoid ((s t a - s t b) / σ) := rfl
    rw [hw, hD t]
    by_cases he : Even t
    · simp only [he, ite_true]
    · simp only [he, ite_false, hsn]
  · rw [one_div, ← sigmoid_zero]
    exact sigmoid_strictMono (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
  · have h := diff_eq_add_sum K σ hab x s₀ (2 * m)
    have h2 := hD (2 * m)
    simp only [s, even_two_mul, ite_true] at h2
    rw [h2, h₀] at h
    have : 2 * K * ∑ t ∈ range (2 * m), (x t - winProb σ (s t) a b) = 0 := by
      simp only [s]; linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (by positivity)
    · exact h0

end Cslib.MachineLearning.EloRating
