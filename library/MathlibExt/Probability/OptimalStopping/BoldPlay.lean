/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Bold play is optimal in a subfair casino

A gambler with fortune $x \in [0, 1]$ wants to reach the fortune $1$. At each play the gambler
chooses a stake $s \in [0, \min(x, 1 - x)]$, which may depend on all earlier outcomes; the stake is
won with probability $p$ and lost with probability $q = 1 - p$, independently of the earlier plays.
To reach a goal against the odds, should one stake as much as possible? Bold play stakes $\min(x,
1 - x)$ at every play. When $p \le 1/2$, no strategy reaches $1$ within $n$ plays with a larger
probability than bold play, for every $n$; when $1/2 < p < 1$, bold play is not optimal from the
fortune $1/2$.

* `stake`: the stake played at the fortune $x$ by a strategy, its proposed stake cut to the
  interval $[0, \min(x, 1 - x)]$.
* `stake_of_mem`: a proposed stake in $[0, \min(x, 1 - x)]$ is played as it is.
* `reach`: the probability $R_n(\sigma, x)$ that the strategy $\sigma$ reaches the fortune $1$ from
  $x$ within $n$ plays.
* `boldWithin`: the probability $W_n(x)$ that bold play reaches $1$ from $x$ within $n$ plays.
* `boldValue`: the probability $Q(x) = \sup_n W_n(x)$ that bold play reaches $1$ from $x$.
* `boldValue_spec`: for $0 \le p \le 1$, $W_n(x)$ is nondecreasing in $n$ and tends to $Q(x)$,
  $0 \le Q \le 1$, $Q(x) = 0$ for $x \le 0$, $Q(x) = 1$ for $x \ge 1$, $Q(x) = p\,Q(2x)$ for
  $x \le 1/2$ and $Q(x) = p + q\,Q(2x - 1)$ for $1/2 \le x \le 1$.
* `boldValue_superharmonic`: for $0 \le p \le 1/2$ and $0 \le s \le \min(x, 1 - x)$,
  $p\,W_n(x + s) + q\,W_n(x - s) \le W_{n+1}(x)$ for every $n$, and
  $p\,Q(x + s) + q\,Q(x - s) \le Q(x)$.
* `reach_le_boldValue`: for $0 \le p \le 1/2$, every strategy $\sigma$, every $n$ and every real
  $x$, bold play is the strategy that always proposes the stake $1$, and
  $R_n(\sigma, x) \le W_n(x) \le Q(x)$.
* `bold_not_optimal`: for $1/2 < p < 1$, the strategy that stakes $1/4$ at the fortune $1/2$ and
  then plays boldly reaches $1$ within $n$ plays with probability at least $p^2 (1 + 2q)$ for
  every $n \ge 3$, while $Q(1/2) = p < p^2 (1 + 2q)$.

**Reading.** With $p = 9/20$ and the fortune $1/2$, bold play stakes everything and reaches $1$ with
probability $9/20$; by `reach_le_boldValue`, no strategy does better within any number of plays, and
stakes of $1/10$ reach $1$ within $n$ plays with probability at most
$1/(1 + (11/9)^5) \approx 0.268$, for every $n$ (a test). With $p = 3/5$, staking $1/4$ first and
then playing boldly reaches $1$ within $3$ plays with probability $81/125$, more than the
probability $3/5$ that bold play ever reaches $1$.

The bounds concern strategies whose stakes are determined by the past outcomes; randomized stakes
are not treated.

## References

* L. E. Dubins and L. J. Savage, *How to Gamble If You Must: Inequalities for Stochastic Processes*,
  McGraw-Hill (1965).
* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley (1995), Section 7.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Probability.BoldPlay

/-- **The stake of a strategy at a fortune, cut to the admissible interval.** A strategy is a
function $\sigma$ that gives, for every finite sequence $l$ of past outcomes (wins and losses, in
the order of the plays), a proposed stake $\sigma(l) \in \mathbb{R}$. At the fortune $x$ after the
outcomes $l$, the stake played is the proposed stake cut to the interval $[0, \min(x, 1 - x)]$:

$$\max\bigl(0, \min(\sigma(l), \min(x, 1 - x))\bigr).$$

Here $l$ is the empty sequence: after each play the strategy is replaced by the one that reads
only the later outcomes. A proposed stake in $[0, \min(x, 1 - x)]$ is played as it is.

Source: the stakes of a strategy in the casino of L. E. Dubins and L. J. Savage, *How to Gamble If
You Must: Inequalities for Stochastic Processes*, McGraw-Hill (1965); written here with the cut to
the admissible interval. -/
noncomputable def stake (σ : List Bool → ℝ) (x : ℝ) : ℝ := max 0 (min (σ []) (min x (1 - x)))

/-- **A proposed stake in the admissible interval is played as it is.** Let $\sigma$ be a strategy,
a function giving a proposed stake after every finite sequence of past outcomes, and $x$ a real
fortune. If the proposed stake $\sigma(l)$ before the next play lies in $[0, \min(x, 1 - x)]$, then
the stake played at $x$ is $\sigma(l)$.

Source: derived here, with its proof. -/
theorem stake_of_mem (σ : List Bool → ℝ) {x : ℝ} (h0 : 0 ≤ σ []) (h1 : σ [] ≤ min x (1 - x)) :
    stake σ x = σ [] := by
  rw [stake, min_eq_left h1, max_eq_right h0]

/-- **Probability that a strategy reaches the fortune $1$ within $n$ plays.** Let $p$ be a real
number (the probability of winning a play), $\sigma$ a strategy giving a proposed stake after each
finite sequence of past outcomes, and $x$ a real fortune. The quantity $R_n(\sigma, x)$ is defined
by recursion on $n$: it is $1$ if $x \ge 1$; for $n = 0$ and $x < 1$ it is $0$; and for $x < 1$,

$$R_{n+1}(\sigma, x) = p\, R_n(\sigma_{+}, x + s) + (1 - p)\, R_n(\sigma_{-}, x - s),$$

where $s$ is the stake played at $x$, and $\sigma_{+}$, $\sigma_{-}$ are the strategy
after a win and after a loss: $\sigma_{\pm}(l) = \sigma(b :: l)$ with $b$ the outcome. For
$0 \le p \le 1$ it stands for the probability that the fortune reaches $1$ within $n$ independent
plays, each won with probability $p$.

Source: the probability of reaching the goal in the casino of L. E. Dubins and L. J. Savage, *How to
Gamble If You Must: Inequalities for Stochastic Processes*, McGraw-Hill (1965); written here as a
recursion on the number of plays. -/
noncomputable def reach (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ → ℝ
  | 0, _, x => if 1 ≤ x then 1 else 0
  | n + 1, σ, x => if 1 ≤ x then 1 else
      p * reach p n (fun l => σ (true :: l)) (x + stake σ x) +
        (1 - p) * reach p n (fun l => σ (false :: l)) (x - stake σ x)

/-- **Probability that bold play reaches the fortune $1$ within $n$ plays.** Let $p$ be a real
number (the probability of winning a play) and $x$ a real fortune. Bold play stakes
$\min(x, 1 - x)$. The quantity $W_n(x)$ is defined by recursion on $n$: it is $1$ if $x \ge 1$;
for $n = 0$ and $x < 1$ it is $0$; and for $x < 1$, $W_{n+1}(x) = p\, W_n(2x)$ if $x \le 1/2$ and
$W_{n+1}(x) = p + (1 - p)\, W_n(2x - 1)$ if $x > 1/2$. For $0 \le p \le 1$ it stands for the
probability that bold play reaches $1$ from $x$ within $n$ independent plays, each won with
probability $p$.

Source: bold play is the strategy of L. E. Dubins and L. J. Savage, *How to Gamble If You Must:
Inequalities for Stochastic Processes*, McGraw-Hill (1965); written here as a recursion on the
number of plays. -/
noncomputable def boldWithin (p : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 1 ≤ x then 1 else 0
  | n + 1, x => if 1 ≤ x then 1 else
      if x ≤ 1 / 2 then p * boldWithin p n (2 * x) else p + (1 - p) * boldWithin p n (2 * x - 1)

/-- **Probability that bold play reaches the fortune $1$.** For a real $p$ and a real fortune $x$,
$Q(x) = \sup_n W_n(x)$, where $W_n(x)$ is the probability that bold play, which stakes
$\min(x, 1 - x)$, reaches $1$ from $x$ within $n$ plays. The supremum of a family of reals that is
not bounded above is $0$; for $0 \le p \le 1$, $Q(x)$ is the limit of $W_n(x)$.

Source: the probability that bold play reaches the goal, of L. E. Dubins and L. J. Savage, *How to
Gamble If You Must: Inequalities for Stochastic Processes*, McGraw-Hill (1965) and P. Billingsley,
*Probability and Measure*, 3rd ed., Wiley (1995), Section 7; written here as the supremum over the
number of plays. -/
noncomputable def boldValue (p x : ℝ) : ℝ := ⨆ n, boldWithin p n x

/-! ### Bold play -/

section Bold

variable {p : ℝ}

-- Bold play has reached `1` once the fortune is at least `1`.
private theorem boldWithin_of_one_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : boldWithin p n x = 1 := by
  cases n <;> simp [boldWithin, hx]

-- Without plays, bold play has not reached `1` below `1`.
private theorem boldWithin_zero_of_lt {x : ℝ} (hx : x < 1) : boldWithin p 0 x = 0 := by
  simp [boldWithin, not_le.2 hx]

-- One play from a fortune at most `1/2`.
private theorem boldWithin_succ_of_le_half (n : ℕ) {x : ℝ} (hx : x ≤ 1 / 2) :
    boldWithin p (n + 1) x = p * boldWithin p n (2 * x) := by
  have h1 : ¬ 1 ≤ x := by linarith
  simp only [boldWithin, h1, hx, ↓reduceIte]

-- From a fortune at most `0`, bold play never reaches `1`.
private theorem boldWithin_of_nonpos : ∀ (n : ℕ) {x : ℝ}, x ≤ 0 → boldWithin p n x = 0
  | 0, x, hx => boldWithin_zero_of_lt (by linarith)
  | n + 1, x, hx => by
    rw [boldWithin_succ_of_le_half n (by linarith), boldWithin_of_nonpos n (by linarith), mul_zero]

-- One play from a fortune between `1/2` and `1`.
private theorem boldWithin_succ_of_half_le (n : ℕ) {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    boldWithin p (n + 1) x = p + (1 - p) * boldWithin p n (2 * x - 1) := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · rw [boldWithin_of_one_le _ le_rfl, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      boldWithin_of_one_le _ le_rfl]
    ring
  rcases eq_or_lt_of_le hx with h | h
  · subst h
    rw [boldWithin_succ_of_le_half n le_rfl, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, boldWithin_of_one_le _ le_rfl,
      boldWithin_of_nonpos _ le_rfl]
    ring
  · have h1 : ¬ 1 ≤ x := not_le.2 hlt
    have h2 : ¬ x ≤ 1 / 2 := not_le.2 h
    simp only [boldWithin, h1, h2, ↓reduceIte]

variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

-- The probabilities of bold play lie in `[0, 1]`.
private theorem boldWithin_mem : ∀ (n : ℕ) (x : ℝ), 0 ≤ boldWithin p n x ∧ boldWithin p n x ≤ 1
  | 0, x => by
    by_cases h : 1 ≤ x
    · rw [boldWithin_of_one_le _ h]; norm_num
    · rw [boldWithin_zero_of_lt (not_le.1 h)]; norm_num
  | n + 1, x => by
    have ih := boldWithin_mem n
    by_cases h1 : 1 ≤ x
    · rw [boldWithin_of_one_le _ h1]; norm_num
    rcases le_or_gt x (1 / 2) with h | h
    · rw [boldWithin_succ_of_le_half n h]
      have := ih (2 * x)
      constructor <;> nlinarith [this.1, this.2]
    · rw [boldWithin_succ_of_half_le n h.le (by linarith)]
      have := ih (2 * x - 1)
      constructor <;> nlinarith [this.1, this.2]

-- More plays do not lower the probability of bold play.
private theorem boldWithin_le_succ : ∀ (n : ℕ) (x : ℝ), boldWithin p n x ≤ boldWithin p (n + 1) x
  | 0, x => by
    by_cases h : 1 ≤ x
    · rw [boldWithin_of_one_le _ h, boldWithin_of_one_le _ h]
    · rw [boldWithin_zero_of_lt (not_le.1 h)]; exact (boldWithin_mem hp0 hp1 1 x).1
  | n + 1, x => by
    have ih := boldWithin_le_succ n
    by_cases h1 : 1 ≤ x
    · rw [boldWithin_of_one_le _ h1, boldWithin_of_one_le _ h1]
    rcases le_or_gt x (1 / 2) with h | h
    · rw [boldWithin_succ_of_le_half n h, boldWithin_succ_of_le_half (n + 1) h]
      exact mul_le_mul_of_nonneg_left (ih _) hp0
    · rw [boldWithin_succ_of_half_le n h.le (by linarith),
        boldWithin_succ_of_half_le (n + 1) h.le (by linarith)]
      nlinarith [ih (2 * x - 1)]

-- The probabilities of bold play are at most its limit.
private theorem boldWithin_le_boldValue (n : ℕ) (x : ℝ) : boldWithin p n x ≤ boldValue p x :=
  le_ciSup (f := fun k => boldWithin p k x)
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (boldWithin_mem hp0 hp1 k x).2⟩ n

end Bold

section Inequalities

variable {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
include hp0 hp

-- Two inequalities for bold play within `n` plays: superadditivity, and its mirror image at `1`.
private theorem boldWithin_super : ∀ n : ℕ,
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      boldWithin p n a + boldWithin p n b ≤ boldWithin p n (a + b)) ∧
    (∀ a b : ℝ, a ≤ 1 → b ≤ 1 → 1 ≤ a + b →
      boldWithin p n a + boldWithin p n b ≤ 1 + boldWithin p n (a + b - 1))
  | 0 => by
    have hm := boldWithin_mem hp0 (by linarith : p ≤ 1) 0
    constructor
    · intro a b ha hb hab
      by_cases h1 : 1 ≤ a
      · rw [boldWithin_of_one_le _ h1, show b = 0 by linarith, boldWithin_of_nonpos _ le_rfl,
          add_zero, boldWithin_of_one_le _ (by linarith)]
      · by_cases h2 : 1 ≤ b
        · rw [boldWithin_of_one_le _ h2, show a = 0 by linarith, boldWithin_of_nonpos _ le_rfl,
            zero_add, boldWithin_of_one_le _ (by linarith)]
        · rw [boldWithin_zero_of_lt (not_le.1 h1), boldWithin_zero_of_lt (not_le.1 h2), zero_add]
          exact (hm _).1
    · intro a b ha hb hab
      by_cases h1 : 1 ≤ a
      · by_cases h2 : 1 ≤ b
        · rw [boldWithin_of_one_le _ h1, boldWithin_of_one_le _ h2,
            boldWithin_of_one_le _ (by linarith)]
        · rw [boldWithin_of_one_le _ h1, boldWithin_zero_of_lt (not_le.1 h2)]
          linarith [(hm (a + b - 1)).1]
      · rw [boldWithin_zero_of_lt (not_le.1 h1)]
        linarith [(hm b).2, (hm (a + b - 1)).1]
  | n + 1 => by
    obtain ⟨S1, S2⟩ := boldWithin_super n
    have hm := boldWithin_mem hp0 (by linarith : p ≤ 1) n
    have hL := fun y (hy : y ≤ 1 / 2) => boldWithin_succ_of_le_half (p := p) n hy
    have hR := fun y (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1) => boldWithin_succ_of_half_le (p := p) n hy hy1
    -- Superadditivity at `n + 1`.
    have T1 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → a ≤ 1 / 2 →
        boldWithin p (n + 1) a + boldWithin p (n + 1) b ≤ boldWithin p (n + 1) (a + b) := by
      intro a b ha hb hab ha2
      rcases le_or_gt (a + b) (1 / 2) with h | h
      · rw [hL _ h, hL a ha2, hL b (by linarith)]
        have := S1 (2 * a) (2 * b) (by linarith) (by linarith) (by linarith)
        rw [show 2 * (a + b) = 2 * a + 2 * b by ring]
        nlinarith [mul_le_mul_of_nonneg_left this hp0]
      · rcases le_or_gt b (1 / 2) with hb2 | hb2
        · rw [hR _ h.le hab, hL a ha2, hL b hb2]
          have := S2 (2 * a) (2 * b) (by linarith) (by linarith) (by linarith)
          have h0 := (hm (2 * a + 2 * b - 1)).1
          rw [show 2 * (a + b) - 1 = 2 * a + 2 * b - 1 by ring]
          nlinarith [mul_le_mul_of_nonneg_left this hp0]
        · rw [hR _ h.le hab, hL a ha2, hR b hb2.le (by linarith)]
          have := S1 (2 * b - 1) (2 * a) (by linarith) (by linarith) (by linarith)
          have h0 := (hm (2 * a)).1
          rw [show 2 * (a + b) - 1 = 2 * b - 1 + 2 * a by ring]
          nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 - p)]
    -- The mirror inequality at `n + 1`.
    have T2 : ∀ a b : ℝ, a ≤ 1 → b ≤ 1 → 1 ≤ a + b → 1 / 2 ≤ b →
        boldWithin p (n + 1) a + boldWithin p (n + 1) b ≤ 1 + boldWithin p (n + 1) (a + b - 1) := by
      intro a b ha hb hab hb2
      rcases lt_or_ge a (1 / 2) with ha2 | ha2
      · rw [hL a ha2.le, hR b hb2 hb, hL (a + b - 1) (by linarith)]
        have := S2 (2 * a) (2 * b - 1) (by linarith) (by linarith) (by linarith)
        have h1 := (hm (2 * b - 1)).2
        rw [show 2 * (a + b - 1) = 2 * a + (2 * b - 1) - 1 by ring]
        nlinarith [mul_le_mul_of_nonneg_left this hp0]
      · rw [hR a ha2 ha, hR b hb2 hb]
        rcases le_or_gt (1 / 2) (a + b - 1) with h | h
        · rw [hR _ h (by linarith)]
          have := S2 (2 * a - 1) (2 * b - 1) (by linarith) (by linarith) (by linarith)
          rw [show 2 * (a + b - 1) - 1 = 2 * a - 1 + (2 * b - 1) - 1 by ring]
          nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 - p)]
        · rw [hL _ h.le]
          have := S1 (2 * a - 1) (2 * b - 1) (by linarith) (by linarith) (by linarith)
          have h1 := (hm (2 * (a + b - 1))).2
          rw [show 2 * (a + b - 1) = 2 * a - 1 + (2 * b - 1) by ring] at h1 ⊢
          nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 - p)]
    constructor
    · intro a b ha hb hab
      rcases le_or_gt a (1 / 2) with ha2 | ha2
      · exact T1 a b ha hb hab ha2
      · rw [add_comm (boldWithin p (n + 1) a), add_comm a]
        exact T1 b a hb ha (by linarith) (by linarith)
    · intro a b ha hb hab
      rcases le_or_gt (1 / 2) b with hb2 | hb2
      · exact T2 a b ha hb hab hb2
      · rw [add_comm (boldWithin p (n + 1) a), add_comm a]
        exact T2 b a hb ha (by linarith) (by linarith)

-- One play of any admissible stake loses against bold play with one more play.
private theorem boldWithin_step : ∀ (n : ℕ) (x s : ℝ), 0 ≤ s → s ≤ x → x + s ≤ 1 →
    p * boldWithin p n (x + s) + (1 - p) * boldWithin p n (x - s) ≤ boldWithin p (n + 1) x
  | 0, x, s, hs0, hsx, hs1 => by
    have hm := boldWithin_mem hp0 (by linarith : p ≤ 1)
    by_cases hx1 : 1 ≤ x
    · rw [show s = 0 by linarith, add_zero, sub_zero, boldWithin_of_one_le _ hx1,
        boldWithin_of_one_le _ hx1]
      ring_nf
      exact le_rfl
    rw [boldWithin_zero_of_lt (x := x - s) (by linarith)]
    by_cases h : 1 ≤ x + s
    · rw [boldWithin_of_one_le _ h, boldWithin_succ_of_half_le 0 (by linarith) (by linarith)]
      nlinarith [(hm 0 (2 * x - 1)).1]
    · rw [boldWithin_zero_of_lt (not_le.1 h)]
      simpa using (hm 1 x).1
  | n + 1, x, s, hs0, hsx, hs1 => by
    have IH := boldWithin_step n
    obtain ⟨S1, S2⟩ := boldWithin_super hp0 hp n
    have hm := boldWithin_mem hp0 (by linarith : p ≤ 1) n
    have hL := fun k y (hy : y ≤ 1 / 2) => boldWithin_succ_of_le_half (p := p) k hy
    have hR := fun k y (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1) =>
      boldWithin_succ_of_half_le (p := p) k hy hy1
    rcases le_or_gt (x + s) (1 / 2) with h | h
    · rw [hL _ _ h, hL _ (x - s) (by linarith), hL _ x (by linarith)]
      have := IH (2 * x) (2 * s) (by linarith) (by linarith) (by linarith)
      rw [show 2 * (x + s) = 2 * x + 2 * s by ring, show 2 * (x - s) = 2 * x - 2 * s by ring]
      nlinarith [mul_le_mul_of_nonneg_left this hp0]
    rcases le_or_gt (1 / 2) (x - s) with h' | h'
    · rw [hR _ _ (by linarith) hs1, hR _ (x - s) h' (by linarith), hR _ x (by linarith)
        (by linarith)]
      have := IH (2 * x - 1) (2 * s) (by linarith) (by linarith) (by linarith)
      rw [show 2 * (x + s) - 1 = 2 * x - 1 + 2 * s by ring,
        show 2 * (x - s) - 1 = 2 * x - 1 - 2 * s by ring]
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 - p)]
    rw [hR _ _ h.le hs1, hL _ (x - s) h'.le]
    rcases le_or_gt x (1 / 2) with hx | hx
    · rw [hL _ x hx, hR n (2 * x) (by linarith) (by linarith)]
      have := S1 (2 * (x + s) - 1) (2 * (x - s)) (by linarith) (by linarith) (by linarith)
      rw [show 2 * (x + s) - 1 + 2 * (x - s) = 2 * (2 * x) - 1 by ring] at this
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ 1 - p))]
    · rw [hR _ x hx.le (by linarith), hL n (2 * x - 1) (by linarith)]
      have := S2 (2 * (x + s) - 1) (2 * (x - s)) (by linarith) (by linarith) (by linarith)
      rw [show 2 * (x + s) - 1 + 2 * (x - s) - 1 = 2 * (2 * x - 1) by ring] at this
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ 1 - p))]

end Inequalities

/-! ### Strategies -/

section Strategies

variable {p : ℝ}

-- One play from a fortune below `1`.
private theorem reach_succ_of_lt (n : ℕ) (σ : List Bool → ℝ) {x : ℝ} (hx : x < 1) :
    reach p (n + 1) σ x = p * reach p n (fun l => σ (true :: l)) (x + stake σ x) +
      (1 - p) * reach p n (fun l => σ (false :: l)) (x - stake σ x) := by
  have h1 : ¬ 1 ≤ x := not_le.2 hx
  simp only [reach, h1, ↓reduceIte]

-- Once the fortune is at least `1`, it has reached `1`.
private theorem reach_of_one_le (n : ℕ) (σ : List Bool → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    reach p n σ x = 1 := by
  cases n <;> simp [reach, hx]

-- From a negative fortune, every stake is `0` and the fortune never reaches `1`.
private theorem reach_of_neg : ∀ (n : ℕ) (σ : List Bool → ℝ) {x : ℝ}, x < 0 → reach p n σ x = 0
  | 0, σ, x, hx => by simp [reach, show ¬ (1 : ℝ) ≤ x by linarith]
  | n + 1, σ, x, hx => by
    have hs : stake σ x = 0 :=
      max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hx.le))
    rw [reach_succ_of_lt n σ (by linarith), hs, add_zero, sub_zero, reach_of_neg n _ hx,
      reach_of_neg n _ hx]
    ring

-- The stake lies in `[0, min(x, 1 - x)]` for a fortune `x` in `[0, 1]`.
private theorem stake_bounds (σ : List Bool → ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ stake σ x ∧ stake σ x ≤ x ∧ x + stake σ x ≤ 1 := by
  refine ⟨le_max_left _ _, max_le hx0 ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  have : stake σ x ≤ 1 - x := max_le (by linarith) ((min_le_right _ _).trans (min_le_right _ _))
  linarith

-- Bold play is the strategy that proposes the stake `1` after every history.
private theorem reach_bold : ∀ (n : ℕ) (x : ℝ), reach p n (fun _ => 1) x = boldWithin p n x
  | 0, x => by simp [reach, boldWithin]
  | n + 1, x => by
    by_cases h1 : 1 ≤ x
    · rw [reach_of_one_le _ _ h1, boldWithin_of_one_le _ h1]
    by_cases h0 : x < 0
    · rw [reach_of_neg _ _ h0, boldWithin_succ_of_le_half n (by linarith),
        boldWithin_of_nonpos n (by linarith), mul_zero]
    push Not at h1 h0
    rw [reach_succ_of_lt n _ h1, reach_bold n, reach_bold n]
    rcases le_or_gt x (1 / 2) with hx | hx
    · have hs : stake (fun _ => (1 : ℝ)) x = x := by
        simp only [stake]
        rw [min_eq_left (by linarith : x ≤ 1 - x), min_eq_right (by linarith : x ≤ 1),
          max_eq_right h0]
      rw [hs, sub_self, boldWithin_of_nonpos n le_rfl, boldWithin_succ_of_le_half n hx,
        show x + x = 2 * x by ring]
      ring
    · have hs : stake (fun _ => (1 : ℝ)) x = 1 - x := by
        simp only [stake]
        rw [min_eq_right (by linarith : 1 - x ≤ x), min_eq_right (by linarith : 1 - x ≤ 1),
          max_eq_right (by linarith)]
      rw [hs, show x + (1 - x) = 1 by ring, boldWithin_of_one_le n le_rfl,
        boldWithin_succ_of_half_le n hx.le h1.le, show x - (1 - x) = 2 * x - 1 by ring, mul_one]

variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

-- The probabilities of a strategy are nonnegative.
private theorem reach_nonneg : ∀ (n : ℕ) (σ : List Bool → ℝ) (x : ℝ), 0 ≤ reach p n σ x
  | 0, σ, x => by unfold reach; split_ifs <;> norm_num
  | n + 1, σ, x => by
    by_cases h1 : 1 ≤ x
    · rw [reach_of_one_le _ _ h1]; norm_num
    rw [reach_succ_of_lt n σ (not_le.1 h1)]
    have := reach_nonneg n
    exact add_nonneg (mul_nonneg hp0 (this _ _)) (mul_nonneg (by linarith) (this _ _))

-- More plays do not lower the probability of a strategy.
private theorem reach_le_succ : ∀ (n : ℕ) (σ : List Bool → ℝ) (x : ℝ),
    reach p n σ x ≤ reach p (n + 1) σ x
  | 0, σ, x => by
    by_cases h1 : 1 ≤ x
    · rw [reach_of_one_le _ _ h1, reach_of_one_le _ _ h1]
    · have : reach p 0 σ x = 0 := by simp [reach, h1]
      rw [this]
      exact reach_nonneg hp0 hp1 1 σ x
  | n + 1, σ, x => by
    by_cases h1 : 1 ≤ x
    · rw [reach_of_one_le _ _ h1, reach_of_one_le _ _ h1]
    rw [reach_succ_of_lt n σ (not_le.1 h1), reach_succ_of_lt (n + 1) σ (not_le.1 h1)]
    have := reach_le_succ n
    exact add_le_add (mul_le_mul_of_nonneg_left (this _ _) hp0)
      (mul_le_mul_of_nonneg_left (this _ _) (by linarith))

end Strategies

-- No strategy beats bold play within `n` plays when `p ≤ 1/2`.
private theorem reach_le_boldWithin {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    ∀ (n : ℕ) (σ : List Bool → ℝ) (x : ℝ), reach p n σ x ≤ boldWithin p n x
  | 0, σ, x => by simp [reach, boldWithin]
  | n + 1, σ, x => by
    by_cases h1 : 1 ≤ x
    · rw [reach_of_one_le _ _ h1, boldWithin_of_one_le _ h1]
    by_cases h0 : x < 0
    · rw [reach_of_neg _ _ h0]
      exact (boldWithin_mem hp0 (by linarith) _ _).1
    push Not at h1 h0
    obtain ⟨hs0, hsx, hs1⟩ := stake_bounds σ h0 h1.le
    rw [reach_succ_of_lt n σ h1]
    have IH := reach_le_boldWithin hp0 hp n
    calc _ ≤ p * boldWithin p n (x + stake σ x) + (1 - p) * boldWithin p n (x - stake σ x) :=
          add_le_add (mul_le_mul_of_nonneg_left (IH _ _) hp0)
            (mul_le_mul_of_nonneg_left (IH _ _) (by linarith))
      _ ≤ boldWithin p (n + 1) x := boldWithin_step hp0 hp n x _ hs0 hsx hs1

/-- **For $0 \le p \le 1$, the probability that bold play reaches $1$ within $n$ plays is
nondecreasing in $n$ and tends to $Q(x)$, and $Q$ satisfies $Q(x) = p\,Q(2x)$ for $x \le 1/2$ and
$Q(x) = p + (1 - p)\,Q(2x - 1)$ for $1/2 \le x \le 1$.** Let $p$ be a real number, $q = 1 - p$,
$W_n(x)$ the probability that bold play, which stakes $\min(x, 1 - x)$, reaches the fortune $1$ from
$x$ within $n$ plays, defined by $W_n(x) = 1$ for $x \ge 1$, $W_0(x) = 0$ for $x < 1$, and for
$x < 1$, $W_{n+1}(x) = p\, W_n(2x)$ if $x \le 1/2$ and $W_{n+1}(x) = p + q\, W_n(2x - 1)$ if
$x > 1/2$; and let $Q(x) = \sup_n W_n(x)$. If $0 \le p \le 1$, then:

1. $W_n(x) \le W_{n+1}(x)$ for every $n$ and every real $x$;
2. $W_n(x) \to Q(x)$ as $n \to \infty$, for every real $x$;
3. $0 \le Q(x) \le 1$ for every real $x$;
4. $Q(x) = 0$ for $x \le 0$, and $Q(x) = 1$ for $x \ge 1$;
5. $Q(x) = p\, Q(2x)$ for $x \le 1/2$;
6. $Q(x) = p + q\, Q(2x - 1)$ for $1/2 \le x \le 1$.

Source: the two functional equations of $Q$, with $Q(0) = 0$ and $Q(1) = 1$, are in P. Billingsley,
*Probability and Measure*, 3rd ed., Wiley (1995), Section 7. Derived here: items 1 to 3, and item 4
for $x < 0$ and $x > 1$, with their proofs. -/
theorem boldValue_spec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ n x, boldWithin p n x ≤ boldWithin p (n + 1) x) ∧
    (∀ x, Tendsto (fun n => boldWithin p n x) atTop (𝓝 (boldValue p x))) ∧
    (∀ x, 0 ≤ boldValue p x ∧ boldValue p x ≤ 1) ∧
    (∀ x, x ≤ 0 → boldValue p x = 0) ∧
    (∀ x, 1 ≤ x → boldValue p x = 1) ∧
    (∀ x, x ≤ 1 / 2 → boldValue p x = p * boldValue p (2 * x)) ∧
    (∀ x, 1 / 2 ≤ x → x ≤ 1 → boldValue p x = p + (1 - p) * boldValue p (2 * x - 1)) := by
  have hmem := boldWithin_mem hp0 hp1
  have hmono := boldWithin_le_succ hp0 hp1
  have hbdd : ∀ x, BddAbove (Set.range fun n => boldWithin p n x) :=
    fun x => ⟨1, by rintro _ ⟨n, rfl⟩; exact (hmem n x).2⟩
  have htend : ∀ x, Tendsto (fun n => boldWithin p n x) atTop (𝓝 (boldValue p x)) :=
    fun x => tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hmono n x) (hbdd x)
  refine ⟨hmono, htend, fun x => ⟨(hmem 0 x).1.trans (le_ciSup (hbdd x) 0),
    ciSup_le fun n => (hmem n x).2⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [boldValue, boldWithin_of_nonpos _ hx, ciSup_const]
  · intro x hx
    simp only [boldValue, boldWithin_of_one_le _ hx, ciSup_const]
  · intro x hx
    have h1 := (tendsto_add_atTop_iff_nat 1).2 (htend x)
    have e : (fun n => boldWithin p (n + 1) x) = fun n => p * boldWithin p n (2 * x) :=
      funext fun n => boldWithin_succ_of_le_half n hx
    rw [e] at h1
    exact tendsto_nhds_unique h1 ((htend (2 * x)).const_mul p)
  · intro x hx hx1
    have h1 := (tendsto_add_atTop_iff_nat 1).2 (htend x)
    have e : (fun n => boldWithin p (n + 1) x) =
        fun n => p + (1 - p) * boldWithin p n (2 * x - 1) :=
      funext fun n => boldWithin_succ_of_half_le n hx hx1
    rw [e] at h1
    exact tendsto_nhds_unique h1 (((htend (2 * x - 1)).const_mul (1 - p)).const_add p)

/-- **For $0 \le p \le 1/2$ and $0 \le s \le \min(x, 1 - x)$:
$p\,W_n(x + s) + (1 - p)\,W_n(x - s) \le W_{n+1}(x)$ for every $n$, and
$p\,Q(x + s) + (1 - p)\,Q(x - s) \le Q(x)$.** Let $p$ be a real number, $q = 1 - p$, $W_n(x)$ the
probability that bold play, which stakes $\min(x, 1 - x)$, reaches the fortune $1$ from $x$ within
$n$ plays, defined by $W_n(x) = 1$ for $x \ge 1$, $W_0(x) = 0$ for $x < 1$, and for $x < 1$,
$W_{n+1}(x) = p\, W_n(2x)$ if $x \le 1/2$ and $W_{n+1}(x) = p + q\, W_n(2x - 1)$ if $x > 1/2$; and
let $Q(x) = \sup_n W_n(x)$. Let $0 \le p \le 1/2$ and $0 \le s \le x$ with $x + s \le 1$. Then:

1. $p\, W_n(x + s) + q\, W_n(x - s) \le W_{n+1}(x)$ for every $n$;
2. $p\, Q(x + s) + q\, Q(x - s) \le Q(x)$.

Source: in substance, item 2 is the key step of the proof that bold play is optimal in P.
Billingsley, *Probability and Measure*, 3rd ed., Wiley (1995), Section 7. Derived here: item 1 in
this form, with its proof through two inequalities for bold play within $n$ plays; item 2 follows
from it as $n \to \infty$. -/
theorem boldValue_superharmonic {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) {x s : ℝ} (hs0 : 0 ≤ s)
    (hsx : s ≤ x) (hs1 : x + s ≤ 1) :
    (∀ n, p * boldWithin p n (x + s) + (1 - p) * boldWithin p n (x - s) ≤
      boldWithin p (n + 1) x) ∧
    p * boldValue p (x + s) + (1 - p) * boldValue p (x - s) ≤ boldValue p x := by
  have hstep := fun n => boldWithin_step hp0 hp n x s hs0 hsx hs1
  refine ⟨hstep, ?_⟩
  obtain ⟨-, htend, -⟩ := boldValue_spec hp0 (by linarith : p ≤ 1)
  have hlim := ((htend (x + s)).const_mul p).add ((htend (x - s)).const_mul (1 - p))
  exact le_of_tendsto' hlim fun n =>
    (hstep n).trans (boldWithin_le_boldValue hp0 (by linarith) (n + 1) x)

/-- **For $0 \le p \le 1/2$, no strategy whose stakes are determined by the past outcomes reaches
the fortune $1$ within $n$ plays with a larger probability than bold play, for every $n$ and every
starting fortune, and this probability is at most $Q(x)$.** Let $0 \le p \le 1/2$, $q = 1 - p$, and
let $\sigma$ be a strategy: a function giving a proposed stake after every finite sequence of past
outcomes, so that the stake may depend on all past outcomes; at the fortune $y$ a proposed stake
outside $[0, \min(y, 1 - y)]$ is cut to that interval, and stakes are not randomized. Let
$R_n(\sigma, x)$ be the probability that $\sigma$ reaches the fortune $1$ from $x$ within $n$ plays,
each won with probability $p$ independently, $W_n(x)$ that of bold play, which stakes
$\min(y, 1 - y)$ at the fortune $y$, and $Q(x) = \sup_n W_n(x)$. Then for every $n$
and every real $x$:

1. $R_n(\sigma_1, x) = W_n(x)$ for the strategy $\sigma_1$ that always proposes the stake $1$, so
   that bold play is a strategy;
2. $R_n(\sigma, x) \le W_n(x)$;
3. $W_n(x) \le Q(x)$.

Source: in substance, the optimality of bold play for $p \le 1/2$, also when the number of plays is
limited, is in L. E. Dubins and L. J. Savage, *How to Gamble If You Must: Inequalities for
Stochastic Processes*, McGraw-Hill (1965), with a proof of the optimality for an unlimited number of
plays in P. Billingsley, *Probability and Measure*, 3rd ed., Wiley (1995), Section 7. Derived here:
this form, for strategies whose stakes are cut to $[0, \min(x, 1 - x)]$, with its proof through the
probabilities within $n$ plays. -/
theorem reach_le_boldValue {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (σ : List Bool → ℝ) (n : ℕ)
    (x : ℝ) :
    reach p n (fun _ => 1) x = boldWithin p n x ∧ reach p n σ x ≤ boldWithin p n x ∧
      boldWithin p n x ≤ boldValue p x := by
  exact ⟨reach_bold n x, reach_le_boldWithin hp0 hp n σ x,
    boldWithin_le_boldValue hp0 (by linarith) n x⟩

/-- **For $1/2 < p < 1$, bold play is not optimal from the fortune $1/2$: staking $1/4$ and then
playing boldly reaches $1$ within $3$ plays with probability $p^2 (1 + 2(1 - p))$, which is larger
than the probability $p$ that bold play ever reaches $1$ from $1/2$.** Let $1/2 < p < 1$ and
$q = 1 - p$, and let $\sigma^\ast$ be the strategy that proposes the stake $1/4$ before the first
play and the stake $1$ afterwards (cut to $[0, \min(y, 1 - y)]$ at the fortune $y$, so that after
the first play it plays boldly). Let $R_n(\sigma, x)$ be the probability that a strategy $\sigma$
reaches the fortune $1$ from $x$ within $n$ plays, each won with probability $p$ independently,
and $Q(x)$ the probability that bold play reaches $1$ from $x$. Then:

1. $R_3(\sigma^\ast, 1/2) = p^2 (1 + 2q)$;
2. $R_3(\sigma^\ast, 1/2) \le R_n(\sigma^\ast, 1/2)$ for every $n \ge 3$;
3. $Q(1/2) = p$;
4. $p < p^2 (1 + 2q)$.

Source: in substance, that bold play is not optimal when $p > 1/2$ is in L. E. Dubins and L. J.
Savage, *How to Gamble If You Must: Inequalities for Stochastic Processes*, McGraw-Hill (1965),
where in a favourable game small stakes reach the goal with a probability arbitrarily close to $1$.
Derived here: this strategy and its probability of reaching $1$ within $3$ plays, with their
proofs. -/
theorem bold_not_optimal {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    reach p 3 (fun l => if l = [] then 1 / 4 else 1) (1 / 2) = p ^ 2 * (1 + 2 * (1 - p)) ∧
    (∀ n, 3 ≤ n → reach p 3 (fun l => if l = [] then 1 / 4 else 1) (1 / 2) ≤
      reach p n (fun l => if l = [] then 1 / 4 else 1) (1 / 2)) ∧
    boldValue p (1 / 2) = p ∧ p < p ^ 2 * (1 + 2 * (1 - p)) := by
  have hp0 : 0 ≤ p := by linarith
  have hσ : ∀ b : Bool, (fun l : List Bool => (fun l => if l = [] then (1 / 4 : ℝ) else 1)
      (b :: l)) = fun _ => 1 := fun b => funext fun l => by simp
  have hstake : stake (fun l => if l = [] then (1 / 4 : ℝ) else 1) (1 / 2) = 1 / 4 := by
    simp only [stake, ↓reduceIte]
    norm_num
  have h3 : reach p 3 (fun l => if l = [] then 1 / 4 else 1) (1 / 2) =
      p ^ 2 * (1 + 2 * (1 - p)) := by
    rw [reach_succ_of_lt 2 _ (by norm_num), hσ, hσ, hstake, reach_bold, reach_bold]
    norm_num [boldWithin]
    ring
  refine ⟨h3, fun n hn => ?_, ?_, ?_⟩
  · induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (reach_le_succ hp0 hp1.le k _ _)
  · obtain ⟨-, -, -, -, h1, hL, -⟩ := boldValue_spec hp0 hp1.le
    rw [hL _ (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, h1 1 le_rfl, mul_one]
  · nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < p) (by linarith : (0 : ℝ) < 2 * p - 1))
      (by linarith : (0 : ℝ) < 1 - p)]

end MathlibExt.Probability.BoldPlay
