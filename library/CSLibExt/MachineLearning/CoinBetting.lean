/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Online learning without a step size, by betting on coins

One way to tune online gradient descent uses a bound on the distance to the comparator.
A bettor on coins needs none. In each round `t` the learner chooses `w_t ∈ ℝ`, then sees
`g_t ∈ [-1, 1]` and gains `g_t w_t`; it starts with the wealth `ε > 0`. With
`G_t = ∑_{i<t} g_i` and the potential `Φ_s(x) = exp(x² / (2s)) / √s` (`potential`), it bets
`w_t = ε (Φ_{t+2}(G_t + 1) - Φ_{t+2}(G_t - 1)) / 2` (`bet`), and its wealth before round `t` is
`W_t = ε + ∑_{i<t} g_i w_i` (`wealth`).

* `coinBetting_wealth_ge`: for every sequence of gains in `[-1, 1]`,
  `W_T ≥ ε Φ_{T+1}(G_T)`; in particular the wealth stays positive.
* `coinBetting_regret_le`: for every comparator `u ∈ ℝ`, the regret
  `∑_{t<T} g_t (u - w_t)` is at most `ε + |u| √((T + 1) log(1 + (T + 1)² u² / ε²))`, without
  knowing `u` or `T`; the same bound holds for losses `ℓ_t` such that `-g_t` is a
  subgradient of `ℓ_t` at `w_t`.

The wealth bound is proved by induction. By convexity, for `G = G_t` and `|g| ≤ 1`, `Φ_{t+2}(G + g)
≤ (Φ_{t+2}(G + 1) + Φ_{t+2}(G - 1)) / 2 + g w_t / ε`. With `s = t + 1`, `(Φ_{s+1}(x + 1) +
Φ_{s+1}(x - 1)) / 2 = exp((x² + 1) / (2(s + 1))) cosh(x / (s + 1)) / √(s + 1)` is at most `Φ_s(x)`,
because `cosh z ≤ exp(z² / 2)`, `x²/(2(s+1)) + x²/(2(s+1)²) ≤ x²/(2s)` and `1/(s + 1) ≤ log((s +
1)/s)`. The regret is `u G_T - W_T + ε ≤ ε + u x - ε Φ_S(x)` with `S = T + 1` and `x = G_T`. With
`L = log(1 + S² u² / ε²)` and `r = √(S L)`, the last two terms are at most `|u| r`: trivially when
`|x| ≤ r`, and when `|x| = r + d` with `d > 0` because `exp(x² / (2S)) ≥ exp(L / 2) exp(d² / (2S)) ≥
(S |u| / ε)(1 + d² / (2S))` and `S + d² / 2 - d √S = (√S - d/2)² + d²/4 ≥ 0`.

## References

* F. Orabona and D. Pál, *Coin Betting and Parameter-Free Online Learning*, Advances in Neural
  Information Processing Systems (NeurIPS), 2016 (not read; unverified).
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.CoinBetting

/-! ### The bettor -/

/-- **Potential of the coin bettor.** For real numbers $s$ and $x$, $\Phi_s(x) =
e^{x^2/(2s)}/\sqrt{s}$, read as $0$ when $s \le 0$.

Source: introduced here as notation. -/
noncomputable def potential (s x : ℝ) : ℝ := exp (x ^ 2 / (2 * s)) / √s

/-- **Bet of the coin bettor.** Let $\varepsilon$ be a real number (the initial wealth) and $g_0,
g_1, \dots$ real numbers (the outcomes of the coins, or the negated gradients), let $G_t = \sum_{i <
t} g_i$ and $\Phi_s(x) = e^{x^2/(2s)}/\sqrt{s}$. The bet of round $t$ is $w_t = \varepsilon
\bigl(\Phi_{t+2}(G_t + 1) - \Phi_{t+2}(G_t - 1)\bigr)/2$.

Source: introduced here. -/
noncomputable def bet (ε : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  ε * (potential ((t : ℝ) + 2) (∑ i ∈ range t, g i + 1) -
    potential ((t : ℝ) + 2) (∑ i ∈ range t, g i - 1)) / 2

/-- **Wealth of the coin bettor.** Let $\varepsilon$ be a real number (the initial wealth) and $g_0,
g_1, \dots$ real numbers (the outcomes of the coins, or the negated gradients), let $G_t = \sum_{i <
t} g_i$ and $\Phi_s(x) = e^{x^2/(2s)}/\sqrt{s}$, and let $w_t = \varepsilon
\bigl(\Phi_{t+2}(G_t + 1) - \Phi_{t+2}(G_t - 1)\bigr)/2$ be the bets. The wealth before round $t$ is
$W_t = \varepsilon + \sum_{i < t} g_i w_i$.

Source: the wealth accounting of F. Orabona and D. Pál, *Coin Betting and Parameter-Free Online
Learning*, Advances in Neural Information Processing Systems (NeurIPS), 2016 (not read; unverified),
written for the displayed bets. -/
noncomputable def wealth (ε : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ := ε + ∑ i ∈ range t, g i * bet ε g i

/-! ### The potential -/

-- For `s > 0`, `Φ_s(x) = exp(x² / (2 s) - (log s) / 2)`.
private theorem potential_eq_exp {s : ℝ} (hs : 0 < s) (x : ℝ) :
    potential s x = exp (x ^ 2 / (2 * s) - log s / 2) := by
  rw [potential, exp_sub, sqrt_eq_rpow, rpow_def_of_pos hs]
  congr 2
  ring

-- The potential is positive for `s > 0`.
private theorem potential_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < potential s x := by
  rw [potential_eq_exp hs]; exact exp_pos _

-- Convexity at three points: for `|g| ≤ 1`,
-- `Φ_s(G + g) ≤ (1 + g)/2 Φ_s(G + 1) + (1 - g)/2 Φ_s(G - 1)`.
private theorem potential_le_mix {s : ℝ} (hs : 0 < s) (G : ℝ) {g : ℝ} (hg : |g| ≤ 1) :
    potential s (G + g) ≤
      (1 + g) / 2 * potential s (G + 1) + (1 - g) / 2 * potential s (G - 1) := by
  have hg1 := abs_le.1 hg
  set a := (1 + g) / 2
  set b := (1 - g) / 2
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hb : 0 ≤ b := by simp only [b]; linarith
  have hab : a + b = 1 := by simp only [a, b]; ring
  -- The exponents: `(G + g)² ≤ a (G + 1)² + b (G - 1)²`.
  have hq : (G + g) ^ 2 / (2 * s) - log s / 2 ≤
      a * ((G + 1) ^ 2 / (2 * s) - log s / 2) + b * ((G - 1) ^ 2 / (2 * s) - log s / 2) := by
    have h2 : (G + g) ^ 2 ≤ a * (G + 1) ^ 2 + b * (G - 1) ^ 2 := by
      simp only [a, b]; nlinarith
    have e : a * ((G + 1) ^ 2 / (2 * s) - log s / 2) + b * ((G - 1) ^ 2 / (2 * s) - log s / 2) =
        (a * (G + 1) ^ 2 + b * (G - 1) ^ 2) / (2 * s) - log s / 2 := by
      have : a * (log s / 2) + b * (log s / 2) = log s / 2 := by rw [← add_mul, hab, one_mul]
      field_simp
      linear_combination (2 * s) * this
    rw [e]
    have := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * s)
    linarith
  rw [potential_eq_exp hs, potential_eq_exp hs, potential_eq_exp hs]
  calc exp ((G + g) ^ 2 / (2 * s) - log s / 2)
      ≤ exp (a * ((G + 1) ^ 2 / (2 * s) - log s / 2) +
          b * ((G - 1) ^ 2 / (2 * s) - log s / 2)) := exp_le_exp.2 hq
    _ ≤ a * exp ((G + 1) ^ 2 / (2 * s) - log s / 2) +
          b * exp ((G - 1) ^ 2 / (2 * s) - log s / 2) := by
        have := convexOn_exp.2 (Set.mem_univ ((G + 1) ^ 2 / (2 * s) - log s / 2))
          (Set.mem_univ ((G - 1) ^ 2 / (2 * s) - log s / 2)) ha hb hab
        simpa only [smul_eq_mul] using this

-- The two-point bound: for `s > 0`, `(Φ_{s+1}(x + 1) + Φ_{s+1}(x - 1)) / 2 ≤ Φ_s(x)`.
private theorem potential_avg_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (potential (s + 1) (x + 1) + potential (s + 1) (x - 1)) / 2 ≤ potential s x := by
  have hs1 : 0 < s + 1 := by linarith
  set M := (x ^ 2 + 1) / (2 * (s + 1)) - log (s + 1) / 2
  set z := x / (s + 1)
  have e1 : (x + 1) ^ 2 / (2 * (s + 1)) - log (s + 1) / 2 = M + z := by
    simp only [M, z]; field_simp; ring
  have e2 : (x - 1) ^ 2 / (2 * (s + 1)) - log (s + 1) / 2 = M - z := by
    simp only [M, z]; field_simp; ring
  rw [potential_eq_exp hs1, potential_eq_exp hs1, potential_eq_exp hs, e1, e2, exp_add M z,
    exp_sub M z]
  -- `(e^{M+z} + e^{M-z}) / 2 = e^M cosh z ≤ e^{M + z²/2}`.
  have hcosh : (exp M * exp z + exp M / exp z) / 2 = exp M * cosh z := by
    rw [cosh_eq, exp_neg]; field_simp
  rw [hcosh]
  calc exp M * cosh z ≤ exp M * exp (z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq z) (exp_pos M).le
    _ = exp (M + z ^ 2 / 2) := (exp_add _ _).symm
    _ ≤ exp (x ^ 2 / (2 * s) - log s / 2) := by
        refine exp_le_exp.2 ?_
        -- The quadratic part.
        have hq : x ^ 2 / (2 * (s + 1)) + z ^ 2 / 2 ≤ x ^ 2 / (2 * s) := by
          have key : x ^ 2 / (2 * s) - (x ^ 2 / (2 * (s + 1)) + z ^ 2 / 2) =
              x ^ 2 / (2 * s * (s + 1) ^ 2) := by
            simp only [z]; field_simp; ring
          have : 0 ≤ x ^ 2 / (2 * s * (s + 1) ^ 2) := by positivity
          linarith
        -- The constant part: `1 / (s + 1) ≤ log (s + 1) - log s`.
        have hl : 1 / (s + 1) ≤ log (s + 1) - log s := by
          have h := one_sub_inv_le_log_of_pos (div_pos hs1 hs)
          rw [log_div hs1.ne' hs.ne', inv_div] at h
          have : 1 - s / (s + 1) = 1 / (s + 1) := by field_simp; ring
          linarith
        have hM : M = x ^ 2 / (2 * (s + 1)) + 1 / (2 * (s + 1)) - log (s + 1) / 2 := by
          simp only [M]; ring
        rw [hM]
        have : 1 / (2 * (s + 1)) = (1 / (s + 1)) / 2 := by rw [div_div, mul_comm]
        linarith

-- The comparison with the potential: for `S, ε > 0`,
-- `u x - ε Φ_S(x) ≤ |u| √(S log(1 + S² u² / ε²))`.
private theorem mul_sub_potential_le {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε) (u x : ℝ) :
    u * x - ε * potential S x ≤ |u| * √(S * log (1 + S ^ 2 * u ^ 2 / ε ^ 2)) := by
  set L := log (1 + S ^ 2 * u ^ 2 / ε ^ 2)
  have hc0 : 0 ≤ S ^ 2 * u ^ 2 / ε ^ 2 := by positivity
  have hL : 0 ≤ L := log_nonneg (by linarith)
  set r := √(S * L)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hr2 : r ^ 2 = S * L := sq_sqrt (mul_nonneg hS.le hL)
  have hP : 0 < potential S x := potential_pos hS x
  have hux : u * x ≤ |u| * |x| := by rw [← abs_mul]; exact le_abs_self _
  rcases le_or_gt |x| r with hx | hx
  · -- Near the origin the potential only helps.
    have h1 := mul_le_mul_of_nonneg_left hx (abs_nonneg u)
    have h2 := mul_pos hε hP
    linarith
  · -- Far from the origin the potential dominates.
    set d := |x| - r
    have hd : 0 < d := by simp only [d]; linarith
    have hxd : |x| = r + d := by simp only [d]; ring
    have hq : 0 < √S := sqrt_pos.2 hS
    have hq2 : √S ^ 2 = S := sq_sqrt hS.le
    -- `exp(L / 2) ≥ S |u| / ε`, because `exp(L / 2)² = 1 + S² u² / ε²`.
    have hexpL : S * |u| / ε ≤ exp (L / 2) := by
      have h1 : exp (L / 2) ^ 2 = 1 + S ^ 2 * u ^ 2 / ε ^ 2 := by
        rw [sq, ← exp_add, add_halves, exp_log (by linarith)]
      have h2 : (S * |u| / ε) ^ 2 = S ^ 2 * u ^ 2 / ε ^ 2 := by
        rw [div_pow, mul_pow, sq_abs]
      have h3 : 0 ≤ S * |u| / ε := by positivity
      by_contra h
      push Not at h
      have h4 := exp_pos (L / 2)
      nlinarith
    -- `x² ≥ S L + d²`.
    have hx2 : S * L + d ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x, hxd, ← hr2]
      nlinarith
    have hE : S * |u| / ε * (1 + d ^ 2 / (2 * S)) ≤ exp (x ^ 2 / (2 * S)) := by
      calc S * |u| / ε * (1 + d ^ 2 / (2 * S)) ≤ exp (L / 2) * exp (d ^ 2 / (2 * S)) :=
            mul_le_mul hexpL (by linarith [add_one_le_exp (d ^ 2 / (2 * S))]) (by positivity)
              (exp_pos _).le
        _ = exp (L / 2 + d ^ 2 / (2 * S)) := (exp_add _ _).symm
        _ ≤ exp (x ^ 2 / (2 * S)) := by
            refine exp_le_exp.2 ?_
            have e : L / 2 + d ^ 2 / (2 * S) = (S * L + d ^ 2) / (2 * S) := by
              field_simp
            rw [e]
            exact div_le_div_of_nonneg_right hx2 (by positivity)
    have hεE : |u| * (S + d ^ 2 / 2) ≤ ε * exp (x ^ 2 / (2 * S)) := by
      have h1 := mul_le_mul_of_nonneg_left hE hε.le
      have e : ε * (S * |u| / ε * (1 + d ^ 2 / (2 * S))) = |u| * (S + d ^ 2 / 2) := by
        field_simp
      linarith
    -- `d √S ≤ S + d² / 2`, since the difference is `(√S - d/2)² + d²/4`.
    have hdq : d * √S ≤ S + d ^ 2 / 2 := by nlinarith [sq_nonneg (√S - d / 2)]
    have hΦ : |u| * d ≤ ε * potential S x := by
      simp only [potential]
      rw [mul_div_assoc', le_div_iff₀ hq]
      calc |u| * d * √S = |u| * (d * √S) := by ring
        _ ≤ |u| * (S + d ^ 2 / 2) := mul_le_mul_of_nonneg_left hdq (abs_nonneg u)
        _ ≤ ε * exp (x ^ 2 / (2 * S)) := hεE
    have e : |u| * |x| = |u| * r + |u| * d := by rw [hxd]; ring
    linarith

/-! ### The theorems -/

/-- **For an initial wealth $\varepsilon \ge 0$ and outcomes in $[-1, 1]$, the wealth of the coin
bettor after $T$ rounds is at least $\varepsilon e^{G_T^2/(2(T + 1))}/\sqrt{T + 1}$, where $G_T$ is
the sum of the outcomes.** Let $\varepsilon \ge 0$ be the initial wealth, $T$ a number of rounds,
and $g_0, g_1, \dots$ real numbers with $|g_t| \le 1$ for $t < T$ (the outcomes of the coins, or the
negated gradients). Let $G_t = \sum_{i<t} g_i$ and $\Phi_s(x) = e^{x^2/(2s)}/\sqrt{s}$. In round $t$
the bettor bets $w_t = \varepsilon \bigl(\Phi_{t+2}(G_t + 1) - \Phi_{t+2}(G_t - 1)\bigr)/2$ and
gains $g_t w_t$, so that its wealth before round $T$ is $W_T = \varepsilon + \sum_{t<T} g_t w_t$.
Then:

1. $W_T \ge \varepsilon \Phi_{T+1}(G_T) = \varepsilon e^{G_T^2/(2(T + 1))}/\sqrt{T + 1}$;
2. if $\varepsilon > 0$, then $W_T > 0$.

Source: the method of bounding wealth below by a potential of the cumulative outcomes is from F.
Orabona and D. Pál, *Coin Betting and Parameter-Free Online Learning*, Advances in Neural
Information Processing Systems (NeurIPS), 2016 (not read; unverified). Derived here: the bound for
the displayed half-difference bets. -/
theorem coinBetting_wealth_ge {ε : ℝ} (hε : 0 ≤ ε) {g : ℕ → ℝ} (T : ℕ)
    (hg : ∀ t < T, |g t| ≤ 1) :
    ε * potential ((T : ℝ) + 1) (∑ t ∈ range T, g t) ≤ wealth ε g T ∧
    (0 < ε → 0 < wealth ε g T) := by
  have hmain : ε * potential ((T : ℝ) + 1) (∑ t ∈ range T, g t) ≤ wealth ε g T := by
    induction T with
    | zero => simp [potential, wealth]
    | succ T ih =>
      have ih := ih fun t ht ↦ hg t (Nat.lt_succ_of_lt ht)
      set G := ∑ t ∈ range T, g t
      have hs : (0 : ℝ) < (T : ℝ) + 1 := by positivity
      have hmix := potential_le_mix (by positivity : (0 : ℝ) < (T : ℝ) + 2) G
        (hg T T.lt_succ_self)
      have havg := potential_avg_le hs G
      rw [show (T : ℝ) + 1 + 1 = (T : ℝ) + 2 by ring] at havg
      have hW : wealth ε g (T + 1) = wealth ε g T + g T * bet ε g T := by
        simp only [wealth, sum_range_succ]; ring
      have hb : g T * bet ε g T = ε * (g T * (potential ((T : ℝ) + 2) (G + 1) -
          potential ((T : ℝ) + 2) (G - 1)) / 2) := by
        simp only [bet, G]; ring
      rw [hW, sum_range_succ, show ((T + 1 : ℕ) : ℝ) + 1 = (T : ℝ) + 2 by push_cast; ring]
      calc ε * potential ((T : ℝ) + 2) (G + g T)
          ≤ ε * ((1 + g T) / 2 * potential ((T : ℝ) + 2) (G + 1) +
              (1 - g T) / 2 * potential ((T : ℝ) + 2) (G - 1)) :=
            mul_le_mul_of_nonneg_left hmix hε
        _ = ε * ((potential ((T : ℝ) + 2) (G + 1) + potential ((T : ℝ) + 2) (G - 1)) / 2) +
              g T * bet ε g T := by rw [hb]; ring
        _ ≤ ε * potential ((T : ℝ) + 1) G + g T * bet ε g T := by
            have := mul_le_mul_of_nonneg_left havg hε
            linarith
        _ ≤ wealth ε g T + g T * bet ε g T := by linarith
  refine ⟨hmain, fun hε0 ↦ ?_⟩
  have := mul_pos hε0 (potential_pos (by positivity : (0 : ℝ) < (T : ℝ) + 1) (∑ t ∈ range T, g t))
  linarith

/-- **For an initial wealth $\varepsilon > 0$ and outcomes in $[-1, 1]$, the coin bettor has regret
at most $\varepsilon + |u| \sqrt{(T + 1) \log(1 + (T + 1)^2 u^2/\varepsilon^2)}$ after $T$ rounds
against every comparator $u$, without a step size.** Let $\varepsilon > 0$ be the initial wealth,
$T$ a number of rounds, and $g_0, g_1, \dots$ real numbers with $|g_t| \le 1$ for $t < T$. Let
$G_t = \sum_{i<t} g_i$, $\Phi_s(x) = e^{x^2/(2s)}/\sqrt{s}$, and let $w_t = \varepsilon
\bigl(\Phi_{t+2}(G_t + 1) - \Phi_{t+2}(G_t - 1)\bigr)/2$ be the bets, which do not depend on $T$.
Let $u$ be a real comparator and $B = \varepsilon + |u| \sqrt{(T + 1) \log\bigl(1 + (T + 1)^2
u^2/\varepsilon^2\bigr)}$.

1. $\sum_{t<T} g_t (u - w_t) \le B$.
2. If $\ell_0, \ell_1, \dots$ are real functions such that, for every $t < T$, $-g_t$ is a
   subgradient of $\ell_t$ at the point $w_t$: $\ell_t(y) \ge \ell_t(w_t) - g_t (y - w_t)$ for every
   $y$, then $\sum_{t<T} \bigl(\ell_t(w_t) - \ell_t(u)\bigr) \le B$.

Source: derived here. Regret bounds of this form, for a coin bettor with the potential of Krichevsky
and Trofimov, are known: F. Orabona and D. Pál, *Coin Betting and Parameter-Free Online Learning*,
Advances in Neural Information Processing Systems (NeurIPS), 2016 (not read; unverified). -/
theorem coinBetting_regret_le {ε : ℝ} (hε : 0 < ε) {g : ℕ → ℝ} (T : ℕ)
    (hg : ∀ t < T, |g t| ≤ 1) (u : ℝ) :
    ∑ t ∈ range T, g t * (u - bet ε g t) ≤
        ε + |u| * √(((T : ℝ) + 1) * log (1 + ((T : ℝ) + 1) ^ 2 * u ^ 2 / ε ^ 2)) ∧
    ∀ ℓ : ℕ → ℝ → ℝ, (∀ t < T, ∀ y, ℓ t (bet ε g t) - g t * (y - bet ε g t) ≤ ℓ t y) →
      ∑ t ∈ range T, (ℓ t (bet ε g t) - ℓ t u) ≤
        ε + |u| * √(((T : ℝ) + 1) * log (1 + ((T : ℝ) + 1) ^ 2 * u ^ 2 / ε ^ 2)) := by
  have hW := (coinBetting_wealth_ge hε.le T hg).1
  have hreg : ∑ t ∈ range T, g t * (u - bet ε g t) ≤
      ε + |u| * √(((T : ℝ) + 1) * log (1 + ((T : ℝ) + 1) ^ 2 * u ^ 2 / ε ^ 2)) := by
    have e : ∑ t ∈ range T, g t * (u - bet ε g t) =
        u * (∑ t ∈ range T, g t) - (wealth ε g T - ε) := by
      simp only [wealth, mul_sub, sum_sub_distrib, ← sum_mul]; ring
    rw [e]
    have := mul_sub_potential_le (by positivity : (0 : ℝ) < (T : ℝ) + 1) hε u
      (∑ t ∈ range T, g t)
    linarith
  refine ⟨hreg, fun ℓ hℓ ↦ (sum_le_sum fun t ht ↦ ?_).trans hreg⟩
  have := hℓ t (mem_range.1 ht) u
  linarith

end Cslib.MachineLearning.CoinBetting
