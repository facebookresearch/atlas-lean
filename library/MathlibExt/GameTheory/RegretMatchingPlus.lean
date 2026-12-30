/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.UnconditionalRegretMatching
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Regret matching+

A decision maker chooses among the actions of a finite set `A` in rounds `t = 0, 1, …`; after it
plays, the payoff vector `u t : A → ℝ` of the round is revealed (higher is better). *Regret
matching+* keeps a vector `Q t` of clipped cumulative regrets (`rmPlus`), starting from `0`. In
round `t` it plays regret matching's mixed action for `Q t`, `UnconditionalRegretMatching.urm`:
action `b` with probability `max (Q t b) 0 / ∑ c, max (Q t c) 0`, or the uniform distribution when
no coordinate of `Q t` is positive. For a nonempty action set this is a mixed action; for an empty
action set it is the empty function, of total mass `0`. With `r t b = u t b - ∑ c, p t c * u t c`
the regret of action `b` in that round, it updates `Q (t + 1) b = max (Q t b + r t b) 0`. So
regret matching+ is regret matching's play rule applied to the clipped accumulator, where regret
matching applies it to the cumulative (or average) regret itself. As `Q t` is nonnegative, the
played vector is `Q t` normalized, or uniform when `Q t = 0`.

`rmPlus_regret_le`: for payoffs in `[0, Δ]`, the cumulative regret against every action `a` is at
most `Q T a`, which is at most the Euclidean norm of `Q T`, which is at most
`√(∑ t < T, ∑ b, r t b ^ 2)`, which is at most `Δ √(|A| T)`.

## Implementation notes

The proof is the potential argument with the squared Euclidean norm of `Q t`. Regret matching
meets Blackwell's condition with equality
(`UnconditionalRegretMatching.inner_posPart_mixedPayoff_urm`), so the regret vector is orthogonal
to the positive part of `Q t`, which is `Q t` itself; clipping at `0` does not increase a square,
so `‖Q (t + 1)‖² ≤ ‖Q t‖² + ‖r t‖²`. The bound on each regret
uses that the played vector is a probability vector (`UnconditionalRegretMatching.urm_nonneg`,
`UnconditionalRegretMatching.sum_urm`).

## References

* O. Tammelin, N. Burch, M. Johanson and M. Bowling, *Solving Heads-Up Limit Texas Hold'em*,
  Proceedings of the 24th International Joint Conference on Artificial Intelligence (IJCAI),
  2015 (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.RegretMatchingPlus

open Finset UnconditionalRegretMatching

variable {A : Type*} [Fintype A]

/-- **Regret matching+.** Let $A$ be a finite set of $N$ actions and $u_0, u_1, \dots$ payoff
vectors in $\mathbb{R}^A$, a higher payoff being better. Regret matching+ keeps a vector $Q_t$ of
clipped cumulative regrets, starting from $Q_0 = 0$. In round $t$ it plays regret matching's mixed
action for $Q_t$: action $b$ with probability
$p_t(b) = \max(Q_t(b), 0) / \sum_{c \in A} \max(Q_t(c), 0)$, or the uniform distribution on $A$
when no coordinate of $Q_t$ is positive. For a nonempty action set $p_t$ is a mixed action; for an
empty action set it is the empty function, of total mass $0$. The regret of action $a$ in round $t$
is $r_t(a) = u_t(a) - \sum_{b \in A} p_t(b)\, u_t(b)$, its payoff minus the expected payoff of the
played mixed action, and the update is $Q_{t+1}(a) = \max(Q_t(a) + r_t(a), 0)$.

Source: introduced here. Background: O. Tammelin, N. Burch, M. Johanson and M. Bowling, *Solving
Heads-Up Limit Texas Hold'em*, Proceedings of the 24th International Joint Conference on
Artificial Intelligence (IJCAI), 2015 (not read; unverified). -/
noncomputable def rmPlus (u : ℕ → A → ℝ) : ℕ → A → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun a =>
      max (rmPlus u t a + (u t a - ∑ b, urm (WithLp.toLp 2 (rmPlus u t)) b * u t b)) 0

private theorem rmPlus_succ (u : ℕ → A → ℝ) (t : ℕ) (a : A) :
    rmPlus u (t + 1) a =
      max (rmPlus u t a + (u t a - ∑ b, urm (WithLp.toLp 2 (rmPlus u t)) b * u t b)) 0 := rfl

private theorem rmPlus_nonneg (u : ℕ → A → ℝ) : ∀ t a, 0 ≤ rmPlus u t a
  | 0, _ => le_rfl
  | t + 1, a => by rw [rmPlus_succ]; exact le_max_right _ _

-- The regrets of regret matching's play for a nonnegative vector `Q` are orthogonal to `Q`: the
-- Blackwell condition `inner_posPart_mixedPayoff_urm`, with costs `-v` and one opponent action.
private theorem sum_mul_regret_eq_zero {Q : A → ℝ} (hQ : ∀ a, 0 ≤ Q a) (v : A → ℝ) :
    ∑ a, Q a * (v a - ∑ b, urm (WithLp.toLp 2 Q) b * v b) = 0 := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp
  have h := inner_posPart_mixedPayoff_urm (B := Unit) (fun a _ => -v a) (WithLp.toLp 2 Q) ()
  simp only [PiLp.inner_apply, UnconditionalRegretMatching.posPart, RCLike.inner_apply,
    conj_trivial, mixedPayoff_regretVector_apply, sum_urm, one_mul, max_eq_left (hQ _)] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by simp only [mul_neg, Finset.sum_neg_distrib]; ring

-- One round: the squared norm grows by at most the squared norm of the regret vector.
private theorem sum_sq_rmPlus_succ_le (u : ℕ → A → ℝ) (t : ℕ) :
    ∑ b, rmPlus u (t + 1) b ^ 2 ≤
      ∑ b, rmPlus u t b ^ 2 +
        ∑ b, (u t b - ∑ c, urm (WithLp.toLp 2 (rmPlus u t)) c * u t c) ^ 2 := by
  set Q := rmPlus u t
  set r : A → ℝ := fun b => u t b - ∑ c, urm (WithLp.toLp 2 Q) c * u t c with hr
  have hclip : ∀ b, rmPlus u (t + 1) b ^ 2 ≤ (Q b + r b) ^ 2 := fun b => by
    rw [rmPlus_succ]
    rcases le_total 0 (Q b + r b) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h]; nlinarith [sq_nonneg (Q b + r b)]
  have horth : ∑ b, Q b * r b = 0 := sum_mul_regret_eq_zero (rmPlus_nonneg u t) (u t)
  calc ∑ b, rmPlus u (t + 1) b ^ 2 ≤ ∑ b, (Q b + r b) ^ 2 := Finset.sum_le_sum fun b _ => hclip b
    _ = ∑ b, Q b ^ 2 + 2 * ∑ b, Q b * r b + ∑ b, r b ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b, Q b ^ 2 + ∑ b, r b ^ 2 := by rw [horth]; ring

/-- **Regret bound of regret matching+.** Let $A$ be a finite set of $N$ actions, let
$\Delta \in \mathbb{R}$, and let $u_0, u_1, \dots$ be payoff vectors with
$0 \le u_t(b) \le \Delta$ for every round $t$ and action $b$. Run regret matching+ on them:
$Q_0 = 0$; in round $t$ play $p_t(b) = \max(Q_t(b), 0) / \sum_{c \in A} \max(Q_t(c), 0)$, or the
uniform distribution on $A$ when no coordinate of $Q_t$ is positive; let
$r_t(b) = u_t(b) - \sum_{c \in A} p_t(c)\, u_t(c)$ be the regret of action $b$ in round $t$; and set
$Q_{t+1}(b) = \max(Q_t(b) + r_t(b), 0)$. Then for every number $T$ of rounds and every action $a$:

1. the cumulative regret $\sum_{t < T} r_t(a)$ is at most $Q_T(a)$;
2. $Q_T(a)$ is at most the Euclidean norm $\left(\sum_{b \in A} Q_T(b)^2\right)^{1/2}$;
3. this norm is at most $\left(\sum_{t < T} \sum_{b \in A} r_t(b)^2\right)^{1/2}$;
4. this last quantity is at most $\Delta \sqrt{N T}$;
5. the cumulative regret $\sum_{t < T} r_t(a)$ is at most $\Delta \sqrt{N T}$.

Source: derived here. Background: O. Tammelin, N. Burch, M. Johanson and M. Bowling, *Solving
Heads-Up Limit Texas Hold'em*, Proceedings of the 24th International Joint Conference on
Artificial Intelligence (IJCAI), 2015 (not read; unverified). -/
theorem rmPlus_regret_le (u : ℕ → A → ℝ) {Δ : ℝ} (hu : ∀ t b, 0 ≤ u t b ∧ u t b ≤ Δ) (T : ℕ)
    (a : A) :
    let r : ℕ → A → ℝ := fun t b => u t b - ∑ c, urm (WithLp.toLp 2 (rmPlus u t)) c * u t c
    ∑ t ∈ range T, r t a ≤ rmPlus u T a ∧
      rmPlus u T a ≤ √(∑ b, rmPlus u T b ^ 2) ∧
      √(∑ b, rmPlus u T b ^ 2) ≤ √(∑ t ∈ range T, ∑ b, r t b ^ 2) ∧
      √(∑ t ∈ range T, ∑ b, r t b ^ 2) ≤ Δ * √(Fintype.card A * T) ∧
      ∑ t ∈ range T, r t a ≤ Δ * √(Fintype.card A * T) := by
  intro r
  have hpr : ∀ t b, r t b = u t b - ∑ c, urm (WithLp.toLp 2 (rmPlus u t)) c * u t c :=
    fun _ _ => rfl
  -- Item 1: each round adds at least the round's regret.
  have h1 : ∀ T, ∑ t ∈ range T, r t a ≤ rmPlus u T a := by
    intro T
    induction T with
    | zero => simp [rmPlus]
    | succ T ih =>
        rw [Finset.sum_range_succ, rmPlus_succ, ← hpr]
        linarith [le_max_left (rmPlus u T a + r T a) 0]
  -- Item 2: a coordinate is at most the norm.
  have h2 : rmPlus u T a ≤ √(∑ b, rmPlus u T b ^ 2) := by
    calc rmPlus u T a ≤ |rmPlus u T a| := le_abs_self _
      _ = √(rmPlus u T a ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(∑ b, rmPlus u T b ^ 2) := Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun b _ => sq_nonneg (rmPlus u T b)) (Finset.mem_univ a))
  -- Item 3: the squared norm telescopes.
  have hsq : ∀ T, ∑ b, rmPlus u T b ^ 2 ≤ ∑ t ∈ range T, ∑ b, r t b ^ 2 := by
    intro T
    induction T with
    | zero => simp [rmPlus]
    | succ T ih =>
        rw [Finset.sum_range_succ]
        have h := sum_sq_rmPlus_succ_le u T
        simp only [← hpr] at h
        linarith
  have h3 := Real.sqrt_le_sqrt (hsq T)
  -- Item 4: each regret lies in `[-Δ, Δ]`, the played vector being a probability vector.
  have h4 : √(∑ t ∈ range T, ∑ b, r t b ^ 2) ≤ Δ * √(Fintype.card A * T) := by
    have : Nonempty A := ⟨a⟩
    have hΔ : 0 ≤ Δ := (hu 0 a).1.trans (hu 0 a).2
    have hr : ∀ t b, r t b ^ 2 ≤ Δ ^ 2 := by
      intro t b
      have hp0 := urm_nonneg (WithLp.toLp 2 (rmPlus u t))
      have hp1 := sum_urm (A := A) (WithLp.toLp 2 (rmPlus u t))
      have hm0 : 0 ≤ ∑ c, urm (WithLp.toLp 2 (rmPlus u t)) c * u t c :=
        Finset.sum_nonneg fun c _ => mul_nonneg (hp0 c) (hu t c).1
      have hm1 : ∑ c, urm (WithLp.toLp 2 (rmPlus u t)) c * u t c ≤ Δ := by
        calc ∑ c, urm (WithLp.toLp 2 (rmPlus u t)) c * u t c ≤
              ∑ c, urm (WithLp.toLp 2 (rmPlus u t)) c * Δ :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hu t c).2 (hp0 c)
          _ = Δ := by rw [← Finset.sum_mul, hp1, one_mul]
      have hb := hu t b
      rw [hpr]
      nlinarith
    have hsum : ∑ t ∈ range T, ∑ b, r t b ^ 2 ≤ Δ ^ 2 * (Fintype.card A * T) := by
      calc ∑ t ∈ range T, ∑ b, r t b ^ 2 ≤ ∑ _t ∈ range T, ∑ _b : A, Δ ^ 2 :=
            Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun b _ => hr t b
        _ = Δ ^ 2 * (Fintype.card A * T) := by
            simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul]
            ring
    calc √(∑ t ∈ range T, ∑ b, r t b ^ 2) ≤ √(Δ ^ 2 * (Fintype.card A * T)) :=
          Real.sqrt_le_sqrt hsum
      _ = Δ * √(Fintype.card A * T) := by
          rw [Real.sqrt_mul (sq_nonneg Δ), Real.sqrt_sq hΔ]
  exact ⟨h1 T, h2, h3, h4, (h1 T).trans (h2.trans (h3.trans h4))⟩

end MathlibExt.GameTheory.RegretMatchingPlus
