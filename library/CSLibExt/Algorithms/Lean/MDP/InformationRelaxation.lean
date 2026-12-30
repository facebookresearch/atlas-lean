/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information relaxations and dual bounds

A finite-horizon decision problem is driven by independent noise: at step `t < N` the noise
`ω t` has law `q t` on a finite set `W`, and from state `x` the action `a` earns `r t x a` and
leads to `f t x a (ω t)`; the final state earns `g`. The optimal values solve
`V N = g` and `V t x = max_a (r t x a + ∑ w, q t w * V (t + 1) (f t x a w))`.

A decision maker who sees the whole noise path `ω` in advance can do better. Penalize her, for
any functions `U (t + 1)` on the states, by `U (t + 1) y - ∑ w, q t w * U (t + 1) (f t x a w)`
when the next state is `y`. The penalty averages to zero over the current noise for each fixed
state and action, not necessarily for the maximizing anticipative choice. Her penalized value along
the path solves `J N x ω = g x` and
`J t x ω = max_a (r t x a - penalty + J (t + 1) (f t x a (ω t)) ω)`.

* `informationRelaxation_duality`: `V 0 x ≤ E[J 0 x ω]` for every choice of `U` (weak duality),
  and `J 0 x ω = V 0 x` along every path when `U = V` (strong duality, path by path).
* `informationRelaxation_le_add`: if `U t - V t` varies by at most `s t` over the states for
  `1 ≤ t ≤ N`, then `J 0 x ω ≤ V 0 x + ∑_{t=1}^{N} s t` along every path, so
  `V 0 x ≤ E[J 0 x ω] ≤ V 0 x + ∑_{t=1}^{N} s t`.

Paths are maps `Fin N → W`, and `E[F] = ∑ ω, (∏ i, q i (ω i)) * F ω` is the expectation over
independent noises. The values `V` and `J` are taken as hypotheses through their recursions,
which determine them.

## Implementation notes

Weak duality is proved by induction on the horizon: splitting the path into its first noise and
the rest (`Fin.cons`) gives a problem of horizon `N` for each value of the first noise. The two
pathwise statements are backward inductions along a fixed path.

## References

* D. B. Brown, J. E. Smith and P. Sun, *Information relaxations and duality in stochastic
  dynamic programs*, Operations Research 58(4), 785–801, 2010.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A W : Type*} [Fintype A] [Nonempty A] [Fintype W]

-- The weights of the paths sum to `1`.
private theorem sum_prod_weights {N : ℕ} {q : ℕ → W → ℝ} (hq1 : ∀ t < N, ∑ w, q t w = 1) :
    ∑ ω : Fin N → W, ∏ i : Fin N, q i (ω i) = 1 := by
  classical
  rw [← Fintype.prod_sum (fun (i : Fin N) (w : W) => q i w)]
  exact Finset.prod_eq_one fun i _ => hq1 i i.isLt

-- A sum over the paths of length `N + 1` splits into the first noise and the rest.
private theorem sum_paths_succ {N : ℕ} (F : (Fin (N + 1) → W) → ℝ) :
    ∑ ω, F ω = ∑ w, ∑ ω' : Fin N → W, F (Fin.cons w ω') := by
  rw [← (Fin.consEquiv fun _ => W).sum_comp, Fintype.sum_prod_type]
  rfl

-- Weak duality, by induction on the horizon.
private theorem le_expect_relaxed {g : S → ℝ} : ∀ (N : ℕ) (f : ℕ → S → A → W → S)
    (r : ℕ → S → A → ℝ) (q : ℕ → W → ℝ) (U V : ℕ → S → ℝ) (J : ℕ → S → (Fin N → W) → ℝ),
    (∀ t < N, ∀ w, 0 ≤ q t w) → (∀ t < N, ∑ w, q t w = 1) → (∀ x, V N x = g x) →
    (∀ t < N, ∀ x, V t x = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a + ∑ w, q t w * V (t + 1) (f t x a w)) →
    (∀ x ω, J N x ω = g x) →
    (∀ t (ht : t < N) x ω, J t x ω = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a - (U (t + 1) (f t x a (ω ⟨t, ht⟩)) - ∑ w, q t w * U (t + 1) (f t x a w)) +
        J (t + 1) (f t x a (ω ⟨t, ht⟩)) ω) →
    ∀ x, V 0 x ≤ ∑ ω : Fin N → W, (∏ i : Fin N, q i (ω i)) * J 0 x ω := by
  intro N
  induction N with
  | zero =>
    intro f r q U V J _ _ hVN _ hJN _ x
    simp [hVN, hJN]
  | succ N ih =>
    intro f r q U V J hq0 hq1 hVN hV hJN hJ x
    rw [hV 0 (Nat.succ_pos N) x]
    refine Finset.sup'_le _ _ fun a _ => ?_
    -- The problem after the first step, for each value `w` of the first noise.
    have hshift : ∀ w, V 1 (f 0 x a w) ≤ ∑ ω' : Fin N → W,
        (∏ i : Fin N, q (i + 1) (ω' i)) * J 1 (f 0 x a w) (Fin.cons w ω') := fun w =>
      ih (fun t => f (t + 1)) (fun t => r (t + 1)) (fun t => q (t + 1)) (fun t => U (t + 1))
        (fun t => V (t + 1)) (fun t y ω' => J (t + 1) y (Fin.cons w ω'))
        (fun t ht => hq0 (t + 1) (by omega)) (fun t ht => hq1 (t + 1) (by omega)) (fun y => hVN y)
        (fun t ht y => hV (t + 1) (by omega) y) (fun y ω' => hJN y _)
        (fun t ht y ω' => by
          have e : (Fin.cons w ω' : Fin (N + 1) → W) ⟨t + 1, by omega⟩ = ω' ⟨t, ht⟩ := by
            rw [show (⟨t + 1, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨t, ht⟩ from rfl,
              Fin.cons_succ]
          rw [hJ (t + 1) (by omega) y (Fin.cons w ω'), e]) (f 0 x a w)
    have hq10 := hq1 0 (Nat.succ_pos N)
    have hwt := sum_prod_weights (N := N) (q := fun t => q (t + 1)) fun t ht =>
      hq1 (t + 1) (by omega)
    have hpen : ∑ w, q 0 w * (U 1 (f 0 x a w) - ∑ w', q 0 w' * U 1 (f 0 x a w')) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq10, one_mul, sub_self]
    have hstep : ∀ w, r 0 x a - (U 1 (f 0 x a w) - ∑ w', q 0 w' * U 1 (f 0 x a w')) +
        V 1 (f 0 x a w) ≤ ∑ ω' : Fin N → W,
          (∏ i : Fin N, q (i + 1) (ω' i)) * J 0 x (Fin.cons w ω') := fun w => by
      have hJ0 : ∀ ω' : Fin N → W, r 0 x a - (U 1 (f 0 x a w) -
          ∑ w', q 0 w' * U 1 (f 0 x a w')) + J 1 (f 0 x a w) (Fin.cons w ω') ≤
            J 0 x (Fin.cons w ω') := fun ω' => by
        rw [hJ 0 (Nat.succ_pos N) x (Fin.cons w ω')]
        exact Finset.le_sup' (fun a => r 0 x a - (U 1 (f 0 x a w) -
          ∑ w', q 0 w' * U 1 (f 0 x a w')) + J 1 (f 0 x a w) (Fin.cons w ω')) (Finset.mem_univ a)
      calc _ ≤ (r 0 x a - (U 1 (f 0 x a w) - ∑ w', q 0 w' * U 1 (f 0 x a w'))) *
              ∑ ω' : Fin N → W, ∏ i : Fin N, q (i + 1) (ω' i) +
            ∑ ω' : Fin N → W, (∏ i : Fin N, q (i + 1) (ω' i)) *
              J 1 (f 0 x a w) (Fin.cons w ω') := by
            rw [hwt, mul_one]
            linarith [hshift w]
        _ = ∑ ω' : Fin N → W, (∏ i : Fin N, q (i + 1) (ω' i)) *
              (r 0 x a - (U 1 (f 0 x a w) - ∑ w', q 0 w' * U 1 (f 0 x a w')) +
                J 1 (f 0 x a w) (Fin.cons w ω')) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ω' _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hJ0 ω')
              (Finset.prod_nonneg fun i _ => hq0 _ (by have := i.isLt; omega) _)
    calc r 0 x a + ∑ w, q 0 w * V (0 + 1) (f 0 x a w)
        = ∑ w, q 0 w * (r 0 x a - (U 1 (f 0 x a w) - ∑ w', q 0 w' * U 1 (f 0 x a w')) +
            V 1 (f 0 x a w)) := by
          have e : ∑ w, q 0 w * (r 0 x a - (U 1 (f 0 x a w) - ∑ w', q 0 w' * U 1 (f 0 x a w')) +
              V 1 (f 0 x a w)) = r 0 x a * ∑ w, q 0 w -
                ∑ w, q 0 w * (U 1 (f 0 x a w) - ∑ w', q 0 w' * U 1 (f 0 x a w')) +
                  ∑ w, q 0 w * V 1 (f 0 x a w) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun w _ => by ring
          rw [e, hpen, hq10]
          ring
      _ ≤ ∑ w, q 0 w * ∑ ω' : Fin N → W,
            (∏ i : Fin N, q (i + 1) (ω' i)) * J 0 x (Fin.cons w ω') :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hstep w) (hq0 0 (Nat.succ_pos N) w)
      _ = ∑ ω : Fin (N + 1) → W, (∏ i : Fin (N + 1), q i (ω i)) * J 0 x ω := by
          rw [sum_paths_succ]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω' _ => ?_
          rw [Fin.prod_univ_succ]
          simp [mul_assoc]

/-- **Information relaxation with perfect information.** Let $S$ be a set of states, $A$ a
nonempty finite set of actions and $W$ a finite set of noise values, and fix a horizon $N$. At
each step $t < N$ the noise $\omega_t$ has the law $q_t$ on $W$ ($q_t(w) \ge 0$ and
$\sum_w q_t(w) = 1$), independently over the steps; from the state $x$ the action $a$ earns
$r_t(x, a)$ and leads to the state $f_t(x, a, \omega_t)$, and the final state $x$ earns $g(x)$.
Let $V$ be the optimal values: $V_N = g$ and, for $t < N$,
$$V_t(x) = \max_a \Big(r_t(x, a) + \sum_w q_t(w) V_{t+1}(f_t(x, a, w))\Big).$$
Let $U_1, \dots, U_N$ be any real functions on the states. For a noise path
$\omega = (\omega_0, \dots, \omega_{N-1})$, let $J_N(x, \omega) = g(x)$ and, for $t < N$,
$$J_t(x, \omega) = \max_a \Big(r_t(x, a) - \Big(U_{t+1}(y_a) - \sum_w q_t(w) U_{t+1}(f_t(x, a, w))
  \Big) + J_{t+1}(y_a, \omega)\Big), \qquad y_a = f_t(x, a, \omega_t):$$
the value along the path of a decision maker who knows the whole path in advance, with a penalty.
The penalty averages to zero over the current noise $\omega_t$ for each fixed state and action, not
necessarily for the maximizing anticipative choice. Let
$\mathbb E[F] = \sum_\omega \prod_{t < N} q_t(\omega_t) F(\omega)$, the sum over all paths. Then:

1. $V_0(x) \le \mathbb E[J_0(x, \cdot)]$ for every state $x$;
2. if $U_t = V_t$ for $1 \le t \le N$, then $J_0(x, \omega) = V_0(x)$ for every state $x$ and
   every path $\omega$.

Source: item 1 is the weak duality of D. B. Brown, J. E. Smith and P. Sun, *Information
relaxations and duality in stochastic dynamic programs*, Operations Research 58(4), 785–801,
2010 (Lemma 2.1, in the form (5) for the perfect information relaxation), with the penalties of
their Proposition 2.2 generated by $U$. Item 2 is the ideal penalty of their Theorem 2.3 and the
induction that precedes it, for the perfect information relaxation. They treat general
finite-horizon problems with a filtration; here the dynamics are driven by independent noise
with finitely many values. -/
theorem informationRelaxation_duality {N : ℕ} {f : ℕ → S → A → W → S} {r : ℕ → S → A → ℝ}
    {g : S → ℝ} {q : ℕ → W → ℝ} (hq0 : ∀ t < N, ∀ w, 0 ≤ q t w)
    (hq1 : ∀ t < N, ∑ w, q t w = 1)
    {V : ℕ → S → ℝ} (hVN : ∀ x, V N x = g x)
    (hV : ∀ t < N, ∀ x, V t x = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a + ∑ w, q t w * V (t + 1) (f t x a w))
    {U : ℕ → S → ℝ} {J : ℕ → S → (Fin N → W) → ℝ} (hJN : ∀ x ω, J N x ω = g x)
    (hJ : ∀ t (ht : t < N) x ω, J t x ω = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a - (U (t + 1) (f t x a (ω ⟨t, ht⟩)) - ∑ w, q t w * U (t + 1) (f t x a w)) +
        J (t + 1) (f t x a (ω ⟨t, ht⟩)) ω) :
    (∀ x, V 0 x ≤ ∑ ω : Fin N → W, (∏ i : Fin N, q i (ω i)) * J 0 x ω) ∧
    ((∀ t < N, U (t + 1) = V (t + 1)) → ∀ x ω, J 0 x ω = V 0 x) := by
  refine ⟨le_expect_relaxed N f r q U V J hq0 hq1 hVN hV hJN hJ, fun hU x ω => ?_⟩
  have key : ∀ k t, t + k = N → ∀ x, J t x ω = V t x := by
    intro k
    induction k with
    | zero =>
      intro t ht x
      obtain rfl : t = N := by omega
      rw [hJN, hVN]
    | succ k ih =>
      intro t htk x
      have ht : t < N := by omega
      rw [hJ t ht x ω, hV t ht x]
      refine Finset.sup'_congr _ rfl fun a _ => ?_
      rw [ih (t + 1) (by omega), hU t ht]
      ring
  exact key N 0 (zero_add N) x

/-- **Information relaxation with approximate values.** Let $S$ be a set of states, $A$ a
nonempty finite set of actions and $W$ a finite set of noise values, and fix a horizon $N$. At
each step $t < N$ the noise $\omega_t$ has the law $q_t$ on $W$ ($q_t(w) \ge 0$ and
$\sum_w q_t(w) = 1$), independently over the steps; from the state $x$ the action $a$ earns
$r_t(x, a)$ and leads to the state $f_t(x, a, \omega_t)$, and the final state $x$ earns $g(x)$.
Let $V$ be the optimal values: $V_N = g$ and, for $t < N$,
$$V_t(x) = \max_a \Big(r_t(x, a) + \sum_w q_t(w) V_{t+1}(f_t(x, a, w))\Big).$$
Let $U_1, \dots, U_N$ be real functions on the states, approximations of $V_1, \dots, V_N$, and
let $s_1, \dots, s_N$ be real numbers with $|(U_t - V_t)(x) - (U_t - V_t)(y)| \le s_t$ for all
states $x$, $y$ and $1 \le t \le N$. For a noise path $\omega = (\omega_0, \dots,
\omega_{N-1})$, let $J_N(x, \omega) = g(x)$ and, for $t < N$,
$$J_t(x, \omega) = \max_a \Big(r_t(x, a) - \Big(U_{t+1}(y_a) - \sum_w q_t(w) U_{t+1}(f_t(x, a, w))
  \Big) + J_{t+1}(y_a, \omega)\Big), \qquad y_a = f_t(x, a, \omega_t),$$
and let $\mathbb E[F] = \sum_\omega \prod_{t < N} q_t(\omega_t) F(\omega)$, the sum over all
paths. Then $J_0(x, \omega) \le V_0(x) + \sum_{t=1}^{N} s_t$ for every state $x$ and every
path $\omega$, and
$$V_0(x) \le \mathbb E[J_0(x, \cdot)] \le V_0(x) + \sum_{t=1}^{N} s_t.$$

Source: the bound in expectation follows from Proposition 2.3(ii) of D. B. Brown, J. E. Smith and
P. Sun, *Information relaxations and duality in stochastic dynamic programs*, Operations
Research 58(4), 785–801, 2010, applied to their ideal penalty, as they remark on p. 790; the
bound along every path is derived here. -/
theorem informationRelaxation_le_add {N : ℕ} {f : ℕ → S → A → W → S} {r : ℕ → S → A → ℝ}
    {g : S → ℝ} {q : ℕ → W → ℝ} (hq0 : ∀ t < N, ∀ w, 0 ≤ q t w)
    (hq1 : ∀ t < N, ∑ w, q t w = 1)
    {V : ℕ → S → ℝ} (hVN : ∀ x, V N x = g x)
    (hV : ∀ t < N, ∀ x, V t x = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a + ∑ w, q t w * V (t + 1) (f t x a w))
    {U : ℕ → S → ℝ} {J : ℕ → S → (Fin N → W) → ℝ} (hJN : ∀ x ω, J N x ω = g x)
    (hJ : ∀ t (ht : t < N) x ω, J t x ω = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a - (U (t + 1) (f t x a (ω ⟨t, ht⟩)) - ∑ w, q t w * U (t + 1) (f t x a w)) +
        J (t + 1) (f t x a (ω ⟨t, ht⟩)) ω)
    {s : ℕ → ℝ}
    (hs : ∀ t < N, ∀ x y, |(U (t + 1) x - V (t + 1) x) - (U (t + 1) y - V (t + 1) y)| ≤ s (t + 1)) :
    (∀ x ω, J 0 x ω ≤ V 0 x + ∑ t ∈ Finset.range N, s (t + 1)) ∧
    ∀ x, V 0 x ≤ ∑ ω : Fin N → W, (∏ i : Fin N, q i (ω i)) * J 0 x ω ∧
      ∑ ω : Fin N → W, (∏ i : Fin N, q i (ω i)) * J 0 x ω ≤
        V 0 x + ∑ t ∈ Finset.range N, s (t + 1) := by
  -- The pathwise bound, by backward induction along a fixed path.
  have key : ∀ ω : Fin N → W, ∀ k t, t + k = N → ∀ x,
      J t x ω ≤ V t x + ∑ u ∈ Finset.Ico t N, s (u + 1) := by
    intro ω k
    induction k with
    | zero =>
      intro t ht x
      obtain rfl : t = N := by omega
      simp [hJN, hVN]
    | succ k ih =>
      intro t htk x
      have ht : t < N := by omega
      rw [hJ t ht x ω, Finset.sum_eq_sum_Ico_succ_bot ht]
      refine Finset.sup'_le _ _ fun a _ => ?_
      set y := f t x a (ω ⟨t, ht⟩)
      have hy := ih (t + 1) (by omega) y
      -- The penalty difference is at most the variation `s (t + 1)` of `U (t + 1) - V (t + 1)`.
      have h2 : V (t + 1) y - U (t + 1) y + ∑ w, q t w * U (t + 1) (f t x a w) ≤
          ∑ w, q t w * V (t + 1) (f t x a w) + s (t + 1) := by
        have hsum : ∑ w, q t w * ((U (t + 1) (f t x a w) - V (t + 1) (f t x a w)) -
            (U (t + 1) y - V (t + 1) y)) ≤ ∑ w, q t w * s (t + 1) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (abs_le.1 (hs t ht (f t x a w) y)).2 (hq0 t ht w)
        rw [← Finset.sum_mul, hq1 t ht, one_mul] at hsum
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1 t ht, one_mul] at hsum
        linarith
      have h3 : r t x a + ∑ w, q t w * V (t + 1) (f t x a w) ≤ V t x := by
        rw [hV t ht x]
        exact Finset.le_sup' (fun a => r t x a + ∑ w, q t w * V (t + 1) (f t x a w))
          (Finset.mem_univ a)
      linarith
  have hpath : ∀ x ω, J 0 x ω ≤ V 0 x + ∑ t ∈ Finset.range N, s (t + 1) := fun x ω => by
    rw [Finset.range_eq_Ico]
    exact key ω N 0 (zero_add N) x
  refine ⟨hpath, fun x => ⟨(informationRelaxation_duality hq0 hq1 hVN hV hJN hJ).1 x, ?_⟩⟩
  calc ∑ ω : Fin N → W, (∏ i : Fin N, q i (ω i)) * J 0 x ω
      ≤ ∑ ω : Fin N → W, (∏ i : Fin N, q i (ω i)) *
          (V 0 x + ∑ t ∈ Finset.range N, s (t + 1)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpath x ω)
          (Finset.prod_nonneg fun i _ => hq0 _ i.isLt _)
    _ = _ := by rw [← Finset.sum_mul, sum_prod_weights hq1, one_mul]

end Cslib.Algorithms.Lean.MarkovDecision
