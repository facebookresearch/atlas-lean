/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A patient buyer against a learning seller

A seller offers a price to the same buyer in each of $T$ rounds and sees only whether she buys.
Against an honest buyer, who buys exactly when the price is at most her value, each answer tells the
seller on which side of the price her value lies. What if the buyer knows the seller's rule and
refuses on purpose, to get lower prices later? For $v > 0$ and $0 \le w \le v$, every deterministic
seller loses at least $Tw(v - w)/v$ against every best response of the buyer of value $v$ or against
the honest buyer of value $w$. For $0 < w < v$ the bound is a constant fraction of $T$; for $w = 0$
or $w = v$ it is $0$.

**Setting.** A seller maps each round $t$ and the answers of the $t$ earlier rounds, each accepted
or refused, to a real price $p_t$. The buyer of value $v$ knows the seller's rule and the number $T$
of rounds, does not discount the future, and chooses, among all $2^T$ sequences of answers, one that
maximizes her total utility, the sum of $v - p_t$ over the rounds where she accepts. The honest
buyer of value $w$ accepts exactly when the price is at most $w$. The revenue of the seller is the
sum of the accepted prices, and its regret against a buyer of value $u$ is $Tu$ minus its revenue:
what it loses against selling at $u$ in every round.

* `Seller`: a deterministic seller.
* `utility`, `revenue`: the utility of a buyer of value $v$ and the revenue of the seller for a
  sequence of answers.
* `honest`: the answers of the honest buyer of value $w$.
* `honest_spec`: the honest buyer accepts in round $t$ exactly when the price of that round is at
  most $w$.
* `le_max_regret`: for $v > 0$ and $0 \le w \le v$, every deterministic seller has regret at least
  $Tw(v - w)/v$ against every best response of the buyer of value $v$ or against the honest buyer of
  value $w$.
* `schedule_regrets`: the seller that charges $w$ for $N \le T$ rounds and then $v - \varepsilon$,
  with $0 < \varepsilon < v - w$, has regret exactly $N(v - w) + (T - N)\varepsilon$ against every
  best response of the buyer of value $v$ and exactly $(T - N)w$ against the honest buyer.
* `schedule_near_bound`: for $v > 0$, $w \ge 0$ and $0 < \varepsilon < v - w$, if $N = wT/v$ is an
  integer, the honest regret is $Tw(v - w)/v$ and the other is at most $Tw(v - w)/v + T\varepsilon$;
  with $N = \lceil wT/v \rceil$ the honest regret is at most $Tw(v - w)/v$ and the other at most
  $Tw(v - w)/v + (v - w) + T\varepsilon$.

**Reading.** For $v = 1$ and $w = 1/2$, every deterministic seller loses at least $T/4$ against one
of the two buyers, so no seller keeps both regrets small compared with $T$. A schedule of
prices that does not listen to the answers at all comes close to the bound.

## References

* K. Amin, A. Rostamizadeh and U. Syed, *Learning prices for repeated auctions with strategic
  buyers*, Advances in Neural Information Processing Systems 26 (NeurIPS 2013).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.StrategicBuyer

/-- **Deterministic seller.** A map that sends each round $t \ge 0$ and each list of the answers of
the $t$ earlier rounds, each accepted (true) or refused (false), to the real price offered in round
$t$.

Source: in substance the seller of K. Amin, A. Rostamizadeh and U. Syed, *Learning prices for
repeated auctions with strategic buyers*, Advances in Neural Information Processing Systems 26
(NeurIPS 2013), who offers a price in each round after the earlier answers; written here as a map.
-/
abbrev Seller := (t : ℕ) → (Fin t → Bool) → ℝ

/-- **Total utility of a buyer.** For a seller $A$, a real number $v$ and answers
$h_0, \dots, h_{T-1}$, the sum of $v - p_t$ over the rounds $t$ with $h_t$ accepted, where $p_t$ is
the price that $A$ offers in round $t$ after the answers $h_0, \dots, h_{t-1}$.

Source: introduced here as notation. -/
noncomputable def utility (A : Seller) (v : ℝ) {T : ℕ} (h : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, if h t then v - A t (fun j => h (Fin.castLE t.isLt.le j)) else 0

/-- **Revenue of a seller.** For a seller $A$ and answers $h_0, \dots, h_{T-1}$, the sum of the
prices $p_t$ over the rounds $t$ with $h_t$ accepted, where $p_t$ is the price that $A$ offers in
round $t$ after the answers $h_0, \dots, h_{t-1}$.

Source: introduced here as notation. -/
noncomputable def revenue (A : Seller) {T : ℕ} (h : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, if h t then A t (fun j => h (Fin.castLE t.isLt.le j)) else 0

/-- **Answers of an honest buyer.** For a seller $A$, a real number $w$ and $T \ge 0$, the answers
in $T$ rounds of a buyer who accepts in each round exactly when the price that $A$ offers, after her
earlier answers, is at most $w$.

Source: introduced here as notation. -/
noncomputable def honest (A : Seller) (w : ℝ) : (T : ℕ) → Fin T → Bool
  | 0 => Fin.elim0
  | T + 1 => Fin.snoc (honest A w T) (decide (A T (honest A w T) ≤ w))

-- The price of round `t` when the answers are `h`.
private def offer (A : Seller) {T : ℕ} (h : Fin T → Bool) (t : Fin T) : ℝ :=
  A t fun j => h (Fin.castLE t.isLt.le j)

private theorem utility_def (A : Seller) (v : ℝ) {T : ℕ} (h : Fin T → Bool) :
    utility A v h = ∑ t, if h t then v - offer A h t else 0 := rfl

private theorem revenue_def (A : Seller) {T : ℕ} (h : Fin T → Bool) :
    revenue A h = ∑ t, if h t then offer A h t else 0 := rfl

-- The first `t` answers of the honest buyer are its answers over `t` rounds.
private theorem honest_castLE (A : Seller) (w : ℝ) :
    ∀ (T t : ℕ) (ht : t ≤ T), (fun j : Fin t => honest A w T (Fin.castLE ht j)) = honest A w t := by
  intro T
  induction T with
  | zero =>
    intro t ht
    obtain rfl : t = 0 := by omega
    funext j
    exact j.elim0
  | succ T ih =>
    intro t ht
    rcases Nat.lt_or_ge t (T + 1) with h | h
    · rw [← ih t (by omega)]
      funext j
      simp only [honest]
      have : (Fin.castLE ht j : Fin (T + 1)) = Fin.castSucc (Fin.castLE (by omega) j) := rfl
      rw [this, Fin.snoc_castSucc]
    · obtain rfl : t = T + 1 := by omega
      rfl

-- The price of round `t` against the honest buyer.
private theorem offer_honest (A : Seller) (w : ℝ) (T : ℕ) (t : Fin T) :
    offer A (honest A w T) t = A t (honest A w t) := by
  simp only [offer]
  rw [honest_castLE A w T t t.isLt.le]

/-- **The honest buyer accepts in a round exactly when its price is at most her value.** For a
seller $A$, a real number $w$, $T \ge 0$ and a round $t < T$, the honest buyer of value $w$ accepts
in round $t$ if and only if the price that $A$ offers in round $t$, after her answers in the rounds
before $t$, is at most $w$.

Source: derived here. -/
theorem honest_spec (A : Seller) (w : ℝ) (T : ℕ) (t : Fin T) :
    honest A w T t = decide (A t (fun j => honest A w T (Fin.castLE t.isLt.le j)) ≤ w) := by
  change honest A w T t = decide (offer A (honest A w T) t ≤ w)
  rw [offer_honest]
  have h := congrFun (honest_castLE A w T (t + 1) t.isLt) (Fin.last t)
  have e : (Fin.castLE t.isLt (Fin.last (t : ℕ)) : Fin T) = t := by ext; simp
  rw [e] at h
  rw [h]
  simp [honest]

/-! ### The lower bound -/

-- The number of acceptances.
private noncomputable def accepts {T : ℕ} (h : Fin T → Bool) : ℝ := ∑ t, if h t then 1 else 0

private theorem accepts_le {T : ℕ} (h : Fin T → Bool) : accepts h ≤ T := by
  calc accepts h ≤ ∑ _t : Fin T, (1 : ℝ) :=
        sum_le_sum fun t _ => by split_ifs <;> norm_num
    _ = T := by simp

private theorem utility_add_revenue (A : Seller) (v : ℝ) {T : ℕ} (h : Fin T → Bool) :
    utility A v h + revenue A h = v * accepts h := by
  simp only [utility_def, revenue_def, accepts, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

private theorem revenue_honest_le (A : Seller) (w : ℝ) (T : ℕ) :
    revenue A (honest A w T) ≤ w * accepts (honest A w T) := by
  simp only [revenue_def, accepts, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hs : honest A w T t = decide (offer A (honest A w T) t ≤ w) := honest_spec A w T t
  split_ifs with hc
  · rw [hc] at hs
    have := of_decide_eq_true hs.symm
    linarith
  · simp

/-- **For $v > 0$ and $0 \le w \le v$, every deterministic seller loses at least $Tw(v - w)/v$ in
$T$ rounds against a best-responding buyer of value $v$ or against the honest buyer of value $w$.**
Let $A$ be a deterministic seller, $T \ge 0$, $v > 0$ and $0 \le w \le v$. Let $h$ be a sequence of
$T$ answers that maximizes, among all $2^T$ sequences, the sum of $v - p_t$ over the accepted
rounds, where $p_t$ is the price that $A$ offers in round $t$ after the answers of the rounds before
$t$. Let $g$ be the answers of the buyer who accepts exactly when the price is at most $w$, and let
$R(h)$ and $R(g)$ be the sums of the accepted prices. Then
$$\max\bigl(Tv - R(h),\ Tw - R(g)\bigr) \ge \frac{Tw(v - w)}{v}.$$

Source: in substance K. Amin, A. Rostamizadeh and U. Syed, *Learning prices for repeated auctions
with strategic buyers*, Advances in Neural Information Processing Systems 26 (NeurIPS 2013), for the
impossibility of a small regret against a buyer who does not discount the future. Derived here: the
bound $Tw(v - w)/v$ and its proof. -/
theorem le_max_regret (A : Seller) (T : ℕ) {v w : ℝ} (hv : 0 < v) (hw : 0 ≤ w) (hwv : w ≤ v)
    (h : Fin T → Bool) (hbest : ∀ h' : Fin T → Bool, utility A v h' ≤ utility A v h) :
    T * w * (v - w) / v ≤ max (T * v - revenue A h) (T * w - revenue A (honest A w T)) := by
  set g := honest A w T
  set a := T * v - revenue A h
  set b := T * w - revenue A g
  have hN := accepts_le g
  have hNh := accepts_le h
  have hN0 : 0 ≤ accepts g := sum_nonneg fun t _ => by split_ifs <;> norm_num
  have hrg := revenue_honest_le A w T
  have hug := utility_add_revenue A v g
  have huh := utility_add_revenue A v h
  have hb := hbest g
  -- the strategic buyer gains at least what mimicking the honest buyer gives
  have ha : accepts g * (v - w) ≤ a := by
    have : v * accepts h ≤ v * T := mul_le_mul_of_nonneg_left hNh hv.le
    simp only [a]
    nlinarith
  have hb' : w * (T - accepts g) ≤ b := by
    simp only [b, g] at *
    nlinarith
  have hvw : 0 ≤ v - w := by linarith
  have k1 := mul_le_mul_of_nonneg_left (le_max_left a b) hw
  have k2 := mul_le_mul_of_nonneg_left (le_max_right a b) hvw
  have k3 := mul_le_mul_of_nonneg_left ha hw
  have k4 := mul_le_mul_of_nonneg_left hb' hvw
  rw [div_le_iff₀ hv]
  nlinarith


/-! ### Schedules that approach the bound -/

-- A sum over the rounds of a schedule that switches after `N` rounds.
private theorem sum_switch {T N : ℕ} (hN : N ≤ T) (a b : ℝ) :
    ∑ t : Fin T, (if (t : ℕ) < N then a else b) = N * a + (T - N) * b := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < N then a else b), sum_ite]
  have h1 : (range T).filter (fun t => t < N) = range N := by
    ext t; simp only [mem_filter, mem_range]; omega
  have h2 : ((range T).filter (fun t => ¬ t < N)).card = T - N := by
    have := card_filter_add_card_filter_not (s := range T) (fun t => t < N)
    rw [h1, card_range, card_range] at this
    omega
  rw [h1, sum_const, sum_const, card_range, h2, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hN]

/-- **For $N \le T$ and $0 < \varepsilon < v - w$, the seller that charges $w$ in the first $N$
rounds and $v - \varepsilon$ afterwards loses exactly $N(v - w) + (T - N)\varepsilon$ against every
best-responding buyer of value $v$ and exactly $(T - N)w$ against the honest buyer of value $w$.**
Let $N \le T$ be natural numbers and $v, w, \varepsilon$ real numbers with
$0 < \varepsilon < v - w$. The seller charges $w$ in the rounds $0, \dots, N - 1$ and
$v - \varepsilon$ in the rounds $N, \dots, T - 1$, whatever the answers. For every sequence $h$ of
$T$ answers that maximizes the sum of $v - p_t$ over the accepted rounds among all $2^T$ sequences,
the regret $Tv$ minus the sum of the accepted prices is $N(v - w) + (T - N)\varepsilon$; for the
buyer who accepts exactly when the price is at most $w$, the regret $Tw$ minus the sum of the
accepted prices is $(T - N)w$.

Source: derived here. -/
theorem schedule_regrets {T N : ℕ} (hN : N ≤ T) {v w ε : ℝ} (hε : 0 < ε) (hεw : ε < v - w) :
    let A : Seller := fun t _ => if t < N then w else v - ε
    (∀ h : Fin T → Bool, (∀ h' : Fin T → Bool, utility A v h' ≤ utility A v h) →
        T * v - revenue A h = N * (v - w) + (T - N) * ε) ∧
      T * w - revenue A (honest A w T) = (T - N) * w := by
  intro A
  have hoff : ∀ (h : Fin T → Bool) (t : Fin T),
      offer A h t = if (t : ℕ) < N then w else v - ε := fun h t => rfl
  have hpos : ∀ t : Fin T, 0 < v - (if (t : ℕ) < N then w else v - ε) := fun t => by
    split_ifs <;> linarith
  refine ⟨fun h hbest => ?_, ?_⟩
  · -- every best response accepts in every round
    have hall : ∀ t, h t = true := by
      have hle : ∀ t ∈ (univ : Finset (Fin T)),
          (if h t then v - offer A h t else 0) ≤ v - offer A (fun _ => true) t := by
        intro t _
        rw [hoff, hoff]
        split_ifs <;> linarith [hpos t]
      have hge := hbest (fun _ => true)
      have heq := (sum_eq_sum_iff_of_le hle).1 (le_antisymm (sum_le_sum hle) (by
        simpa [utility_def] using hge))
      intro t
      by_contra hc
      have := heq t (mem_univ t)
      simp only [Bool.not_eq_true] at hc
      rw [hc] at this
      simp only [hoff, Bool.false_eq_true, ↓reduceIte] at this
      linarith [hpos t]
    have hrev : revenue A h = N * w + (T - N) * (v - ε) := by
      simp only [revenue_def, hall, ↓reduceIte, hoff]
      exact sum_switch hN w (v - ε)
    rw [hrev]
    ring
  · have hacc : ∀ t, honest A w T t = decide ((t : ℕ) < N) := by
      intro t
      rw [show honest A w T t = decide (offer A (honest A w T) t ≤ w) from honest_spec A w T t,
        hoff]
      by_cases ht : (t : ℕ) < N
      · simp [ht]
      · have : ¬ (v - ε ≤ w) := by linarith
        simp [ht, this]
    have hrev : revenue A (honest A w T) = N * w + (T - N) * 0 := by
      rw [← sum_switch hN w 0]
      simp only [revenue_def, hacc, hoff]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : (t : ℕ) < N <;> simp [ht]
    rw [hrev]
    ring

/-- **For $v > 0$, $w \ge 0$ and $0 < \varepsilon < v - w$, charging $w$ for the first $\lceil wT/v
\rceil$ of $T$ rounds and $v - \varepsilon$ afterwards gives regret at most $Tw(v - w)/v + (v - w) +
T\varepsilon$ against every best response of the buyer of value $v$ and against the honest buyer of
value $w$, and at most $Tw(v - w)/v + T\varepsilon$ when $wT/v$ is an integer.** Let $T \ge 0$ and
$v, w, \varepsilon$ be real numbers with $v > 0$, $w \ge 0$ and $0 < \varepsilon < v - w$. For a
natural number $N$, the seller charges $w$ in the rounds $0, \dots, N - 1$ and $v - \varepsilon$
afterwards, whatever the answers. The regret against a buyer of value $u$ is $Tu$ minus the sum of
the accepted prices; the buyer of value $v$ chooses a sequence of answers that maximizes the sum of
$v - p_t$ over the accepted rounds among all $2^T$ sequences, and the honest buyer of value $w$
accepts exactly when the price is at most $w$.

1. If $Nv = wT$, the regret against every best response of the buyer of value $v$ is at most
   $Tw(v - w)/v + T\varepsilon$, and the regret against the honest buyer is $Tw(v - w)/v$.
2. If $N = \lceil wT/v \rceil$, the least natural number at least $wT/v$, the regret against every
   best response of the buyer of value $v$ is at most $Tw(v - w)/v + (v - w) + T\varepsilon$, and
   the regret against the honest buyer is at most $Tw(v - w)/v$.

Source: derived here. -/
theorem schedule_near_bound (T : ℕ) {v w ε : ℝ} (hv : 0 < v) (hw : 0 ≤ w) (hε : 0 < ε)
    (hεw : ε < v - w) :
    (∀ N : ℕ, (N : ℝ) * v = w * T →
      let A : Seller := fun t _ => if t < N then w else v - ε
      (∀ h : Fin T → Bool, (∀ h' : Fin T → Bool, utility A v h' ≤ utility A v h) →
          T * v - revenue A h ≤ T * w * (v - w) / v + T * ε) ∧
        T * w - revenue A (honest A w T) = T * w * (v - w) / v) ∧
    (let N := ⌈w * T / v⌉₊
     let A : Seller := fun t _ => if t < N then w else v - ε
     (∀ h : Fin T → Bool, (∀ h' : Fin T → Bool, utility A v h' ≤ utility A v h) →
         T * v - revenue A h ≤ T * w * (v - w) / v + (v - w) + T * ε) ∧
       T * w - revenue A (honest A w T) ≤ T * w * (v - w) / v) := by
  have hvw : w < v := by linarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hfrac : w * T / v ≤ T := by
    rw [div_le_iff₀ hv]
    nlinarith
  refine ⟨fun N hNv => ?_, ?_⟩
  · have hNe : (N : ℝ) = w * T / v := by
      rw [eq_div_iff hv.ne']
      exact hNv
    have hNT : N ≤ T := by
      have : (N : ℝ) ≤ T := hNe ▸ hfrac
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := schedule_regrets hNT (v := v) (w := w) hε hεw
    refine ⟨fun h hbest => ?_, ?_⟩
    · rw [h1 h hbest, hNe]
      have : (T - w * T / v) * ε ≤ T * ε := by
        have : 0 ≤ w * T / v := by positivity
        nlinarith
      have e : w * T / v * (v - w) = T * w * (v - w) / v := by ring
      linarith
    · rw [h2, hNe]
      field_simp
  · intro N A
    have hNT : N ≤ T := by
      apply Nat.ceil_le.2
      exact hfrac
    have hN1 : (N : ℝ) < w * T / v + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN2 : w * T / v ≤ N := Nat.le_ceil _
    obtain ⟨h1, h2⟩ := schedule_regrets hNT (v := v) (w := w) hε hεw
    refine ⟨fun h hbest => ?_, ?_⟩
    · rw [h1 h hbest]
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have a1 : (N : ℝ) * (v - w) ≤ (w * T / v + 1) * (v - w) :=
        mul_le_mul_of_nonneg_right hN1.le (by linarith)
      have a2 : ((T : ℝ) - N) * ε ≤ T * ε := by nlinarith
      have e : (w * T / v + 1) * (v - w) = T * w * (v - w) / v + (v - w) := by
        field_simp
      linarith
    · rw [h2]
      have a1 : ((T : ℝ) - N) * w ≤ (T - w * T / v) * w :=
        mul_le_mul_of_nonneg_right (by linarith) hw
      have e : ((T : ℝ) - w * T / v) * w = T * w * (v - w) / v := by
        field_simp
      linarith

end Cslib.MachineLearning.StrategicBuyer
