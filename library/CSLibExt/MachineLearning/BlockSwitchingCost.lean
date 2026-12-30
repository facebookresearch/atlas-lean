/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BlockExpertRegret
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Block policies with switching costs

A block policy (`blockPolicy m H`) repeats the decision of a full-information expert policy `H`
throughout each block of `m` rounds, so its decision can change only when a new block starts.
When every change of decision costs `c ≥ 0`, its expected loss plus the switching cost over `T`
rounds is at most the best fixed expert's loss plus `m R + (T mod m) + c ⌊(T - 1) / m⌋`, where `R`
bounds the regret of `H` on the block means. If `H` has regret at most `C √K` after `K` rounds on
every loss stream, a block length `m` between `T ^ (1/3)` and `T ^ (1/3) + 1` gives the bound
`(√2 C + c) T ^ (2/3) + T ^ (1/3)` over the best expert.

## Implementation notes

The decision of `blockPolicy m H` at round `t` is the decision of `H` at round `t / m` on the
block means (`rfl`), and `(t + 1) / m = t / m` unless `m` divides `t + 1` (`Nat.succ_div`). So
the rounds `t < T - 1` at which the decision changes are among those with `m ∣ t + 1`, of which
there are `(T - 1) / m` (`Nat.card_multiples`). The loss part is `block_loss_bound`. For the
second theorem, `C ≥ 0` follows from the hypothesis on the all-zero loss stream.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Finset MathlibExt.GameTheory.Regret

variable {X : Type*} [Fintype X] [Nonempty X]

-- The decision of a block policy at round `t` is that of the underlying policy at block `t / m`.
private theorem decision_blockPolicy (m : ℕ) [NeZero m] (H : Policy X)
    (l : ℕ → X → Set.Icc (0 : ℝ) 1) (t : ℕ) :
    decision (blockPolicy m H) l t = decision H (blockMeans m l) (t / m) := rfl

open scoped Classical in
/-- **Block policies with switching costs.** Let $X$ be a nonempty finite set of experts, let
$H$ be a full-information policy, let $m \ge 1$ be a block length, and let losses
$l_t(x) \in [0, 1]$ be given for all rounds $t$ and experts $x$. The block policy plays at round
$t$ the distribution that $H$ plays at round $\lfloor t/m \rfloor$ on the stream of block means.
Let $T$ be a horizon, let $N$ be the number of rounds $t$ with $t + 1 < T$ at which the block
policy's distribution at round $t + 1$ differs from that at round $t$, and let $c \ge 0$.

1. $N \le \lfloor (T - 1)/m \rfloor$.
2. If $H$ has external regret at most $R$ on the first $\lfloor T/m \rfloor$ block means, then the
   expected loss of the block policy over the first $T$ rounds plus $c N$ is at most
   $L^* + mR + (T \bmod m) + c \lfloor (T - 1)/m \rfloor$, where $L^*$ is the smallest total loss
   of a fixed expert over the first $T$ rounds.

Source: derived here, except for item 2 in the case $c = 0$ with $m$ dividing $T$, which is
A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*, *Algorithmic Game
Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter (not read;
unverified). -/
theorem block_switching_loss_bound (m : ℕ) [NeZero m] (H : Policy X)
    (l : ℕ → X → Set.Icc (0 : ℝ) 1) (T : ℕ) (R : ℝ) (bound : externalRegret
      (fun (t : Fin (T / m)) x => (decision H (blockMeans m l) t.val).weights x)
      (fun t x => (blockMeans m l t.val x : ℝ)) ≤ R) {c : ℝ} (hc : 0 ≤ c) :
    #{t ∈ range (T - 1) | decision (blockPolicy m H) l (t + 1) ≠ decision (blockPolicy m H) l t}
        ≤ (T - 1) / m ∧
      expectedLoss (fun (t : Fin T) x => (decision (blockPolicy m H) l t.val).weights x)
          (fun t x => (l t.val x : ℝ)) +
        c * #{t ∈ range (T - 1) |
          decision (blockPolicy m H) l (t + 1) ≠ decision (blockPolicy m H) l t} ≤
        bestLoss l T + m * R + ((T % m : ℕ) : ℝ) + c * ((T - 1) / m : ℕ) := by
  have hcount : #{t ∈ range (T - 1) |
      decision (blockPolicy m H) l (t + 1) ≠ decision (blockPolicy m H) l t} ≤ (T - 1) / m := by
    rw [← Nat.card_multiples (T - 1) m]
    refine card_le_card fun t ht => ?_
    simp only [mem_filter] at ht ⊢
    refine ⟨ht.1, by_contra fun hdvd => ht.2 ?_⟩
    rw [decision_blockPolicy, decision_blockPolicy, Nat.succ_div]
    simp [hdvd]
  refine ⟨hcount, ?_⟩
  have hloss := block_loss_bound m H l T R bound
  have hsw : c * (#{t ∈ range (T - 1) |
      decision (blockPolicy m H) l (t + 1) ≠ decision (blockPolicy m H) l t} : ℝ) ≤
      c * ((T - 1) / m : ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) hc
  linarith

open scoped Classical in
/-- **Block policies with switching costs: the cube-root block length.** Let $X$ be a nonempty
finite set of experts, and let $H$ be a full-information policy and $C$ a real number such that, for
every stream of losses in $[0, 1]$ and every $K$, the external regret of $H$ over the first $K$
rounds is at most $C \sqrt{K}$. Let losses $l_t(x) \in [0, 1]$ be given, let $T$ be a horizon,
let $m$ be a block length with $T^{1/3} \le m \le T^{1/3} + 1$, let $N$ be the number of rounds
$t$ with $t + 1 < T$ at which the block policy's distribution at round $t + 1$ differs from that
at round $t$, and let $c \ge 0$. Then the expected loss of the block policy over the first $T$
rounds plus $c N$ is at most $L^* + (\sqrt{2}\, C + c)\, T^{2/3} + T^{1/3}$, where $L^*$ is the
smallest total loss of a fixed expert over the first $T$ rounds.

Source: derived here. Background: R. Arora, O. Dekel and A. Tewari, *Online Bandit Learning
against an Adaptive Adversary: from Regret to Policy Regret*, Proceedings of the 29th
International Conference on Machine Learning (ICML), 2012 (not read; unverified). -/
theorem block_switching_loss_bound_rpow (H : Policy X) (C : ℝ)
    (hH : ∀ (l' : ℕ → X → Set.Icc (0 : ℝ) 1) (K : ℕ),
      externalRegret (fun (t : Fin K) x => (decision H l' t.val).weights x)
        (fun t x => (l' t.val x : ℝ)) ≤ C * √K)
    (l : ℕ → X → Set.Icc (0 : ℝ) 1) {T : ℕ} (m : ℕ) [NeZero m]
    (hm1 : (T : ℝ) ^ (1 / 3 : ℝ) ≤ m) (hm2 : (m : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) + 1)
    {c : ℝ} (hc : 0 ≤ c) :
    expectedLoss (fun (t : Fin T) x => (decision (blockPolicy m H) l t.val).weights x)
        (fun t x => (l t.val x : ℝ)) +
      c * #{t ∈ range (T - 1) |
        decision (blockPolicy m H) l (t + 1) ≠ decision (blockPolicy m H) l t} ≤
      bestLoss l T + (√2 * C + c) * (T : ℝ) ^ (2 / 3 : ℝ) + (T : ℝ) ^ (1 / 3 : ℝ) := by
  -- With `T = 0` both sides are `0`.
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [expectedLoss, bestLoss, cumulativeLoss]
  -- `C ≥ 0`: the regret on one round of zero losses is `0`.
  have hC : 0 ≤ C := by
    have h := hH (fun _ _ => ⟨0, le_rfl, zero_le_one⟩) 1
    have hcum : (cumulativeLoss fun (_ : Fin 1) (_ : X) => (0 : ℝ)) = fun _ => 0 := by
      funext x; simp [cumulativeLoss]
    simpa [externalRegret, expectedLoss, hcum] using h
  set K := T / m with hK
  have h := (block_switching_loss_bound m H l T (C * √K) (hH (blockMeans m l) K) hc).2
  refine h.trans ?_
  -- Arithmetic with `x = T ^ (1/3)`, so that `x ^ 3 = T` and `T ^ (2/3) = x ^ 2`.
  set x := (T : ℝ) ^ (1 / 3 : ℝ) with hx
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hx1 : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)
  have hx3 : x ^ 3 = T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  have hx2 : (T : ℝ) ^ (2 / 3 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  rw [hx2]
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by linarith) hm1
  -- The regret term: `m √K ≤ √2 x ^ 2`, as `m ^ 2 K ≤ m T ≤ 2 x ^ 4`.
  have hKle : (K : ℝ) * m ≤ T := by
    exact_mod_cast Nat.div_mul_le_self T m
  have hreg : (m : ℝ) * √K ≤ √2 * x ^ 2 := by
    have hsq : ((m : ℝ) * √K) ^ 2 ≤ (√2 * x ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), Real.sq_sqrt (by norm_num)]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  -- The unfinished block: `T mod m ≤ m - 1 ≤ x`.
  have htail : ((T % m : ℕ) : ℝ) ≤ x := by
    have : T % m + 1 ≤ m := Nat.mod_lt T (Nat.pos_of_ne_zero (NeZero.ne m))
    have : ((T % m : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast this
    linarith
  -- The switches: `⌊(T - 1) / m⌋ ≤ T / m ≤ x ^ 2`.
  have hsw : (((T - 1) / m : ℕ) : ℝ) ≤ x ^ 2 := by
    have h1 : (((T - 1) / m : ℕ) : ℝ) * m ≤ T := by
      exact_mod_cast (Nat.div_mul_le_self (T - 1) m).trans (Nat.sub_le T 1)
    have h2 : (T : ℝ) ≤ x ^ 2 * m := by nlinarith
    exact le_of_mul_le_mul_right (h1.trans h2) hm0
  nlinarith [mul_le_mul_of_nonneg_left hreg hC, mul_le_mul_of_nonneg_left hsw hc]

end Cslib.MachineLearning.OnlineExperts
