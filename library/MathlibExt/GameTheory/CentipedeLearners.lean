/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.GameTheory.Centipede
import MathlibExt.GameTheory.EmpiricalDeviations
import Mathlib.Tactic

/-!
# Learners in the centipede game

Two players alternate at the nodes $1, \dots, K$ of a centipede: the first player moves at the odd
nodes and the second at the even nodes. At node $t$ the player who moves may take, which ends the
game with $t + 1$ for that player and $t - 1$ for the other, or pass; if both pass at every node,
each gets $K$. A plan of a player says at which of its nodes it takes for the first time, or that
it passes at all of them. How long can players who avoid regret keep the game going?

* `Plan`, `takeNode`, `stopNode`, `payoff`: the plans of a player, the node at which a plan takes,
  the node at which the game stops, and the payoffs.
* `stopNode_eq_one_of_isCorrelatedEq`: for $K \ge 1$, every correlated equilibrium stops at node
  $1$ with probability one, and its mean welfare is $2$.
* `sum_end_le`: for $K \ge 1$, a coarse correlated $\varepsilon$-equilibrium reaches the end with
  probability at most $(1 + \varepsilon)/2$.
* `sum_welfare_le`: for $K \ge 2$, a coarse correlated $\varepsilon$-equilibrium has mean welfare
  at most $2K - 2 + 4\varepsilon$.
* `isCoarseCorrelatedEq_half_end`: for $K \ge 3$, both bounds are attained with $\varepsilon = 0$
  by the law that gives probability $1/2$ to the pair of plans in which each player takes at its
  node among $K - 2$ and $K - 1$, and $1/2$ to the pair in which both players pass at every node;
  the two rounds of these pairs have no positive regret.
* `learners`: over $T \ge 1$ rounds of play whose regrets against fixed plans are at most
  $\varepsilon T$, the same bounds for the fraction of rounds that reach the end, for $K \ge 1$, and
  for the average welfare, for $K \ge 2$; and for $K \ge 1$ node $1$ in every round when no
  conditional regret is positive.

**Reading.** For $K \ge 3$, a coarse correlated equilibrium can reach the end of the centipede with
probability $1/2$ and mean welfare $2K - 2$, the largest possible values, and two rounds without
positive regret against fixed plans can reach it once. For $K \ge 1$, a correlated equilibrium, and
play without positive conditional regret, stop at node $1$, with welfare $2$. Nothing is stated
about correlated $\varepsilon$-equilibria with $\varepsilon > 0$.

## References

* R. W. Rosenthal, *Games of perfect information, predatory pricing and the chain-store paradox*,
  Journal of Economic Theory 25 (1981).
* T. Roughgarden, CS364A *Algorithmic Game Theory*, Lecture 17, Stanford (2013), Proposition 3.1.
* S. Hart and A. Mas-Colell, *A simple adaptive procedure leading to correlated equilibrium*,
  Econometrica 68 (2000), Section 3.
-/

@[expose] public section

open Finset
open MathlibExt.GameTheory.NoRegretDynamics (IsDistribution IsCoarseCorrelatedEq empirical regret
  sum_empirical_mul isCoarseCorrelatedEq_empirical)
open MathlibExt.GameTheory.CorrelatedEquilibrium (IsCorrelatedEq switchGain condRegret
  isCorrelatedEq_empirical_iff)

namespace MathlibExt.GameTheory.CentipedeLearners

/-- **Plans of a player in the centipede with $K$ nodes.** The first player moves at the odd nodes
and the second player at the even nodes among $1, \dots, K$; let $n$ be the number of nodes of the
player, $\lceil K/2 \rceil$ for the first and $\lfloor K/2 \rfloor$ for the second. A plan is a
number $k \in \{0, 1, \dots, n\}$: for $k < n$ the player passes at its first $k$ nodes and takes
at the next one, and for $k = n$ it passes at all its nodes.

Source: introduced here as notation. -/
abbrev Plan (K : ℕ) (j : Bool) : Type := Fin ((K + 1 - j.toNat) / 2 + 1)

/-- **Node at which a plan takes.** Plan $k$ of the first player takes at node $2k + 1$ and plan
$k$ of the second player at node $2k + 2$. When this node is after $K$, the plan passes at every
node of the player.

Source: introduced here as notation. -/
def takeNode (K : ℕ) (j : Bool) (k : Plan K j) : ℕ := 2 * (k : ℕ) + 1 + j.toNat

/-- **Node at which the centipede stops.** For a plan of each player, the game stops at the
smaller of the two nodes at which the plans take; a value after $K$ means that both players pass
at every node $1, \dots, K$.

Source: introduced here as notation. -/
def stopNode (K : ℕ) (s : ∀ j, Plan K j) : ℕ :=
  min (takeNode K false (s false)) (takeNode K true (s true))

/-- **Payoffs of the centipede with $K$ nodes.** If the game stops at a node $t \le K$, the
player who moves there, the first player for odd $t$ and the second for even $t$, takes and gets
$t + 1$, and the other player gets $t - 1$. If both players pass at every node, each gets $K$.

Source: in substance the game of take or pass of R. W. Rosenthal, *Games of perfect information,
predatory pricing and the chain-store paradox*, Journal of Economic Theory 25 (1981); written here
with the payoffs $t + 1$ and $t - 1$ at node $t$ and $K$ at the end. -/
noncomputable def payoff (K : ℕ) (j : Bool) (s : ∀ j, Plan K j) : ℝ :=
  if stopNode K s ≤ K then
    Centipede.takePayoff 2 (2 * stopNode K s) (decide (2 ∣ stopNode K s)) j
  else K

/-! ### Payoffs as integers -/

-- Payoffs of the first player (`false`) and of the second (`true`) when the first plans to take at
-- node `2a + 1` and the second at node `2b + 2`.
private def payZ (K a b : ℕ) : Bool → ℤ
  | false => if 2 * a + 1 ≤ K ∧ a ≤ b then 2 * (a : ℤ) + 2
      else if 2 * b + 2 ≤ K ∧ b < a then 2 * (b : ℤ) + 1 else K
  | true => if 2 * b + 2 ≤ K ∧ b < a then 2 * (b : ℤ) + 3
      else if 2 * a + 1 ≤ K ∧ a ≤ b then 2 * (a : ℤ) else K

-- The allocation of a pot `2t` with advantage `2`.
private theorem takePayoff_two {t : ℕ} (ht : 1 ≤ t) (m j : Bool) :
    Centipede.takePayoff 2 (2 * t) m j = if j = m then (t : ℝ) + 1 else (t : ℝ) - 1 := by
  have h1 : (2 * t + 2) / 2 = t + 1 := by omega
  have h2 : 2 * t - (t + 1) = t - 1 := by omega
  unfold Centipede.takePayoff
  rw [h1, h2]
  split_ifs
  · push_cast; ring
  · rw [Nat.cast_sub ht]; push_cast; ring

-- The stop node in terms of the plan numbers.
private theorem stopNode_eq (K : ℕ) (s : ∀ j, Plan K j) :
    stopNode K s = min (2 * (s false : ℕ) + 1) (2 * (s true : ℕ) + 2) := by
  simp [stopNode, takeNode]

-- Take nodes of the two players.
private theorem takeNode_false (K : ℕ) (k : Plan K false) : takeNode K false k = 2 * k + 1 := by
  simp [takeNode]

private theorem takeNode_true (K : ℕ) (k : Plan K true) : takeNode K true k = 2 * k + 2 := by
  simp [takeNode]

-- A plan number is at most the number of nodes of the player.
private theorem plan_bounds (K : ℕ) (s : ∀ j, Plan K j) :
    (s false : ℕ) ≤ (K + 1) / 2 ∧ (s true : ℕ) ≤ K / 2 := by
  have h0 := (s false).isLt
  have h1 := (s true).isLt
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.sub_zero] at h0 h1
  omega

-- The payoffs are the integers `payZ`.
private theorem payoff_eq (K : ℕ) (j : Bool) (s : ∀ j, Plan K j) :
    payoff K j s = payZ K (s false) (s true) j := by
  have hst := stopNode_eq K s
  have hb := plan_bounds K s
  unfold payoff
  rw [hst]
  generalize (s false : ℕ) = a at hb ⊢
  generalize (s true : ℕ) = b at hb ⊢
  have ht : 1 ≤ min (2 * a + 1) (2 * b + 2) := by omega
  have key : (if min (2 * a + 1) (2 * b + 2) ≤ K then
      (if j = decide (2 ∣ min (2 * a + 1) (2 * b + 2)) then
        (min (2 * a + 1) (2 * b + 2) : ℤ) + 1 else (min (2 * a + 1) (2 * b + 2) : ℤ) - 1)
      else (K : ℤ)) = payZ K a b j := by
    cases j <;> simp only [payZ] <;> split_ifs <;> simp_all <;> omega
  rw [← key, takePayoff_two ht]
  split_ifs <;> push_cast <;> rfl

-- Changing the plan of one player.
private theorem update_false (K : ℕ) (s : ∀ j, Plan K j) (k : Plan K false) :
    (Function.update s false k false : ℕ) = k ∧ (Function.update s false k true : ℕ) = s true :=
  ⟨by simp, by simp⟩

private theorem update_true (K : ℕ) (s : ∀ j, Plan K j) (k : Plan K true) :
    (Function.update s true k true : ℕ) = k ∧ (Function.update s true k false : ℕ) = s false :=
  ⟨by simp, by simp⟩

-- The total payoff gain of player `m` from switching to the plan `k` on every pair, in a coarse
-- correlated `ε`-equilibrium.
private theorem sum_gain_le {K : ℕ} {μ : (∀ j, Plan K j) → ℝ} {ε : ℝ}
    (hμ : IsCoarseCorrelatedEq (fun j s => -payoff K j s) μ ε) (m : Bool) (k : Plan K m) :
    ∑ s, μ s * (payoff K m (Function.update s m k) - payoff K m s) ≤ ε := by
  have h := hμ.2 m k
  simp only [mul_neg, sum_neg_distrib] at h
  rw [show (∑ s, μ s * (payoff K m (Function.update s m k) - payoff K m s)) =
      ∑ s, μ s * payoff K m (Function.update s m k) - ∑ s, μ s * payoff K m s by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring]
  linarith

/-! ### Gains of single deviations, as integers -/

-- Largest stop node even: the first player takes one node earlier.
private theorem ce_gain_false {K a' b' b : ℕ} (ha' : a' ≤ (K + 1) / 2) (hb' : b' ≤ K / 2)
    (hb : b ≤ K / 2) (hT : 2 ∣ min (2 * a' + 1) (2 * b' + 2))
    (hle : min (2 * a' + 1) (2 * b + 2) ≤ min (2 * a' + 1) (2 * b' + 2)) :
    0 ≤ payZ K ((min (2 * a' + 1) (2 * b' + 2) - 2) / 2) b false - payZ K a' b false ∧
      (b = b' → payZ K ((min (2 * a' + 1) (2 * b' + 2) - 2) / 2) b false -
        payZ K a' b false = 1) := by
  simp only [payZ]
  constructor
  · split_ifs <;> omega
  · intro h; subst h; split_ifs <;> omega

-- Largest stop node odd and at least 2: the second player takes one node earlier.
private theorem ce_gain_true {K a' b' a : ℕ} (ha' : a' ≤ (K + 1) / 2) (hb' : b' ≤ K / 2)
    (ha : a ≤ (K + 1) / 2) (hT : ¬ 2 ∣ min (2 * a' + 1) (2 * b' + 2))
    (hT2 : 2 ≤ min (2 * a' + 1) (2 * b' + 2))
    (hle : min (2 * a + 1) (2 * b' + 2) ≤ min (2 * a' + 1) (2 * b' + 2)) :
    0 ≤ payZ K a ((min (2 * a' + 1) (2 * b' + 2) - 3) / 2) true - payZ K a b' true ∧
      (a = a' → payZ K a ((min (2 * a' + 1) (2 * b' + 2) - 3) / 2) true -
        payZ K a b' true = 1) := by
  simp only [payZ]
  constructor
  · split_ifs <;> omega
  · intro h; subst h; split_ifs <;> omega

-- Reaching the end: the mover of node `K` switches to taking at `K`.
private theorem end_gain_odd {K a b : ℕ} (hK : K % 2 = 1) (ha : a ≤ (K + 1) / 2)
    (hb : b ≤ K / 2) :
    2 * (if K < min (2 * a + 1) (2 * b + 2) then (1 : ℤ) else 0) - 1 ≤
      payZ K ((K - 1) / 2) b false - payZ K a b false := by
  simp only [payZ]; split_ifs <;> omega

private theorem end_gain_even {K a b : ℕ} (hK : K % 2 = 0) (hK1 : 1 ≤ K) (ha : a ≤ (K + 1) / 2)
    (hb : b ≤ K / 2) :
    2 * (if K < min (2 * a + 1) (2 * b + 2) then (1 : ℤ) else 0) - 1 ≤
      payZ K a ((K - 2) / 2) true - payZ K a b true := by
  simp only [payZ]; split_ifs <;> omega

-- Welfare: the mover of node `K` takes at `K`, the other player at `K - 1`.
private theorem welfare_gain_odd {K a b : ℕ} (hK : K % 2 = 1) (hK2 : 2 ≤ K)
    (ha : a ≤ (K + 1) / 2) (hb : b ≤ K / 2) :
    payZ K a b false + payZ K a b true - (2 * K - 2) ≤
      2 * (payZ K ((K - 1) / 2) b false - payZ K a b false) +
        2 * (payZ K a ((K - 3) / 2) true - payZ K a b true) := by
  simp only [payZ]; split_ifs <;> omega

private theorem welfare_gain_even {K a b : ℕ} (hK : K % 2 = 0) (hK2 : 2 ≤ K)
    (ha : a ≤ (K + 1) / 2) (hb : b ≤ K / 2) :
    payZ K a b false + payZ K a b true - (2 * K - 2) ≤
      2 * (payZ K a ((K - 2) / 2) true - payZ K a b true) +
        2 * (payZ K ((K - 2) / 2) b false - payZ K a b false) := by
  simp only [payZ]; split_ifs <;> omega

/-! ### Correlated equilibria -/

/-- **For $K \ge 1$, every correlated equilibrium of the centipede with $K$ nodes stops at node
$1$, and its mean welfare is $2$.** Let $K \ge 1$ and let $\mu$ be a correlated equilibrium on the
pairs of plans, the costs being the payoffs with the opposite sign: $\mu$ is nonnegative with total
one, and for each player and any two plans $k$, $k'$ of that player, playing $k'$ on the pairs
where the player is told to play $k$ does not raise its mean payoff. Then:

1. every pair of plans of positive probability stops at node $1$, where the first player takes;
2. the mean under $\mu$ of the sum of the two payoffs is $2$.

Source: derived here. -/
theorem stopNode_eq_one_of_isCorrelatedEq {K : ℕ} (hK : 1 ≤ K) {μ : (∀ j, Plan K j) → ℝ}
    (hμ : IsCorrelatedEq (fun j s => -payoff K j s) μ 0) :
    (∀ s, μ s ≠ 0 → stopNode K s = 1) ∧
      ∑ s, μ s * (payoff K false s + payoff K true s) = 2 := by
  obtain ⟨⟨hpos, hsum⟩, hce⟩ := hμ
  have hstop : ∀ s, μ s ≠ 0 → stopNode K s = 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀, hne⟩ := hcon
    have hA : (univ.filter fun s => μ s ≠ 0).Nonempty := ⟨s₀, by simp [hs₀]⟩
    obtain ⟨s', hs'A, hmax⟩ := (univ.filter fun s => μ s ≠ 0).exists_max_image (stopNode K) hA
    simp only [mem_filter, mem_univ, true_and] at hs'A hmax
    have h0 := hmax s₀ hs₀
    have hb₀ := plan_bounds K s₀
    have hb' := plan_bounds K s'
    rw [stopNode_eq, stopNode_eq] at h0
    rw [stopNode_eq] at hne
    have hT2 : 2 ≤ min (2 * (s' false : ℕ) + 1) (2 * (s' true : ℕ) + 2) := by omega
    by_cases hT : 2 ∣ min (2 * (s' false : ℕ) + 1) (2 * (s' true : ℕ) + 2)
    · -- the first player gains by taking one node earlier
      have hkb : (min (2 * (s' false : ℕ) + 1) (2 * (s' true : ℕ) + 2) - 2) / 2 <
          (K + 1 - false.toNat) / 2 + 1 := by simp only [Bool.toNat_false]; omega
      have hle := hce false (s' false) ⟨_, hkb⟩
      have hterm : ∀ s, 0 ≤ μ s *
          switchGain (fun j s => -payoff K j s) false (s' false) ⟨_, hkb⟩ s := by
        intro s
        by_cases hs : s false = s' false
        · by_cases hμs : μ s = 0
          · simp [hμs]
          refine mul_nonneg (hpos s) ?_
          have hs1 := hmax s hμs
          rw [stopNode_eq, stopNode_eq, hs] at hs1
          have hbs := plan_bounds K s
          simp only [switchGain, hs, ↓reduceIte, neg_sub_neg]
          rw [payoff_eq, payoff_eq, (update_false K s _).1, (update_false K s _).2, hs]
          exact_mod_cast (ce_gain_false hb'.1 hb'.2 hbs.2 hT hs1).1
        · simp [switchGain, hs]
      have hlt : 0 < μ s' *
          switchGain (fun j s => -payoff K j s) false (s' false) ⟨_, hkb⟩ s' := by
        refine mul_pos (lt_of_le_of_ne (hpos s') (Ne.symm hs'A)) ?_
        simp only [switchGain, ↓reduceIte, neg_sub_neg]
        rw [payoff_eq, payoff_eq, (update_false K s' _).1, (update_false K s' _).2]
        have := (ce_gain_false hb'.1 hb'.2 hb'.2 hT le_rfl).2 rfl
        have h' : (0 : ℝ) < (payZ K ((min (2 * (s' false : ℕ) + 1) (2 * (s' true : ℕ) + 2) - 2) / 2)
            (s' true) false : ℝ) - payZ K (s' false) (s' true) false := by
          exact_mod_cast (by omega : (0 : ℤ) < _ - _)
        exact h'
      have := Finset.sum_pos' (fun s _ => hterm s) ⟨s', mem_univ _, hlt⟩
      linarith
    · -- the second player gains by taking one node earlier
      have hkb : (min (2 * (s' false : ℕ) + 1) (2 * (s' true : ℕ) + 2) - 3) / 2 <
          (K + 1 - true.toNat) / 2 + 1 := by simp only [Bool.toNat_true]; omega
      have hle := hce true (s' true) ⟨_, hkb⟩
      have hterm : ∀ s, 0 ≤ μ s *
          switchGain (fun j s => -payoff K j s) true (s' true) ⟨_, hkb⟩ s := by
        intro s
        by_cases hs : s true = s' true
        · by_cases hμs : μ s = 0
          · simp [hμs]
          refine mul_nonneg (hpos s) ?_
          have hs1 := hmax s hμs
          rw [stopNode_eq, stopNode_eq, hs] at hs1
          have hbs := plan_bounds K s
          simp only [switchGain, hs, ↓reduceIte, neg_sub_neg]
          rw [payoff_eq, payoff_eq, (update_true K s _).1, (update_true K s _).2, hs]
          exact_mod_cast (ce_gain_true hb'.1 hb'.2 hbs.1 hT hT2 hs1).1
        · simp [switchGain, hs]
      have hlt : 0 < μ s' *
          switchGain (fun j s => -payoff K j s) true (s' true) ⟨_, hkb⟩ s' := by
        refine mul_pos (lt_of_le_of_ne (hpos s') (Ne.symm hs'A)) ?_
        simp only [switchGain, ↓reduceIte, neg_sub_neg]
        rw [payoff_eq, payoff_eq, (update_true K s' _).1, (update_true K s' _).2]
        have := (ce_gain_true hb'.1 hb'.2 hb'.1 hT hT2 le_rfl).2 rfl
        have h' : (0 : ℝ) < (payZ K (s' false)
            ((min (2 * (s' false : ℕ) + 1) (2 * (s' true : ℕ) + 2) - 3) / 2) true : ℝ) -
              payZ K (s' false) (s' true) true := by
          exact_mod_cast (by omega : (0 : ℤ) < _ - _)
        exact h'
      have := Finset.sum_pos' (fun s _ => hterm s) ⟨s', mem_univ _, hlt⟩
      linarith
  refine ⟨hstop, ?_⟩
  have hw : ∀ s, μ s * (payoff K false s + payoff K true s) = μ s * 2 := by
    intro s
    by_cases hμs : μ s = 0
    · simp [hμs]
    have h1 := hstop s hμs
    rw [stopNode_eq] at h1
    rw [payoff_eq, payoff_eq]
    have : payZ K (s false) (s true) false + payZ K (s false) (s true) true = 2 := by
      simp only [payZ]; split_ifs <;> omega
    rw [show (payZ K (s false) (s true) false : ℝ) + payZ K (s false) (s true) true = 2 by
      exact_mod_cast this]
  rw [sum_congr rfl fun s _ => hw s, ← sum_mul, hsum, one_mul]

/-! ### Coarse correlated equilibria -/

-- Mean of a function against a law with total mass one.
private theorem sum_two_mul_sub {K : ℕ} {μ : (∀ j, Plan K j) → ℝ} (hsum : ∑ s, μ s = 1)
    (f : (∀ j, Plan K j) → ℝ) :
    ∑ s, μ s * (2 * f s - 1) = 2 * ∑ s, μ s * f s - 1 := by
  have h : ∑ s, μ s * (2 * f s - 1) = 2 * ∑ s, μ s * f s - ∑ s, μ s := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  rw [h, hsum]

/-- **For $K \ge 1$, a coarse correlated $\varepsilon$-equilibrium of the centipede with $K$ nodes
reaches the end with probability at most $(1 + \varepsilon)/2$.** Let $K \ge 1$, $\varepsilon$
real and $\mu$ a coarse correlated $\varepsilon$-equilibrium on the pairs of plans, the costs
being the payoffs with the opposite sign: $\mu$ is nonnegative with total one, and no player raises
its mean payoff by more than $\varepsilon$ by playing one fixed plan on every pair. Then the
probability under $\mu$ that both players pass at every node is at most $(1 + \varepsilon)/2$.

Source: derived here. -/
theorem sum_end_le {K : ℕ} (hK : 1 ≤ K) {μ : (∀ j, Plan K j) → ℝ} {ε : ℝ}
    (hμ : IsCoarseCorrelatedEq (fun j s => -payoff K j s) μ ε) :
    ∑ s, μ s * (if K < stopNode K s then 1 else 0) ≤ (1 + ε) / 2 := by
  have hpos := hμ.1.1
  have hsum := hμ.1.2
  rcases Nat.mod_two_eq_zero_or_one K with h2 | h2
  · -- the second player moves at node `K`
    have hkb : (K - 2) / 2 < (K + 1 - true.toNat) / 2 + 1 := by
      simp only [Bool.toNat_true]; omega
    have hdev := sum_gain_le hμ true ⟨_, hkb⟩
    have hpt : ∀ s, 2 * (if K < stopNode K s then (1 : ℝ) else 0) - 1 ≤
        payoff K true (Function.update s true ⟨_, hkb⟩) - payoff K true s := by
      intro s
      have hb := plan_bounds K s
      rw [stopNode_eq, payoff_eq, payoff_eq, (update_true K s _).1, (update_true K s _).2]
      exact_mod_cast end_gain_even h2 hK hb.1 hb.2
    have := sum_le_sum fun s (_ : s ∈ univ) => mul_le_mul_of_nonneg_left (hpt s) (hpos s)
    rw [sum_two_mul_sub hsum] at this
    linarith
  · -- the first player moves at node `K`
    have hkb : (K - 1) / 2 < (K + 1 - false.toNat) / 2 + 1 := by
      simp only [Bool.toNat_false]; omega
    have hdev := sum_gain_le hμ false ⟨_, hkb⟩
    have hpt : ∀ s, 2 * (if K < stopNode K s then (1 : ℝ) else 0) - 1 ≤
        payoff K false (Function.update s false ⟨_, hkb⟩) - payoff K false s := by
      intro s
      have hb := plan_bounds K s
      rw [stopNode_eq, payoff_eq, payoff_eq, (update_false K s _).1, (update_false K s _).2]
      exact_mod_cast end_gain_odd h2 hb.1 hb.2
    have := sum_le_sum fun s (_ : s ∈ univ) => mul_le_mul_of_nonneg_left (hpt s) (hpos s)
    rw [sum_two_mul_sub hsum] at this
    linarith

/-- **For $K \ge 2$, a coarse correlated $\varepsilon$-equilibrium of the centipede with $K$ nodes
has mean welfare at most $2K - 2 + 4\varepsilon$.** Let $K \ge 2$, $\varepsilon$ real and $\mu$ a
coarse correlated $\varepsilon$-equilibrium on the pairs of plans, the costs being the payoffs with
the opposite sign: $\mu$ is nonnegative with total one, and no player raises its mean payoff by
more than $\varepsilon$ by playing one fixed plan on every pair. Then the mean under $\mu$ of the
sum of the two payoffs is at most $2K - 2 + 4\varepsilon$.

Source: derived here. -/
theorem sum_welfare_le {K : ℕ} (hK : 2 ≤ K) {μ : (∀ j, Plan K j) → ℝ} {ε : ℝ}
    (hμ : IsCoarseCorrelatedEq (fun j s => -payoff K j s) μ ε) :
    ∑ s, μ s * (payoff K false s + payoff K true s) ≤ 2 * K - 2 + 4 * ε := by
  have hpos := hμ.1.1
  have hsum := hμ.1.2
  have hcent : ∑ s, μ s * (payoff K false s + payoff K true s - (2 * K - 2)) =
      ∑ s, μ s * (payoff K false s + payoff K true s) - (2 * K - 2) := by
    rw [show ∑ s, μ s * (payoff K false s + payoff K true s - (2 * K - 2)) =
        ∑ s, μ s * (payoff K false s + payoff K true s) - ∑ s, μ s * (2 * K - 2) by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring, ← sum_mul, hsum, one_mul]
  rcases Nat.mod_two_eq_zero_or_one K with h2 | h2
  · have hkL : (K - 2) / 2 < (K + 1 - true.toNat) / 2 + 1 := by
      simp only [Bool.toNat_true]; omega
    have hkO : (K - 2) / 2 < (K + 1 - false.toNat) / 2 + 1 := by
      simp only [Bool.toNat_false]; omega
    have hL := sum_gain_le hμ true ⟨_, hkL⟩
    have hO := sum_gain_le hμ false ⟨_, hkO⟩
    have hpt : ∀ s, payoff K false s + payoff K true s - (2 * K - 2) ≤
        2 * (payoff K true (Function.update s true ⟨_, hkL⟩) - payoff K true s) +
          2 * (payoff K false (Function.update s false ⟨_, hkO⟩) - payoff K false s) := by
      intro s
      have hb := plan_bounds K s
      rw [payoff_eq, payoff_eq, payoff_eq, payoff_eq, (update_true K s _).1,
        (update_true K s _).2, (update_false K s _).1, (update_false K s _).2]
      exact_mod_cast welfare_gain_even h2 hK hb.1 hb.2
    have := sum_le_sum fun s (_ : s ∈ univ) => mul_le_mul_of_nonneg_left (hpt s) (hpos s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ (2 : ℝ), ← mul_sum] at this
    linarith
  · have hkL : (K - 1) / 2 < (K + 1 - false.toNat) / 2 + 1 := by
      simp only [Bool.toNat_false]; omega
    have hkO : (K - 3) / 2 < (K + 1 - true.toNat) / 2 + 1 := by
      simp only [Bool.toNat_true]; omega
    have hL := sum_gain_le hμ false ⟨_, hkL⟩
    have hO := sum_gain_le hμ true ⟨_, hkO⟩
    have hpt : ∀ s, payoff K false s + payoff K true s - (2 * K - 2) ≤
        2 * (payoff K false (Function.update s false ⟨_, hkL⟩) - payoff K false s) +
          2 * (payoff K true (Function.update s true ⟨_, hkO⟩) - payoff K true s) := by
      intro s
      have hb := plan_bounds K s
      rw [payoff_eq, payoff_eq, payoff_eq, payoff_eq, (update_true K s _).1,
        (update_true K s _).2, (update_false K s _).1, (update_false K s _).2]
      exact_mod_cast welfare_gain_odd h2 hK hb.1 hb.2
    have := sum_le_sum fun s (_ : s ∈ univ) => mul_le_mul_of_nonneg_left (hpt s) (hpos s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ (2 : ℝ), ← mul_sum] at this
    linarith

-- The two profiles of the extremal law, as integers: `a₁, b₁` take at `K - 2` and `K - 1`,
-- `a₂, b₂` pass at every node.
private structure HalfData (K a₁ b₁ a₂ b₂ : ℕ) : Prop where
  hK : 3 ≤ K
  ha₁ : K - 2 ≤ 2 * a₁ + 1 ∧ 2 * a₁ + 1 ≤ K - 1
  hb₁ : K - 2 ≤ 2 * b₁ + 2 ∧ 2 * b₁ + 2 ≤ K - 1
  ha₂ : K < 2 * a₂ + 1
  hb₂ : K < 2 * b₂ + 2

private theorem half_dev_false {K a₁ b₁ a₂ b₂ : ℕ} (h : HalfData K a₁ b₁ a₂ b₂) (a : ℕ) :
    payZ K a b₁ false + payZ K a b₂ false ≤ payZ K a₁ b₁ false + payZ K a₂ b₂ false := by
  obtain ⟨hK, ha₁, hb₁, ha₂, hb₂⟩ := h
  simp only [payZ]; split_ifs <;> omega

private theorem half_dev_true {K a₁ b₁ a₂ b₂ : ℕ} (h : HalfData K a₁ b₁ a₂ b₂) (b : ℕ) :
    payZ K a₁ b true + payZ K a₂ b true ≤ payZ K a₁ b₁ true + payZ K a₂ b₂ true := by
  obtain ⟨hK, ha₁, hb₁, ha₂, hb₂⟩ := h
  simp only [payZ]; split_ifs <;> omega

private theorem half_values {K a₁ b₁ a₂ b₂ : ℕ} (h : HalfData K a₁ b₁ a₂ b₂) :
    payZ K a₁ b₁ false = (if 2 ∣ K then (K : ℤ) - 3 else K - 1) ∧
      payZ K a₁ b₁ true = (if 2 ∣ K then (K : ℤ) - 1 else K - 3) ∧
      payZ K a₂ b₂ false = K ∧ payZ K a₂ b₂ true = K := by
  obtain ⟨hK, ha₁, hb₁, ha₂, hb₂⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [payZ] <;> split_ifs <;> omega

/-- **For $K \ge 3$, the law that gives probability $1/2$ to the pair of plans in which each player
takes at its node among $K - 2$ and $K - 1$ and $1/2$ to the pair in which both players pass at
every node is a coarse correlated equilibrium with $\varepsilon = 0$ of the centipede with $K$
nodes; it reaches the end with probability $1/2$ and has mean welfare $2K - 2$.** Let $K \ge 3$.
Let $s_1$ be the pair of plans in which each player passes at its nodes before $K - 2$ and takes
at its node among $K - 2$ and $K - 1$: the player who moves at node $K$ takes at $K - 2$ and the
other player at $K - 1$. Let $s_2$ be the pair in which both players pass at every node, and let
$\mu$ give probability $1/2$ to $s_1$ and $1/2$ to $s_2$. Then:

1. $\mu$ is a coarse correlated equilibrium with $\varepsilon = 0$, the costs being the payoffs
   with the opposite sign: no player raises its mean payoff by playing one fixed plan on both
   pairs;
2. the probability under $\mu$ that both players pass at every node is $1/2$;
3. the mean under $\mu$ of the sum of the two payoffs is $2K - 2$;
4. the player who moves at node $K$ has mean payoff $K - 1/2$, and the other player $K - 3/2$;
5. in the two rounds $s_1$ and $s_2$, the regret of each player against each plan is at most
   $0$: its total payoff is at least what it would get by playing that plan in both rounds;
6. exactly one of these two rounds reaches the end.

Source: derived here. -/
theorem isCoarseCorrelatedEq_half_end {K : ℕ} (hK : 3 ≤ K) {s₁ s₂ : ∀ j, Plan K j}
    (h₁ : ∀ j, K - 2 ≤ takeNode K j (s₁ j) ∧ takeNode K j (s₁ j) ≤ K - 1)
    (h₂ : ∀ j, K < takeNode K j (s₂ j)) {μ : (∀ j, Plan K j) → ℝ}
    (hμ : ∀ s, μ s = (if s = s₁ then 1 / 2 else 0) + (if s = s₂ then 1 / 2 else 0)) :
    IsCoarseCorrelatedEq (fun j s => -payoff K j s) μ 0 ∧
      ∑ s, μ s * (if K < stopNode K s then 1 else 0) = 1 / 2 ∧
      ∑ s, μ s * (payoff K false s + payoff K true s) = 2 * K - 2 ∧
      ∑ s, μ s * payoff K (decide (2 ∣ K)) s = K - 1 / 2 ∧
      ∑ s, μ s * payoff K (!decide (2 ∣ K)) s = K - 3 / 2 ∧
      (∀ j a, regret (fun j s => -payoff K j s) ![s₁, s₂] j a ≤ 0) ∧
      #{t | K < stopNode K (![s₁, s₂] t)} = 1 := by
  have hsumμ : ∀ f : (∀ j, Plan K j) → ℝ, ∑ s, μ s * f s = f s₁ / 2 + f s₂ / 2 := by
    intro f
    simp only [hμ, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      ↓reduceIte]
    ring
  have h1f := h₁ false
  have h1t := h₁ true
  have h2f := h₂ false
  have h2t := h₂ true
  rw [takeNode_false] at h1f h2f
  rw [takeNode_true] at h1t h2t
  have hd : HalfData K (s₁ false) (s₁ true) (s₂ false) (s₂ true) := ⟨hK, h1f, h1t, h2f, h2t⟩
  have hv := half_values hd
  have hs1 : ¬ K < stopNode K s₁ := by rw [stopNode_eq]; omega
  have hs2 : K < stopNode K s₂ := by rw [stopNode_eq]; omega
  -- no deviation gains on average
  have hdev : ∀ j (a : Plan K j), payoff K j (Function.update s₁ j a) +
      payoff K j (Function.update s₂ j a) ≤ payoff K j s₁ + payoff K j s₂ := by
    intro j a
    cases j
    · rw [payoff_eq, payoff_eq, payoff_eq, payoff_eq, (update_false K s₁ a).1,
        (update_false K s₁ a).2, (update_false K s₂ a).1, (update_false K s₂ a).2]
      exact_mod_cast half_dev_false hd a
    · rw [payoff_eq, payoff_eq, payoff_eq, payoff_eq, (update_true K s₁ a).1,
        (update_true K s₁ a).2, (update_true K s₂ a).1, (update_true K s₂ a).2]
      exact_mod_cast half_dev_true hd a
  have hpay : ∀ j, payoff K j s₁ + payoff K j s₂ =
      (if j = decide (2 ∣ K) then 2 * (K : ℝ) - 1 else 2 * K - 3) := by
    intro j
    rw [payoff_eq, payoff_eq]
    by_cases h2 : 2 ∣ K <;> cases j <;>
      simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, h2, ↓reduceIte, decide_true,
        decide_false] <;> push_cast <;> ring
  refine ⟨⟨⟨fun s => ?_, ?_⟩, fun j a => ?_⟩, ?_, ?_, ?_, ?_, fun j a => ?_, ?_⟩
  · rw [hμ]; split_ifs <;> norm_num
  · have := hsumμ fun _ => 1
    simp only [mul_one] at this
    rw [this]; norm_num
  · rw [hsumμ, hsumμ]
    linarith [hdev j a]
  · rw [hsumμ]; simp only [hs1, hs2, ↓reduceIte]; norm_num
  · rw [hsumμ]
    have hf := hpay false
    have ht := hpay true
    by_cases h2 : 2 ∣ K <;> simp only [h2, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false] at hf ht <;> linarith
  · rw [hsumμ]
    have := hpay (decide (2 ∣ K))
    simp only [↓reduceIte] at this
    linarith
  · rw [hsumμ]
    have := hpay (!decide (2 ∣ K))
    simp only [Bool.not_eq_self, ↓reduceIte] at this
    linarith
  · simp only [regret, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hdev j a]
  · rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext t
    fin_cases t <;> simp [hs1, hs2]

/-! ### Learners -/

/-- **In $T \ge 1$ rounds of the centipede with $K$ nodes and regrets at most $\varepsilon T$
against every fixed plan, the end is reached in at most a fraction $(1 + \varepsilon)/2$ of the
rounds for $K \ge 1$ and the average welfare is at most $2K - 2 + 4\varepsilon$ for $K \ge 2$; for
$K \ge 1$, with no positive conditional regret every round stops at node $1$.** Let $K$ be a
natural number, $\varepsilon$ real, and let $T \ge 1$ rounds of the centipede with $K$ nodes be
played, round $t$ with a pair of plans $s_t$. The regret of a player against a plan $k$ is its
total payoff when it plays $k$ in every round, the plans of the other player unchanged, minus its
total payoff; its conditional regret for two of its plans $k$ and $k'$ is the total payoff gain
from playing $k'$ in the rounds in which it played $k$.

1. If every regret of each player against each of its plans is at most $\varepsilon T$, then for
   $K \ge 1$ the fraction of rounds in which both players pass at every node is at most
   $(1 + \varepsilon)/2$, and for $K \ge 2$ the average over the rounds of the sum of the two
   payoffs is at most $2K - 2 + 4\varepsilon$.
2. If $K \ge 1$ and, for each player and every pair of its plans, the conditional regret is at
   most $0$, then every round stops at node $1$.

Source: the reduction from regrets to coarse correlated equilibria of the empirical law of play is
that of T. Roughgarden, CS364A *Algorithmic Game Theory*, Lecture 17, Stanford (2013), Proposition
3.1, and the reduction from conditional regrets to correlated equilibria that of S. Hart and A.
Mas-Colell, *A simple adaptive procedure leading to correlated equilibrium*, Econometrica 68 (2000),
Section 3. Derived here: the bounds and the stop at node $1$. -/
theorem learners {K T : ℕ} [NeZero T] (play : Fin T → ∀ j, Plan K j) (ε : ℝ) :
    ((∀ j a, regret (fun j s => -payoff K j s) play j a ≤ T * ε) →
      (1 ≤ K → (#{t | K < stopNode K (play t)} : ℝ) / T ≤ (1 + ε) / 2) ∧
      (2 ≤ K → (∑ t, (payoff K false (play t) + payoff K true (play t))) / T ≤
        2 * K - 2 + 4 * ε)) ∧
    (1 ≤ K → (∀ j (a b : Plan K j), condRegret (fun j s => -payoff K j s) play j a b ≤ 0) →
      ∀ t, stopNode K (play t) = 1) := by
  refine ⟨fun hreg => ⟨fun hK => ?_, fun hK => ?_⟩, fun hK hcr t => ?_⟩
  · have h := sum_end_le hK (isCoarseCorrelatedEq_empirical hreg)
    rw [sum_empirical_mul play (fun s => if K < stopNode K s then (1 : ℝ) else 0)] at h
    simp only [sum_boole] at h
    exact h
  · have h := sum_welfare_le hK (isCoarseCorrelatedEq_empirical hreg)
    rwa [sum_empirical_mul play (fun s => payoff K false s + payoff K true s)] at h
  · have hce : IsCorrelatedEq (fun j s => -payoff K j s) (empirical play) 0 :=
      (isCorrelatedEq_empirical_iff play 0).2 fun j a b => by simpa using hcr j a b
    refine (stopNode_eq_one_of_isCorrelatedEq hK hce).1 _ ?_
    have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
    have hc : 0 < #{t' | play t' = play t} := card_pos.2 ⟨t, by simp⟩
    unfold empirical
    positivity

end MathlibExt.GameTheory.CentipedeLearners
