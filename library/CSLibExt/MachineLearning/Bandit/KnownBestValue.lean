/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.UCB.RegretBound
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Bounded regret when the best value and the gap are known

For a policy that is good on every bandit of a large class, the regret grows at least like the
logarithm of the time on the bandits where the lower bound `IsConsistent.le_liminf_div_log` is
positive. This module shows that it need not grow when the best mean `μ*` is known and so is a lower
bound `Δ > 0` of the gaps, `μ_i ≤ μ* - Δ` for every arm `i` that is not best: an arm is recognized
as good by comparing the mean of its rewards with `μ*`.

An arm looks good (`LooksGood`) when it has been played and the mean of its rewards is at least
`μ* - Δ / 2`. The policies studied here (`IsKnownBestPolicy`) work by sweeps, each of which plays
every arm once. The first rounds form a sweep. After a sweep, they play an arm that looks good in
every round in which there is one, and start a new sweep when there is none. Any choice is allowed
among the arms left in a sweep and among the arms that look good. The sweep under way is read off
the history (`sweepLeft`), so these are deterministic policies of the canonical bandit model, round
by round.

* `isKnownBestPolicy_knownBestArm`: for `k ≥ 1` arms, the rule that plays the first arm left in
  the current sweep, or else the first arm that looks good, or else the arm `0`, is of this kind
  and is measurable.
* `pullCount_detRun_le`: for any real numbers `m` and `Δ` (the threshold being `m - Δ / 2`), any
  policy of this kind and any table of rewards, an arm `i` is played at most once, plus once for
  each number `s` of plays at which the mean of its first `s` rewards is at least `m - Δ / 2`,
  plus once for each number `s` at which the mean of the first `s` rewards of any reference arm
  is below `m - Δ / 2`.
* `integral_pullCount_le_and_regret_le`: for `k ≥ 1` arms with rewards in `[0, 1]` almost surely,
  `Δ > 0`, `μ_i ≤ μ* - Δ` for every arm `i` with `μ_i < μ*`, and a measurable deterministic
  policy of this kind with `m = μ*`, under the canonical bandit model, every arm that is not best
  is played at most `1 + 4 / Δ²` times on average at every horizon `n`, and the regret is at most
  `∑_i (μ* - μ_i) (1 + 4 / Δ²)`. Several best arms are allowed.

The value `μ*` is known exactly here. This
does not contradict the logarithmic lower bound `IsConsistent.le_liminf_div_log`, which holds for
policies consistent over a product class of bandits and is positive only for an arm that may take
laws whose mean is above the best one, so that the best value is not known; the bandits with a
given best mean and gaps at least `Δ` do not form such a class.

## Proof outline

* Every sweep plays each arm at most once, so an arm is played at most once per sweep plus once
  per round in which it is chosen because it looks good.
* When an arm `i` is chosen because it looks good, with `s ≥ 1` earlier plays, the mean of the
  first `s` entries of its stack is at least `m - Δ / 2`, and different such rounds have
  different `s`.
* A sweep after the first starts only when no arm looks good: a reference arm `a` then has
  `s ≥ 1` plays and the mean of the first `s` entries of its stack is below `m - Δ / 2`, and two
  such sweeps see different `s`, as `a` is played in between.
* For a best arm `a` and an arm `i` with `μ_i ≤ μ* - Δ`, Hoeffding's inequality bounds the
  probability of each of these events by `exp (-s Δ² / 2)`, and
  `∑_{s ≥ 1} exp (-s x) ≤ 1 / x`, so the expected count is at most `1 + 2 (2 / Δ²)`. The regret
  decomposition gives the regret bound.

## References

* S. Bubeck, V. Perchet and P. Rigollet, *Bounded regret in stochastic multi-armed bandits*, COLT
  2013, arXiv:1302.1611, Section 2, Theorem 1 and the remark after it (not read; unverified).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  MathlibExt.Probability.HoeffdingBounded

namespace Cslib.MachineLearning.Bandit.KnownBestValue

variable {k : ℕ}

/-! ### The policy -/

/-- **An arm that looks good after a history.** Let the $k$ arms be numbered $0, \dots, k - 1$; a
history of $t$ rounds lists the arm played and the reward received in each round. For real numbers
$m$ and $\Delta$, an arm looks good after a history when it has been played at least once and the
mean of its rewards is at least $m - \Delta/2$.

Source: introduced here. -/
def LooksGood (m Δ : ℝ) {t : ℕ} (h : History k t) (i : Fin k) : Prop :=
  0 < pullCount i h ∧ m - Δ / 2 ≤ histMean h (pullCount i h) i

open Classical in
/-- **Arms left in the current sweep after a history.** Let the $k$ arms be numbered $0, \dots, k -
1$; a history of $t$ rounds lists the arm played and the reward received in each round. For real
numbers $m$ and $\Delta$, an arm looks good after a history when it has been played at least once
and the mean of its rewards is at least $m - \Delta/2$. The arms left in the current sweep are
defined round by round: before the first round all the arms are left; after a round that plays an
arm $a$, if some arms were left before it, the same arms without $a$ are left; if none were left,
none are left when some arm looked good before the round, and otherwise all the arms other than $a$
are left, which starts a new sweep with $a$.

Source: introduced here. -/
noncomputable def sweepLeft (m Δ : ℝ) : (t : ℕ) → History k t → Finset (Fin k)
  | 0, _ => univ
  | t + 1, h =>
    if (sweepLeft m Δ t (Fin.init h)).Nonempty then
      (sweepLeft m Δ t (Fin.init h)).erase (h (Fin.last t)).1
    else if ∃ i, LooksGood m Δ (Fin.init h) i then ∅ else univ.erase (h (Fin.last t)).1

/-- **Policies that sweep the arms and otherwise play arms that look good.** Let the $k$ arms be
numbered $0, \dots, k - 1$; a history of $t$ rounds lists the arm played and the reward received in
each round. For real numbers $m$ and $\Delta$, an arm looks good after a history when it has been
played at least once and the mean of its rewards is at least $m - \Delta/2$. The arms left in the
current sweep are defined round by round: before the first round all the arms are left; after a
round that plays an arm $a$, if some arms were left before it, the same arms without $a$ are left;
if none were left, none are left when some arm looked good before the round, and otherwise all the
arms other than $a$ are left, which starts a new sweep with $a$. A deterministic policy, which
chooses the arm of each round as a function of the history of the earlier rounds, is of this kind
when, after every history, it plays an arm left in the current sweep if there is one, and, when none
is left and some arm looks good, an arm that looks good.

Source: introduced here. -/
def IsKnownBestPolicy (m Δ : ℝ) (f : ∀ t, History k t → Fin k) : Prop :=
  ∀ t (h : History k t), ((sweepLeft m Δ t h).Nonempty → f t h ∈ sweepLeft m Δ t h) ∧
    (sweepLeft m Δ t h = ∅ → (∃ i, LooksGood m Δ h i) → LooksGood m Δ h (f t h))

open Classical in
/-- **A rule that sweeps the arms and otherwise plays arms that look good.** Let the $k$ arms be
numbered $0, \dots, k - 1$; a history of $t$ rounds lists the arm played and the reward received in
each round. For real numbers $m$ and $\Delta$, an arm looks good after a history when it has been
played at least once and the mean of its rewards is at least $m - \Delta/2$. The arms left in the
current sweep are defined round by round: before the first round all the arms are left; after a
round that plays an arm $a$, if some arms were left before it, the same arms without $a$ are left;
if none were left, none are left when some arm looked good before the round, and otherwise all the
arms other than $a$ are left, which starts a new sweep with $a$. For $k \ge 1$, the rule plays after
a history the smallest arm left in the current sweep if there is one, otherwise the smallest arm
that looks good if there is one, and otherwise the arm $0$.

Source: introduced here. -/
noncomputable def knownBestArm [NeZero k] (m Δ : ℝ) (t : ℕ) (h : History k t) : Fin k :=
  if hL : (sweepLeft m Δ t h).Nonempty then (sweepLeft m Δ t h).min' hL
  else if hG : (univ.filter (LooksGood m Δ h)).Nonempty then
    (univ.filter (LooksGood m Δ h)).min' hG
  else 0

/-! ### Measurability of the policy -/

-- Whether an arm looks good is a measurable function of the history.
private theorem measurable_looksGood (m Δ : ℝ) (t : ℕ) (i : Fin k) :
    Measurable fun h : History k t ↦ LooksGood m Δ h i := by
  have h1 : Measurable fun h : History k t ↦ 0 < pullCount i h :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ 0 < n)).comp (measurable_pullCount i)
  have h2 : (fun h : History k t ↦ m - Δ / 2 ≤ histMean h (pullCount i h) i) =
      fun h ↦ ∃ s, pullCount i h = s ∧ m - Δ / 2 ≤ histMean h s i :=
    funext fun h ↦ propext ⟨fun h' ↦ ⟨_, rfl, h'⟩, fun ⟨_, hs, h'⟩ ↦ hs ▸ h'⟩
  refine h1.and ?_
  rw [h2]
  exact Measurable.exists fun s ↦
    (measurableSet_setOfPred.1 ((measurable_pullCount i) (measurableSet_singleton s))).and
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const (measurable_histMean s i)))

-- Whether some arm looks good is a measurable function of the history.
private theorem measurable_exists_looksGood (m Δ : ℝ) (t : ℕ) :
    Measurable fun h : History k t ↦ ∃ i, LooksGood m Δ h i :=
  Measurable.exists fun i ↦ measurable_looksGood m Δ t i

-- Removing the last round of a history is measurable.
private theorem measurable_init (t : ℕ) : Measurable fun h : History k (t + 1) ↦ Fin.init h :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

-- The set of arms left in the sweep is a measurable function of the history.
private theorem measurable_sweepLeft_eq (m Δ : ℝ) :
    ∀ (t : ℕ) (F : Finset (Fin k)), Measurable fun h : History k t ↦ sweepLeft m Δ t h = F
  | 0, F => by
    simp only [sweepLeft]
    exact measurable_const
  | t + 1, F => by
    classical
    have hP := (measurable_exists_looksGood m Δ t).comp (measurable_init (k := k) t)
    have hla : ∀ a : Fin k, Measurable fun h : History k (t + 1) ↦ (h (Fin.last t)).1 = a :=
      fun a ↦ measurableSet_setOfPred.1
        ((measurable_fst.comp (measurable_pi_apply (Fin.last t))) (measurableSet_singleton a))
    have heq : (fun h : History k (t + 1) ↦ sweepLeft m Δ (t + 1) h = F) = fun h ↦
        ∃ L : Finset (Fin k), ∃ a : Fin k,
          (sweepLeft m Δ t (Fin.init h) = L ∧ (h (Fin.last t)).1 = a) ∧
          ((L.Nonempty ∧ L.erase a = F) ∨ (¬L.Nonempty ∧
            (((∃ i, LooksGood m Δ (Fin.init h) i) ∧ ∅ = F) ∨
              (¬(∃ i, LooksGood m Δ (Fin.init h) i) ∧ univ.erase a = F)))) := by
      funext h
      apply propext
      rw [sweepLeft]
      constructor
      · intro hF
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        by_cases hL : (sweepLeft m Δ t (Fin.init h)).Nonempty
        · exact Or.inl ⟨hL, by rwa [ite_eq_left hL] at hF⟩
        · rw [ite_eq_right hL] at hF
          by_cases hG : ∃ i, LooksGood m Δ (Fin.init h) i
          · exact Or.inr ⟨hL, Or.inl ⟨hG, by rwa [ite_eq_left hG] at hF⟩⟩
          · exact Or.inr ⟨hL, Or.inr ⟨hG, by rwa [ite_eq_right hG] at hF⟩⟩
      · rintro ⟨L, a, ⟨rfl, rfl⟩, H⟩
        rcases H with ⟨hL, hF⟩ | ⟨hL, ⟨hG, hF⟩ | ⟨hG, hF⟩⟩
        · rw [ite_eq_left hL]
          exact hF
        · rw [ite_eq_right hL, ite_eq_left hG]
          exact hF
        · rw [ite_eq_right hL, ite_eq_right hG]
          exact hF
    rw [heq]
    exact Measurable.exists fun L ↦ Measurable.exists fun a ↦
      ((measurable_sweepLeft_eq m Δ t L).comp (measurable_init t) |>.and (hla a)).and
        ((measurable_const.and measurable_const).or (measurable_const.and
          ((hP.and measurable_const).or (hP.not.and measurable_const))))

/-- **For $k \ge 1$ arms, the rule that plays the first arm left in the current sweep, or else the
first arm that looks good, or else the arm $0$, is of the kind studied here and is measurable.** Let
$m$ and $\Delta$ be real numbers and let the $k$ arms be numbered $0, \dots, k - 1$; a history of
$t$ rounds lists the arm played and the reward received in each round. After a history, an arm looks
good when it has been played at least once and the mean of its rewards is at least $m - \Delta/2$.
The arms left in the current sweep after a history are defined round by round: before the first
round all the arms are left, as the first rounds form a sweep; after a round that plays an arm $a$,
if some arms were left before it, the same arms without $a$ are left; if none were left, none are
left when some arm looked good before the round, and otherwise a new sweep starts with $a$ and all
the arms other than $a$ are left. A deterministic policy, which chooses the arm of each round as a
function of the history of the earlier rounds, is of the kind studied here when, after every
history, it plays an arm left in the current sweep if there is one, and otherwise an arm that looks
good if there is one; any choice is allowed among these arms, and when no arm is left and none looks
good it may play any arm, which starts a sweep. For $k \ge 1$, consider the rule that plays the
smallest arm left in the current sweep if there is one, otherwise the smallest arm that looks good
if there is one, and otherwise the arm $0$. Then:

1. it is a policy of the kind studied here;
2. for every $t$, the arm it plays after a history of $t$ rounds is a measurable function of the
   history, for the product $\sigma$-algebra of the discrete $\sigma$-algebra on the arms and
   the Borel $\sigma$-algebra on the rewards.

Source: derived here. -/
theorem isKnownBestPolicy_knownBestArm [NeZero k] (m Δ : ℝ) :
    IsKnownBestPolicy m Δ (knownBestArm (k := k) m Δ) ∧
      ∀ t, Measurable (knownBestArm (k := k) m Δ t) := by
  classical
  refine ⟨fun t h ↦ ⟨fun hL ↦ ?_, fun hL hG ↦ ?_⟩, fun t ↦ ?_⟩
  · rw [knownBestArm, dite_eq_left hL]
    exact min'_mem _ _
  · have hL' : ¬(sweepLeft m Δ t h).Nonempty := by
      rw [hL]
      exact not_nonempty_empty
    have hG' : (univ.filter (LooksGood m Δ h)).Nonempty := by
      obtain ⟨i, hi⟩ := hG
      exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
    rw [knownBestArm, dite_eq_right hL', dite_eq_left hG']
    exact (mem_filter.1 (min'_mem _ hG')).2
  · refine measurable_to_countable' fun j ↦ measurableSet_setOfPred.2 ?_
    -- the arm chosen is a function of the arms left in the sweep and of the arms that look good
    have heq : (fun h : History k t ↦ knownBestArm m Δ t h = j) = fun h ↦
        ∃ F G : Finset (Fin k), (sweepLeft m Δ t h = F ∧ ∀ i, (LooksGood m Δ h i ↔ i ∈ G)) ∧
          (if hF : F.Nonempty then F.min' hF
            else if hG : G.Nonempty then G.min' hG else 0) = j := by
      funext h
      apply propext
      constructor
      · intro hj
        refine ⟨_, univ.filter (LooksGood m Δ h), ⟨rfl, fun i ↦ by simp⟩, ?_⟩
        rw [← hj, knownBestArm]
      · rintro ⟨F, G, ⟨rfl, hG⟩, hj⟩
        have hfG : univ.filter (LooksGood m Δ h) = G := by
          ext i
          simp [hG]
        subst hfG
        rw [← hj, knownBestArm]
    change Measurable fun h ↦ knownBestArm m Δ t h = j
    rw [heq]
    exact Measurable.exists fun F ↦ Measurable.exists fun G ↦
      ((measurable_sweepLeft_eq m Δ t F).and (Measurable.forall fun i ↦
        (measurable_looksGood m Δ t i).iff measurable_const)).and measurable_const

/-- **The bandit policy of the rule that sweeps the arms and otherwise plays arms that look good.**
Let the $k$ arms be numbered $0, \dots, k - 1$; a history of $t$ rounds lists the arm played and the
reward received in each round. For real numbers $m$ and $\Delta$, an arm looks good after a history
when it has been played at least once and the mean of its rewards is at least $m - \Delta/2$. The
arms left in the current sweep are defined round by round: before the first round all the arms are
left; after a round that plays an arm $a$, if some arms were left before it, the same arms without
$a$ are left; if none were left, none are left when some arm looked good before the round, and
otherwise all the arms other than $a$ are left, which starts a new sweep with $a$. For $k \ge 1$,
the policy plays in each round, with probability $1$, the smallest arm left in the current sweep if
there is one, otherwise the smallest arm that looks good if there is one, and otherwise the arm $0$.

Source: introduced here. -/
noncomputable def knownBestPolicy [NeZero k] (m Δ : ℝ) : Policy k where
  kernel t := Kernel.deterministic (knownBestArm m Δ t) ((isKnownBestPolicy_knownBestArm m Δ).2 t)
  isMarkovKernel_kernel t :=
    Kernel.isMarkovKernel_deterministic ((isKnownBestPolicy_knownBestArm m Δ).2 t)

/-! ### The run on a table of rewards -/

section Run

variable (m Δ : ℝ) (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)

-- The arms left in the sweep after `t` rounds of the run.
private noncomputable abbrev left (t : ℕ) : Finset (Fin k) := sweepLeft m Δ t (detRun f x t)

-- Round `u + 1` of the run plays an arm because it looks good, outside a sweep.
private def IsGoodRound (u : ℕ) : Prop :=
  left m Δ f x u = ∅ ∧ ∃ j, LooksGood m Δ (detRun f x u) j

-- Round `u + 1` of the run starts a new sweep.
private def IsStart (u : ℕ) : Prop :=
  left m Δ f x u = ∅ ∧ ¬∃ j, LooksGood m Δ (detRun f x u) j

open Classical in
-- The number of rounds among the first `t` that play the arm `j` in a sweep.
private noncomputable def sweepPlays (j : Fin k) (t : ℕ) : ℕ :=
  ∑ u ∈ range t, if f u (detRun f x u) = j ∧ ¬IsGoodRound m Δ f x u then 1 else 0

open Classical in
-- The number of rounds among the first `t` that play the arm `j` because it looks good.
private noncomputable def goodPlays (j : Fin k) (t : ℕ) : ℕ :=
  ∑ u ∈ range t, if f u (detRun f x u) = j ∧ IsGoodRound m Δ f x u then 1 else 0

open Classical in
-- One plus the number of sweeps started after the first round.
private noncomputable def sweeps (t : ℕ) : ℕ :=
  1 + ∑ u ∈ range t, if IsStart m Δ f x u then 1 else 0

open Classical in
-- The number of plays of an arm in the run is the number of rounds that choose it.
private theorem pullCount_detRun_eq (j : Fin k) (t : ℕ) :
    pullCount j (detRun f x t) = ∑ u ∈ range t, if f u (detRun f x u) = j then 1 else 0 := by
  induction t with
  | zero => simp [pullCount, detRun]
  | succ t ih => rw [detRun_succ, pullCount_snoc, ih, sum_range_succ]

open Classical in
-- The arms left in the sweep after one more round.
private theorem left_succ (t : ℕ) :
    left m Δ f x (t + 1) =
      if (left m Δ f x t).Nonempty then (left m Δ f x t).erase (f t (detRun f x t))
      else if ∃ j, LooksGood m Δ (detRun f x t) j then ∅
      else univ.erase (f t (detRun f x t)) := by
  simp only [left, detRun_succ]
  rw [sweepLeft, Fin.init_snoc, Fin.snoc_last]

-- The plays of an arm are its plays in sweeps and its plays because it looks good.
private theorem pullCount_eq_sweepPlays_add (j : Fin k) (t : ℕ) :
    pullCount j (detRun f x t) = sweepPlays m Δ f x j t + goodPlays m Δ f x j t := by
  classical
  rw [pullCount_detRun_eq, sweepPlays, goodPlays, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases hj : f u (detRun f x u) = j <;> by_cases hg : IsGoodRound m Δ f x u <;> simp [hj, hg]

-- For a policy of the method, every sweep started so far has played the arm `j` once, except the
-- current one if `j` is still left in it.
private theorem sweepPlays_add_ite (hf : IsKnownBestPolicy m Δ f) (j : Fin k) (t : ℕ) :
    sweepPlays m Δ f x j t + (if j ∈ left m Δ f x t then 1 else 0) = sweeps m Δ f x t := by
  classical
  induction t with
  | zero => simp [sweepPlays, sweeps, left, sweepLeft]
  | succ t ih =>
    rw [sweepPlays, sweeps, sum_range_succ, sum_range_succ, left_succ]
    rw [sweepPlays, sweeps] at ih
    set a := f t (detRun f x t)
    by_cases hL : (left m Δ f x t).Nonempty
    · have ha : a ∈ left m Δ f x t := (hf t _).1 hL
      have hng : ¬IsGoodRound m Δ f x t := fun h ↦ hL.ne_empty h.1
      have hns : ¬IsStart m Δ f x t := fun h ↦ hL.ne_empty h.1
      rw [ite_eq_left hL, ite_eq_right hns]
      by_cases hja : a = j
      · subst hja
        rw [ite_eq_left ⟨rfl, hng⟩, ite_eq_right (notMem_erase a _)]
        rw [ite_eq_left ha] at ih
        omega
      · have hmem : (j ∈ (left m Δ f x t).erase a) ↔ (j ∈ left m Δ f x t) := by
          rw [mem_erase]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨Ne.symm hja, h⟩⟩
        rw [ite_eq_right (fun h ↦ hja h.1)]
        by_cases hj : j ∈ left m Δ f x t
        · rw [ite_eq_left (hmem.2 hj)]
          rw [ite_eq_left hj] at ih
          omega
        · rw [ite_eq_right (fun h ↦ hj (hmem.1 h))]
          rw [ite_eq_right hj] at ih
          omega
    · have hL' : left m Δ f x t = ∅ := not_nonempty_iff_eq_empty.1 hL
      have hjL : j ∉ left m Δ f x t := by rw [hL']; exact notMem_empty j
      rw [ite_eq_right hjL] at ih
      rw [ite_eq_right hL]
      by_cases hG : ∃ i, LooksGood m Δ (detRun f x t) i
      · have hg : IsGoodRound m Δ f x t := ⟨hL', hG⟩
        have hns : ¬IsStart m Δ f x t := fun h ↦ h.2 hG
        rw [ite_eq_left hG, ite_eq_right (notMem_empty j), ite_eq_right (fun h ↦ h.2 hg),
          ite_eq_right hns]
        omega
      · have hng : ¬IsGoodRound m Δ f x t := fun h ↦ hG h.2
        have hs : IsStart m Δ f x t := ⟨hL', hG⟩
        rw [ite_eq_right hG, ite_eq_left hs]
        by_cases hja : a = j
        · subst hja
          rw [ite_eq_left ⟨rfl, hng⟩, ite_eq_right (notMem_erase a _)]
          omega
        · rw [ite_eq_right (fun h ↦ hja h.1), ite_eq_left (mem_erase.2 ⟨Ne.symm hja, mem_univ j⟩)]
          omega

-- A sum of `0`s and `1`s over the first rounds does not decrease with the number of rounds.
private theorem sum_range_ite_mono (p : ℕ → Prop) [DecidablePred p] {t t' : ℕ} (h : t ≤ t') :
    ∑ u ∈ range t, (if p u then 1 else 0) ≤ ∑ u ∈ range t', (if p u then 1 else 0) :=
  sum_le_sum_of_subset (range_subset_range.2 h)

-- An arm chosen in round `u + 1` has more plays after any later round.
private theorem pullCount_detRun_lt {j : Fin k} {u u' : ℕ} (hj : f u (detRun f x u) = j)
    (hu : u < u') : pullCount j (detRun f x u) < pullCount j (detRun f x u') := by
  classical
  rw [pullCount_detRun_eq, pullCount_detRun_eq]
  calc ∑ v ∈ range u, (if f v (detRun f x v) = j then 1 else 0)
      < ∑ v ∈ range (u + 1), (if f v (detRun f x v) = j then 1 else 0) := by
        rw [sum_range_succ, ite_eq_left hj]
        omega
    _ ≤ _ := sum_range_ite_mono _ hu

-- The mean of the rewards of an arm read off the run, after all its plays, is the mean of the
-- first entries of its stack.
private theorem histMean_detRun_pullCount (j : Fin k) (t : ℕ) :
    histMean (detRun f x t) (pullCount j (detRun f x t)) j =
      UCB.empMean (fun r ↦ x r j) (pullCount j (detRun f x t)) :=
  histMean_detRun f x le_rfl

-- The rounds that play the arm `i` because it looks good have different numbers of earlier plays
-- of `i`, each one a number at which the mean of the first entries of `i`'s stack is at least
-- `m - Δ / 2`.
private theorem goodPlays_le (hf : IsKnownBestPolicy m Δ f) (i : Fin k) (n : ℕ) :
    goodPlays m Δ f x i n ≤ #{s ∈ Ico 1 n | m - Δ / 2 ≤ UCB.empMean (fun r ↦ x r i) s} := by
  classical
  rw [goodPlays, ← card_filter]
  refine card_le_card_of_injOn (fun u ↦ pullCount i (detRun f x u)) (fun u hu ↦ ?_)
    (fun u hu u' hu' huu ↦ ?_)
  · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hu
    obtain ⟨hun, hfi, hL, hG⟩ := hu
    have hlg := (hf u (detRun f x u)).2 hL hG
    rw [hfi] at hlg
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨hlg.1, (pullCount_le i _).trans_lt hun⟩, ?_⟩
    rw [← histMean_detRun_pullCount]
    exact hlg.2
  · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hu hu'
    simp only at huu
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (pullCount_detRun_lt f x hu.2.1 h).ne huu
    · exact (pullCount_detRun_lt f x hu'.2.1 h).ne huu.symm

open Classical in
-- The sweeps started after the first round see different numbers of plays of any arm `a`, each
-- one a number at which the mean of the first entries of `a`'s stack is below `m - Δ / 2`.
private theorem card_isStart_le (hf : IsKnownBestPolicy m Δ f) (a : Fin k) (n : ℕ) :
    ∑ u ∈ range n, (if IsStart m Δ f x u then 1 else 0) ≤
      #{s ∈ Ico 1 n | UCB.empMean (fun r ↦ x r a) s < m - Δ / 2} := by
  classical
  -- at the start of a sweep, the plays of `a` in sweeps number the sweeps started before
  have hsw : ∀ u, IsStart m Δ f x u → sweepPlays m Δ f x a u = sweeps m Δ f x u := fun u hu ↦ by
    have := sweepPlays_add_ite m Δ f x hf a u
    rw [hu.1] at this
    simpa using this
  have hplays : ∀ u, IsStart m Δ f x u → sweeps m Δ f x u ≤ pullCount a (detRun f x u) :=
    fun u hu ↦ by rw [pullCount_eq_sweepPlays_add, hsw u hu]; omega
  rw [← card_filter]
  refine card_le_card_of_injOn (fun u ↦ pullCount a (detRun f x u)) (fun u hu ↦ ?_)
    (fun u hu u' hu' huu ↦ ?_)
  · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hu
    obtain ⟨hun, hs⟩ := hu
    have hpos : 0 < pullCount a (detRun f x u) :=
      lt_of_lt_of_le (by simp [sweeps]) (hplays u hs)
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨hpos, (pullCount_le a _).trans_lt hun⟩, ?_⟩
    have hng : ¬LooksGood m Δ (detRun f x u) a := fun h ↦ hs.2 ⟨a, h⟩
    rw [LooksGood, not_and, not_le] at hng
    rw [← histMean_detRun_pullCount]
    exact hng hpos
  · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hu hu'
    simp only at huu
    -- a later start sees one more sweep, hence one more play of `a`
    have key : ∀ {u u'}, IsStart m Δ f x u → IsStart m Δ f x u' → u < u' →
        pullCount a (detRun f x u) < pullCount a (detRun f x u') := by
      intro u u' hu hu' h
      have h1 : sweeps m Δ f x u + 1 ≤ sweeps m Δ f x u' := by
        have := sum_range_ite_mono (fun v ↦ IsStart m Δ f x v) (Nat.succ_le_of_lt h)
        rw [sum_range_succ, ite_eq_left hu] at this
        simp only [sweeps]
        omega
      have h2 : goodPlays m Δ f x a u ≤ goodPlays m Δ f x a u' :=
        sum_range_ite_mono _ h.le
      rw [pullCount_eq_sweepPlays_add, pullCount_eq_sweepPlays_add, hsw u hu, hsw u' hu']
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (key hu.2 hu'.2 h).ne huu
    · exact (key hu'.2 hu.2 h).ne huu.symm

end Run

/-- **On every table of rewards, an arm is played at most once, plus once for each number of
plays at which its own mean looks good, plus once for each number of plays at which the mean of a
reference arm does not.** Let $m$ and $\Delta$ be real numbers and let the $k$ arms be numbered
$0, \dots, k - 1$; a history of $t$ rounds lists the arm played and the reward received in each
round. After a history, an arm looks good when it has been played at least once and the mean of its
rewards is at least $m - \Delta/2$. The arms left in the current sweep after a history are defined
round by round: before the first round all the arms are left, as the first rounds form a sweep;
after a round that plays an arm $a$, if some arms were left before it, the same arms without $a$ are
left; if none were left, none are left when some arm looked good before the round, and otherwise a
new sweep starts with $a$ and all the arms other than $a$ are left. A deterministic policy, which
chooses the arm of each round as a function of the history of the earlier rounds, is of the kind
studied here when, after every history, it plays an arm left in the current sweep if there is one,
and otherwise an arm that looks good if there is one; any choice is allowed among these arms, and
when no arm is left and none looks good it may play any arm, which starts a sweep. The numbers $m$
and $\Delta$ are arbitrary here.

Let $f$ be a policy of this kind and $x = (x_{s,j})_{s \ge 0,\ 0 \le j \le k - 1}$ a table of
real rewards, $x_{s,j}$ being the reward of the $(s+1)$-th play of arm $j$. Let $H_n$ be the
history of the first $n$ rounds that $f$ produces on $x$: each round plays the arm $j$ that $f$
chooses after the earlier rounds and receives $x_{N,j}$, where $N$ is the number of earlier plays
of $j$. For an arm $j$ and $s \ge 1$ let
$\bar x_{j,s} = (x_{0,j} + \dots + x_{s-1,j})/s$ be the mean of its first $s$ rewards. For any
two arms $i$ and $a$ and every $n \ge 0$, the number $N_i(n)$ of plays of $i$ in $H_n$ satisfies

$$N_i(n) \le 1 + \#\{s : 1 \le s < n,\ \bar x_{i,s} \ge m - \Delta/2\} +
  \#\{s : 1 \le s < n,\ \bar x_{a,s} < m - \Delta/2\}.$$

Source: derived here. -/
theorem pullCount_detRun_le {m Δ : ℝ} {f : ∀ t, History k t → Fin k}
    (hf : IsKnownBestPolicy m Δ f) (x : ℕ → Fin k → ℝ) (i a : Fin k) (n : ℕ) :
    pullCount i (detRun f x n) ≤
      1 + #{s ∈ Ico 1 n | m - Δ / 2 ≤ UCB.empMean (fun r ↦ x r i) s} +
        #{s ∈ Ico 1 n | UCB.empMean (fun r ↦ x r a) s < m - Δ / 2} := by
  have h1 := pullCount_eq_sweepPlays_add m Δ f x i n
  have h2 := sweepPlays_add_ite m Δ f x hf i n
  have h3 := goodPlays_le m Δ f x hf i n
  have h4 := card_isStart_le m Δ f x hf a n
  simp only [sweeps] at h2
  split_ifs at h2 <;> omega

/-! ### Concentration on the stacks -/

section Concentration

variable {ν : StochasticBandit k}

-- Under the law of the stacks, the entries of an arm with rewards in `[0, 1]` lie in `[0, 1]`.
private theorem ae_entry_mem_Icc (hν : ∀ i, ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1) (s : ℕ)
    (i : Fin k) : ∀ᵐ x ∂UCB.stackLaw ν, x s i ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : Measurable fun x : ℕ → Fin k → ℝ ↦ x s i :=
    (measurable_pi_apply i).comp (measurable_pi_apply s)
  have h := hν i
  rw [← map_stack_apply ν s i] at h
  exact (ae_map_iff hm.aemeasurable measurableSet_Icc).1 h

-- The mean of the first `s` entries of a stack, written as a mean over `Fin s`.
private theorem empMean_eq_avg (x : ℕ → Fin k → ℝ) (i : Fin k) (s : ℕ) :
    UCB.empMean (fun r ↦ x r i) s = (1 / s : ℝ) * ∑ j : Fin s, x j i := by
  rw [UCB.empMean, Fin.sum_univ_eq_sum_range (fun j ↦ x j i) s, one_div_mul_eq_div]

-- The average of `s ≥ 1` copies of the mean of an arm under the law of the stacks.
private theorem avg_integral_entry (i : Fin k) {s : ℕ} (hs : 1 ≤ s) :
    (1 / s : ℝ) * ∑ j : Fin s, ∫ x, x j i ∂UCB.stackLaw ν = ν.mean i := by
  simp only [UCB.stackLaw, integral_stack_apply, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (s : ℝ) ≠ 0 := by positivity
  field_simp

-- Hoeffding's inequality for the mean of the first `s ≥ 1` entries of a stack, upper tail.
private theorem measureReal_le_empMean_le (hν : ∀ i, ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin k) {b d : ℝ} (hd : 0 ≤ d) (hb : ν.mean i + d ≤ b) {s : ℕ} (hs : 1 ≤ s) :
    (UCB.stackLaw ν).real {x | b ≤ UCB.empMean (fun r ↦ x r i) s} ≤
      Real.exp (-(2 * s * d ^ 2)) := by
  have h := measureReal_avg_sub_ge_le (iIndepFun_stack_fin (ν := ν) s i)
    (fun j ↦ ((measurable_pi_apply i).comp (measurable_pi_apply (j : ℕ))).aemeasurable)
    (fun j ↦ ae_entry_mem_Icc hν j i) hd
  rw [avg_integral_entry i hs] at h
  refine (measureReal_mono fun x hx ↦ ?_).trans (h.trans_eq (by norm_num))
  simp only [Set.mem_ofPred_eq, empMean_eq_avg] at hx ⊢
  linarith

-- Hoeffding's inequality for the mean of the first `s ≥ 1` entries of a stack, lower tail.
private theorem measureReal_empMean_lt_le (hν : ∀ i, ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin k) {b d : ℝ} (hd : 0 ≤ d) (hb : b ≤ ν.mean i - d) {s : ℕ} (hs : 1 ≤ s) :
    (UCB.stackLaw ν).real {x | UCB.empMean (fun r ↦ x r i) s < b} ≤
      Real.exp (-(2 * s * d ^ 2)) := by
  have h := measureReal_avg_sub_le_neg_le (iIndepFun_stack_fin (ν := ν) s i)
    (fun j ↦ ((measurable_pi_apply i).comp (measurable_pi_apply (j : ℕ))).aemeasurable)
    (fun j ↦ ae_entry_mem_Icc hν j i) hd
  rw [avg_integral_entry i hs] at h
  refine (measureReal_mono fun x hx ↦ ?_).trans (h.trans_eq (by norm_num))
  simp only [Set.mem_ofPred_eq, empMean_eq_avg] at hx ⊢
  linarith

-- The sum of `exp (-s y)` over `s ≥ 1` is at most `1 / y`.
private theorem sum_exp_neg_le {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∑ s ∈ Ico 1 n, Real.exp (-(s * y)) ≤ 1 / y := by
  set r := Real.exp (-y)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hsum : ∑ s ∈ Ico 1 n, Real.exp (-(s * y)) = ∑ s ∈ Ico 1 n, r ^ s := by
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hsum]
  refine (geom_sum_Ico_le_of_lt_one hr0 hr1).trans ?_
  -- `r (1 + y) ≤ 1` as `1 + y ≤ exp y`
  have hry : r * (1 + y) ≤ 1 := by
    have h := Real.add_one_le_exp y
    calc r * (1 + y) ≤ r * Real.exp y := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [pow_one, div_le_div_iff₀ (by linarith) hy]
  linarith

end Concentration

/-- **For rewards in $[0, 1]$, when the best value and a lower bound $\Delta > 0$ of the gaps are
known, every arm that is not best is played at most $1 + 4/\Delta^2$ times on average at every
horizon, so the regret stays bounded.** Let $\nu = (P_0, \dots, P_{k-1})$ be a stochastic bandit
with $k \ge 1$ arms whose rewards lie in $[0, 1]$ almost surely, with means $\mu_i$ and largest mean
$\mu^* = \max_i \mu_i$, and let $\Delta > 0$ be a lower bound of the gaps: $\mu_i \le \mu^* -
\Delta$ for every arm $i$ with $\mu_i < \mu^*$; several arms may have the mean $\mu^*$. An arm looks
good after a history when it has been played at least once and the mean of its rewards is at least
$\mu^* - \Delta/2$. The arms left in the current sweep are defined round by round: before the first
round all the arms are left; after a round that plays an arm $a$, if some arms were left before it,
the same arms without $a$ are left; if none were left, none are left when some arm looked good
before the round, and otherwise a new sweep starts with $a$ and all the arms other than $a$ are
left. Let $f$ be a deterministic policy that, after every history, plays an arm left in the current
sweep if there is one, and otherwise an arm that looks good if there is one, with any choice among
these arms and any arm when no arm is left and none looks good, and whose choice after $t$ rounds is
a measurable function of the history for every $t$. Let $\pi$ be the policy that plays $f$. Then,
under the canonical bandit model of $\nu$ and $\pi$:

1. for every arm $i$ with $\mu_i < \mu^*$ and every horizon $n \ge 0$, the expected number of
   plays of $i$ in the first $n$ rounds is at most $1 + 4/\Delta^2$;
2. for every horizon $n \ge 0$, the regret
   $R_n = n \mu^* - \mathbb{E}[\text{total reward of the first } n \text{ rounds}]$ satisfies
   $R_n \le \sum_i (\mu^* - \mu_i)(1 + 4/\Delta^2)$.

Source: for two arms with $1$-sub-Gaussian rewards, writing $g$ for the actual gap and $\Delta$ for
the known lower bound, the comparison here concerns the matched case $g = \Delta$, with a regret at
most $\Delta + 16/\Delta$ for another rule that knows the best mean; see S. Bubeck, V. Perchet and
P. Rigollet, *Bounded regret in stochastic multi-armed bandits*, COLT 2013, arXiv:1302.1611, Section
2, Theorem 1 (not read; unverified). A version for $k$ arms that sweeps the arms is remarked
after it, without proof (not read; unverified). Derived here: the statement for $k$ arms, the
policies that sweep the arms and the bound $1 + 4/\Delta^2$, with their proofs. -/
theorem integral_pullCount_le_and_regret_le [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ i, ν.mean i < ν.maxMean → ν.mean i ≤ ν.maxMean - Δ)
    {f : ∀ t, History k t → Fin k} (hfm : ∀ t, Measurable (f t))
    (hf : IsKnownBestPolicy ν.maxMean Δ f) {π : Policy k}
    (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hfm t)) :
    (∀ i, ν.mean i < ν.maxMean → ∀ n,
      ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n ≤ 1 + 4 / Δ ^ 2) ∧
    ∀ n, regret ν π n ≤ ∑ i, (ν.maxMean - ν.mean i) * (1 + 4 / Δ ^ 2) := by
  -- rewards in `[0, 1]` have finite means
  have hfin : ν.HasFiniteMeans := fun i ↦
    Integrable.of_bound aestronglyMeasurable_id 1 ((hν i).mono fun r hr ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hr.1], hr.2⟩)
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  have hcount : ∀ i, ν.mean i < ν.maxMean → ∀ n,
      ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n ≤ 1 + 4 / Δ ^ 2 := by
    intro i hi n
    set A : ℕ → Set (ℕ → Fin k → ℝ) :=
      fun s ↦ {x | ν.maxMean - Δ / 2 ≤ UCB.empMean (fun r ↦ x r i) s} with hA
    set B : ℕ → Set (ℕ → Fin k → ℝ) :=
      fun s ↦ {x | UCB.empMean (fun r ↦ x r a) s < ν.maxMean - Δ / 2} with hB
    have hAm : ∀ s, MeasurableSet (A s) := fun s ↦
      measurableSet_le measurable_const (UCB.measurable_empMean_entry i s)
    have hBm : ∀ s, MeasurableSet (B s) := fun s ↦
      measurableSet_lt (UCB.measurable_empMean_entry a s) measurable_const
    -- the tails of Hoeffding's inequality at the margin `Δ / 2`
    have hexp : ∀ s : ℕ, Real.exp (-(2 * s * (Δ / 2) ^ 2)) = Real.exp (-(s * (Δ ^ 2 / 2))) :=
      fun s ↦ by ring_nf
    have hPA : ∀ s ∈ Ico 1 n, (UCB.stackLaw ν).real (A s) ≤ Real.exp (-(s * (Δ ^ 2 / 2))) :=
      fun s hs ↦ (hexp s) ▸ measureReal_le_empMean_le hν i (by positivity)
        (by linarith [hgap i hi]) (mem_Ico.1 hs).1
    have hPB : ∀ s ∈ Ico 1 n, (UCB.stackLaw ν).real (B s) ≤ Real.exp (-(s * (Δ ^ 2 / 2))) :=
      fun s hs ↦ (hexp s) ▸ measureReal_empMean_lt_le hν a (by positivity)
        (by rw [ha]) (mem_Ico.1 hs).1
    -- the pathwise bound, with indicators
    have hind : ∀ (p : ℕ → Prop) [DecidablePred p] (S : ℕ → Set (ℕ → Fin k → ℝ))
        (x : ℕ → Fin k → ℝ), (∀ s, x ∈ S s ↔ p s) →
        ((#{s ∈ Ico 1 n | p s} : ℕ) : ℝ) = ∑ s ∈ Ico 1 n, (S s).indicator 1 x := by
      intro p _ S x hS
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      by_cases hx : p s
      · rw [Set.indicator_of_mem ((hS s).2 hx)]
        simp [hx]
      · rw [Set.indicator_of_notMem (fun h ↦ hx ((hS s).1 h))]
        simp [hx]
    set F : (ℕ → Fin k → ℝ) → ℝ := fun x ↦ 1 + ∑ s ∈ Ico 1 n, (A s).indicator 1 x +
      ∑ s ∈ Ico 1 n, (B s).indicator 1 x with hF
    have hpath : ∀ x, (pullCount i (detRun f x n) : ℝ) ≤ F x := fun x ↦ by
      have h := pullCount_detRun_le hf x i a n
      have h' : (pullCount i (detRun f x n) : ℝ) ≤
          1 + ((#{s ∈ Ico 1 n | ν.maxMean - Δ / 2 ≤ UCB.empMean (fun r ↦ x r i) s} : ℕ) : ℝ) +
            ((#{s ∈ Ico 1 n | UCB.empMean (fun r ↦ x r a) s < ν.maxMean - Δ / 2} : ℕ) : ℝ) := by
        exact_mod_cast h
      rw [hind (fun s ↦ ν.maxMean - Δ / 2 ≤ UCB.empMean (fun r ↦ x r i) s) A x fun s ↦ Iff.rfl,
        hind (fun s ↦ UCB.empMean (fun r ↦ x r a) s < ν.maxMean - Δ / 2) B x
          fun s ↦ Iff.rfl] at h'
      exact h'
    have hIA : ∀ s, Integrable ((A s).indicator (1 : (ℕ → Fin k → ℝ) → ℝ)) (UCB.stackLaw ν) :=
      fun s ↦ (integrable_const (1 : ℝ)).indicator (hAm s)
    have hIB : ∀ s, Integrable ((B s).indicator (1 : (ℕ → Fin k → ℝ) → ℝ)) (UCB.stackLaw ν) :=
      fun s ↦ (integrable_const (1 : ℝ)).indicator (hBm s)
    have hSA : Integrable (fun x ↦ ∑ s ∈ Ico 1 n, (A s).indicator (1 : (ℕ → Fin k → ℝ) → ℝ) x)
        (UCB.stackLaw ν) := integrable_finsetSum _ fun s _ ↦ hIA s
    have hSB : Integrable (fun x ↦ ∑ s ∈ Ico 1 n, (B s).indicator (1 : (ℕ → Fin k → ℝ) → ℝ) x)
        (UCB.stackLaw ν) := integrable_finsetSum _ fun s _ ↦ hIB s
    have h1A : Integrable (fun x ↦ 1 + ∑ s ∈ Ico 1 n, (A s).indicator (1 : (ℕ → Fin k → ℝ) → ℝ) x)
        (UCB.stackLaw ν) := (integrable_const _).add hSA
    have hFint : Integrable F (UCB.stackLaw ν) := h1A.add hSB
    have hFeq : ∫ x, F x ∂UCB.stackLaw ν = 1 + ∑ s ∈ Ico 1 n, (UCB.stackLaw ν).real (A s) +
        ∑ s ∈ Ico 1 n, (UCB.stackLaw ν).real (B s) := by
      simp only [hF]
      rw [integral_add h1A hSB, integral_add (integrable_const _) hSA,
        integral_const, probReal_univ, one_smul, integral_finsetSum _ fun s _ ↦ hIA s,
        integral_finsetSum _ fun s _ ↦ hIB s]
      rw [sum_congr rfl fun s _ ↦ integral_indicator_one (hAm s),
        sum_congr rfl fun s _ ↦ integral_indicator_one (hBm s)]
    have hmeasT : Measurable fun x : ℕ → Fin k → ℝ ↦ (pullCount i (detRun f x n) : ℝ) :=
      (measurable_of_countable Nat.cast).comp ((measurable_pullCount i).comp
        (measurable_detRun hfm n))
    have hTint : Integrable (fun x : ℕ → Fin k → ℝ ↦ (pullCount i (detRun f x n) : ℝ))
        (UCB.stackLaw ν) :=
      (integrable_const (n : ℝ)).mono' hmeasT.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast pullCount_le i _)
    have hy : 0 < Δ ^ 2 / 2 := by positivity
    rw [integral_canonicalLaw_eq_integral_detRun ν π hfm hπ n (g := fun h ↦ (pullCount i h : ℝ))
      ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))]
    calc ∫ x, (pullCount i (detRun f x n) : ℝ) ∂UCB.stackLaw ν
        ≤ ∫ x, F x ∂UCB.stackLaw ν := integral_mono hTint hFint hpath
      _ ≤ 1 + ∑ s ∈ Ico 1 n, Real.exp (-(s * (Δ ^ 2 / 2))) +
          ∑ s ∈ Ico 1 n, Real.exp (-(s * (Δ ^ 2 / 2))) := by
          rw [hFeq]
          gcongr with s hs s hs
          · exact hPA s hs
          · exact hPB s hs
      _ ≤ 1 + 1 / (Δ ^ 2 / 2) + 1 / (Δ ^ 2 / 2) := by
          gcongr <;> exact sum_exp_neg_le hy n
      _ = 1 + 4 / Δ ^ 2 := by
          field_simp
          ring
  refine ⟨hcount, fun n ↦ ?_⟩
  rw [regret_eq_sum_sub_mul_integral_pullCount ν π hfin n]
  refine sum_le_sum fun i _ ↦ ?_
  rcases (ν.mean_le_maxMean i).lt_or_eq with hi | hi
  · exact mul_le_mul_of_nonneg_left (hcount i hi n) (by linarith)
  · rw [hi, sub_self, zero_mul, zero_mul]

end Cslib.MachineLearning.Bandit.KnownBestValue
