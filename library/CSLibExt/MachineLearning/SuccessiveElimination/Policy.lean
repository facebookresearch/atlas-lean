/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SuccessiveElimination.Phases
public import CSLibExt.MachineLearning.UCB.Basic

/-!
# Successive elimination as a policy of the canonical bandit model

Successive elimination (E. Even-Dar, S. Mannor and Y. Mansour, J. Mach. Learn. Res. 7 (2006),
Section 3.1, Algorithm 3, p. 1086) proceeds in phases: in each phase it samples every arm that is
still in play once, then discards each arm whose empirical mean is below the largest empirical
mean of the arms in play by at least twice a radius, and it stops when one arm is left. This
module writes it as a deterministic policy of the canonical stochastic bandit model
(`Bandit.Policy`), round by round: the arms in play are sampled in increasing order, and once at
most one arm is left the policy plays that arm in every later round.

## Main definitions

* `schedulePos A t`, `scheduleArm A t`: the phase of round `t` in the schedule of the sets of arms
  `A s`, its index in that phase, and the arm played.
* `seArm r h`: the arm successive elimination with radii `r` plays after the history `h`: the
  schedule of the sets `active (histMean h) r` of `SuccessiveElimination.Phases`, for the means
  `Bandit.histMean` read off the history.
* `sePolicy r`: successive elimination as a policy of the canonical bandit model.
* `seRun r x n`: its history of `n` rounds on the reward stacks `x`.
* `sePhase r h`, `IsStopped r h`, `seSamples r h`: the phase of the round after the history `h`,
  whether at most one arm is in play in it, and the number of samples drawn before it.

## Main statements

* `measurable_seArm`, `measurableSet_isStopped`, `measurable_seSamples`: these are measurable
  functions of the history; `sePolicy_kernel`: the kernels of the policy are point masses.
* `seArm_seRun`: on reward stacks `x`, the run of the policy plays the schedule of the sets
  `active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r` of the means of the stacks.
* `seArm_seRun_phase`: in phase `s` the run plays the arms in play in increasing order.
* `pullCount_seRun_samplesThrough`, `pullCount_rewardSum_seRun_samplesThrough`: at the start of
  phase `s`, after `samplesThrough` rounds, the run has played every arm once in each earlier phase
  in which it was in play (`armSamplesThrough`), so an arm in play in all of them `s` times, with
  the first `s` entries of its stack as rewards;
  `pullCount_seRun_samplesThrough_of_card_le_one`: the same count at a phase with at most one arm
  in play.
* `isStopped_seRun`, `isStopped_seRun_iff`: after `n` rounds the run has stopped exactly when some
  phase `c` with at most one arm in play has `samplesThrough` at most `n`; it has then drawn
  `samplesThrough` samples of phase `c` and plays the arm left in phase `c`.

## Conventions

Arms and rounds are counted from `0`, as in `Bandit.History`. Phases are counted from `0`: phase
`s` samples the arms of `active q r s`, after which each of them has been sampled `s + 1` times,
and `active q r (s + 1)` uses the means `q (s + 1)` and the radius `r (s + 1)`. An arm `i` is
discarded after phase `s` when `q (s + 1) j - q (s + 1) i ≥ 2 r (s + 1)` for some arm `j` in play,
so a gap equal to the threshold discards. The rounds after the stop replay the arm left; they are
not samples, and `seSamples` and `samplesThrough` do not count them. If no arm is left, which
needs a radius `≤ 0`, the policy plays arm `0`.

## References

* E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
  Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
  1079–1105: Section 2.1, p. 1082; Section 3.1, Algorithm 3, p. 1086; Theorem 8, pp. 1086–1087,
  and its proof, p. 1087. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit

namespace Cslib.MachineLearning.SuccessiveElimination

variable {k : ℕ}

/-! ### Arms in play -/

/- The arms in play after `s` phases depend only on the estimates `q (u + 1) i` of the arms `i` in
play after `u < s` phases. -/
private theorem active_congr {q q' : ℕ → Fin k → ℝ} (r : ℕ → ℝ) {s : ℕ}
    (h : ∀ u < s, ∀ i ∈ active q r u, q' (u + 1) i = q (u + 1) i) :
    active q' r s = active q r s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [active_succ, active_succ, ih fun u hu ↦ h u (Nat.lt_succ_of_lt hu)]
    refine filter_congr fun i hi ↦ forall₂_congr fun j hj ↦ ?_
    rw [h s (Nat.lt_succ_self s) i hi, h s (Nat.lt_succ_self s) j hj]

/-! ### The schedule of the phases -/

/-- **Position of a round in the schedule of successive elimination.** Let $k \in \mathbb{N}$ and
let $(A_s)_{s \ge 0}$ be sets of arms in $\{0, \dots, k - 1\}$. Group the rounds
$0, 1, 2, \dots$ into consecutive phases, starting with phase $0$: a phase $s$ with
$|A_s| \ge 2$ consists of $|A_s|$ consecutive rounds, of indices $0, \dots, |A_s| - 1$ in the
phase, and is followed by phase $s + 1$; a phase $s$ with $|A_s| \le 1$ never ends, and all its
rounds have index $0$. The value at round $t$ is the pair $(s, j)$ of the phase $s$ of round $t$
and its index $j$ in that phase.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm still in play once in each pass
of its loop, and stops when one arm is left); the source does not state an order of the samples
within a pass or what follows the stop: this schedule of single samples, and the phase that never
ends, are introduced here. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, the sets are `A : ℕ → Finset (Fin k)` and the value is the pair `(s, j)`. -/
def schedulePos (A : ℕ → Finset (Fin k)) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    if 1 < (A (schedulePos A t).1).card then
      if (schedulePos A t).2 + 1 < (A (schedulePos A t).1).card then
        ((schedulePos A t).1, (schedulePos A t).2 + 1)
      else ((schedulePos A t).1 + 1, 0)
    else schedulePos A t

private theorem schedulePos_zero (A : ℕ → Finset (Fin k)) : schedulePos A 0 = (0, 0) := rfl

private theorem schedulePos_succ (A : ℕ → Finset (Fin k)) (t : ℕ) :
    schedulePos A (t + 1) =
      if 1 < (A (schedulePos A t).1).card then
        if (schedulePos A t).2 + 1 < (A (schedulePos A t).1).card then
          ((schedulePos A t).1, (schedulePos A t).2 + 1)
        else ((schedulePos A t).1 + 1, 0)
      else schedulePos A t := rfl

/-- **Arm of a round in the schedule of successive elimination.** Let $k \ge 1$ and let
$(A_s)_{s \ge 0}$ be sets of arms in $\{0, \dots, k - 1\}$. Group the rounds $0, 1, 2, \dots$
into consecutive phases, starting with phase $0$: a phase $s$ with $|A_s| \ge 2$ consists of
$|A_s|$ consecutive rounds, of indices $0, \dots, |A_s| - 1$ in the phase, and is followed by
phase $s + 1$; a phase $s$ with $|A_s| \le 1$ never ends, and all its rounds have index $0$. The
arm of a round of index $j$ in phase $s$ is the $(j + 1)$-th smallest arm of $A_s$, or arm $0$ if
$A_s$ has at most $j$ arms.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm still in play once in each pass
of its loop, and stops when one arm is left); the source does not state an order of the samples
within a pass or what is played after the stop: the increasing order, and the replay of the arm
left after the stop, are introduced here. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, the arm of round `t` is the entry `j` of `(A s).sort`, with default `0`, where
`(s, j) = schedulePos A t`. -/
def scheduleArm [NeZero k] (A : ℕ → Finset (Fin k)) (t : ℕ) : Fin k :=
  (A (schedulePos A t).1).sort.getD (schedulePos A t).2 0

private theorem schedulePos_fst_le_succ (A : ℕ → Finset (Fin k)) (t : ℕ) :
    (schedulePos A t).1 ≤ (schedulePos A (t + 1)).1 := by
  rw [schedulePos_succ]
  split_ifs
  · exact le_rfl
  · exact Nat.le_succ _
  · exact le_rfl

private theorem schedulePos_fst_le (A : ℕ → Finset (Fin k)) : ∀ t, (schedulePos A t).1 ≤ t
  | 0 => le_rfl
  | t + 1 => by
    have := schedulePos_fst_le A t
    rw [schedulePos_succ]
    split_ifs
    · exact this.trans (Nat.le_succ t)
    · exact Nat.succ_le_succ this
    · exact this.trans (Nat.le_succ t)

/- The position of round `t` depends only on the sets `A s` of the phases up to its own. -/
private theorem schedulePos_congr {A A' : ℕ → Finset (Fin k)} :
    ∀ {t : ℕ}, (∀ s ≤ (schedulePos A t).1, A' s = A s) → schedulePos A' t = schedulePos A t
  | 0, _ => rfl
  | t + 1, H => by
    have H' : ∀ s ≤ (schedulePos A t).1, A' s = A s :=
      fun s hs ↦ H s (hs.trans (schedulePos_fst_le_succ A t))
    rw [schedulePos_succ, schedulePos_succ, schedulePos_congr H', H' _ le_rfl]

private theorem scheduleArm_congr [NeZero k] {A A' : ℕ → Finset (Fin k)} {t : ℕ}
    (H : ∀ s ≤ (schedulePos A t).1, A' s = A s) : scheduleArm A' t = scheduleArm A t := by
  rw [scheduleArm, scheduleArm, schedulePos_congr H, H _ le_rfl]

/- Round `t` is in a phase `s` all of whose earlier phases have at least two arms; if phase `s`
has at least two arms, round `t` is the round of index `j` after the rounds of the earlier phases,
`j < #(A s)`; otherwise `j = 0` and round `t` comes after the rounds of the earlier phases. -/
private theorem schedulePos_spec (A : ℕ → Finset (Fin k)) : ∀ t,
    (∀ u < (schedulePos A t).1, 1 < (A u).card) ∧
    (1 < (A (schedulePos A t).1).card →
      t = ∑ u ∈ range (schedulePos A t).1, (A u).card + (schedulePos A t).2 ∧
        (schedulePos A t).2 < (A (schedulePos A t).1).card) ∧
    (¬ 1 < (A (schedulePos A t).1).card →
      (schedulePos A t).2 = 0 ∧ ∑ u ∈ range (schedulePos A t).1, (A u).card ≤ t)
  | 0 => by
    simp only [schedulePos_zero]
    exact ⟨fun u hu ↦ absurd hu (Nat.not_lt_zero u), fun hc ↦ ⟨by simp, by omega⟩,
      fun _ ↦ ⟨by simp, by simp⟩⟩
  | t + 1 => by
    obtain ⟨h1, h2, h3⟩ := schedulePos_spec A t
    rcases hp : schedulePos A t with ⟨P, j⟩
    rw [hp] at h1 h2 h3
    simp only at h1 h2 h3
    rw [schedulePos_succ, hp]
    by_cases hc : 1 < (A P).card
    · obtain ⟨ht, hj⟩ := h2 hc
      by_cases hj' : j + 1 < (A P).card
      · rw [ite_eq_left hc, ite_eq_left hj']
        dsimp only
        exact ⟨h1, fun _ ↦ ⟨by omega, hj'⟩, fun h ↦ absurd hc h⟩
      · rw [ite_eq_left hc, ite_eq_right hj']
        dsimp only
        have hsum : ∑ u ∈ range (P + 1), (A u).card = t + 1 := by
          rw [sum_range_succ]; omega
        refine ⟨fun u hu ↦ ?_, fun hc' ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨rfl, by omega⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
        · exact h1 u hu
        · exact hc
    · rw [ite_eq_right hc]
      dsimp only
      obtain ⟨hj, hs⟩ := h3 hc
      exact ⟨h1, fun h ↦ absurd h hc, fun _ ↦ ⟨hj, by omega⟩⟩

private theorem schedulePos_start_add (A : ℕ → Finset (Fin k)) {s : ℕ}
    (hs : schedulePos A (∑ u ∈ range s, (A u).card) = (s, 0)) (hc : 1 < (A s).card) :
    ∀ j < (A s).card, schedulePos A (∑ u ∈ range s, (A u).card + j) = (s, j)
  | 0, _ => hs
  | j + 1, hj => by
    rw [← add_assoc, schedulePos_succ, schedulePos_start_add A hs hc j (by omega)]
    simp [hc, hj]

/- If every phase before phase `s` has at least two arms, phase `s` starts at the round
`∑_{u < s} #(A u)`. -/
private theorem schedulePos_start (A : ℕ → Finset (Fin k)) :
    ∀ {s : ℕ}, (∀ u < s, 1 < (A u).card) → schedulePos A (∑ u ∈ range s, (A u).card) = (s, 0)
  | 0, _ => by simp [schedulePos_zero]
  | s + 1, hs => by
    have hc : 1 < (A s).card := hs s (Nat.lt_succ_self s)
    have h0 := schedulePos_start A fun u hu ↦ hs u (Nat.lt_succ_of_lt hu)
    have hlast := schedulePos_start_add A h0 hc ((A s).card - 1) (by omega)
    have hne : ¬ ((A s).card - 1 + 1 < (A s).card) := by omega
    rw [sum_range_succ, show ∑ u ∈ range s, (A u).card + (A s).card =
      ∑ u ∈ range s, (A u).card + ((A s).card - 1) + 1 by omega, schedulePos_succ, hlast]
    simp [hc, hne]

private theorem schedulePos_phase (A : ℕ → Finset (Fin k)) {s : ℕ} (hs : ∀ u < s, 1 < (A u).card)
    (hc : 1 < (A s).card) {j : ℕ} (hj : j < (A s).card) :
    schedulePos A (∑ u ∈ range s, (A u).card + j) = (s, j) :=
  schedulePos_start_add A (schedulePos_start A hs) hc j hj

private theorem schedulePos_of_stop (A : ℕ → Finset (Fin k)) {s : ℕ} (hs : ∀ u < s, 1 < (A u).card)
    (hstop : ¬ 1 < (A s).card) {t : ℕ} (ht : ∑ u ∈ range s, (A u).card ≤ t) :
    schedulePos A t = (s, 0) := by
  induction t, ht using Nat.le_induction with
  | base => exact schedulePos_start A hs
  | succ t _ ih => rw [schedulePos_succ, ih]; simp [hstop]

private theorem sum_range_getD_eq {l : List (Fin k)} (hl : l.Nodup) (d i : Fin k) :
    ∑ j ∈ range l.length, (if l.getD j d = i then 1 else 0) = if i ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih hl.2]
    simp only [List.mem_cons]
    by_cases ha : a = i
    · subst ha
      simp [hl.1]
    · simp [ha, Ne.symm ha]

/- If every phase before phase `s` has at least two arms, then in the rounds before phase `s`
each arm `i` is played once in each phase `u < s` with `i ∈ A u`. -/
private theorem sum_scheduleArm_start [NeZero k] (A : ℕ → Finset (Fin k)) (i : Fin k) :
    ∀ {s : ℕ}, (∀ u < s, 1 < (A u).card) →
      ∑ t ∈ range (∑ u ∈ range s, (A u).card), (if scheduleArm A t = i then 1 else 0) =
        ∑ u ∈ range s, (if i ∈ A u then 1 else 0)
  | 0, _ => by simp
  | s + 1, hs => by
    have hc := hs s (Nat.lt_succ_self s)
    have hs' : ∀ u < s, 1 < (A u).card := fun u hu ↦ hs u (Nat.lt_succ_of_lt hu)
    rw [sum_range_succ (fun u ↦ (A u).card), sum_range_add, sum_scheduleArm_start A i hs',
      sum_range_succ (fun u ↦ if i ∈ A u then 1 else 0)]
    congr 1
    calc ∑ j ∈ range (A s).card,
          (if scheduleArm A (∑ u ∈ range s, (A u).card + j) = i then 1 else 0)
        = ∑ j ∈ range (A s).sort.length, (if (A s).sort.getD j 0 = i then 1 else 0) := by
          rw [length_sort]
          refine sum_congr rfl fun j hj ↦ ?_
          rw [scheduleArm, schedulePos_phase A hs' hc (mem_range.1 hj)]
      _ = if i ∈ A s then 1 else 0 := by
          rw [sum_range_getD_eq (sort_nodup _ _)]
          simp only [mem_sort]

/-! ### The policy -/

/-- **Arm chosen by successive elimination.** Let $k \ge 1$ and let $(r_s)_{s \ge 1}$ be real
numbers, the radii. Consider a history of $t$ rounds of a $k$-armed bandit, with arms
$0, \dots, k - 1$. For each arm $i$ and each $s \ge 1$, let $\hat\mu_i(s)$ be the mean of the
rewards of the first $s$ rounds of the history in which arm $i$ is played, a missing reward
counting as $0$. Let $S_0 = \{0, \dots, k - 1\}$ and, for $s \ge 0$, let $S_{s+1}$ be the set of
the arms $i \in S_s$ with $\hat\mu_j(s + 1) - \hat\mu_i(s + 1) < 2 r_{s+1}$ for every
$j \in S_s$. Schedule the rounds $1, 2, \dots$ in phases $s = 0, 1, \dots$: while
$|S_s| \ge 2$, phase $s$ has $|S_s|$ rounds, which play the arms of $S_s$ once each in increasing
order; the first phase $s$ with $|S_s| \le 1$ never ends, and all its rounds play the arm of
$S_s$, or arm $0$ if $S_s$ is empty. The arm chosen after the history is the arm this schedule
plays in round $t + 1$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 2.1, p. 1082 (an algorithm chooses the arm of time step $t$ from the actions
and rewards up to time $t - 1$) and Section 3.1, Algorithm 3, p. 1086 (states the algorithm for
the radii $\alpha_t = \sqrt{\ln(c n t^2 / \delta) / t}$, for $n$ arms, a constant $c$ and
$\delta > 0$, sampling every arm still in play once in each pass of its loop, removing an arm $a$
when $\hat p^t_{\max} - \hat p^t_a \ge 2 \alpha_t$, and stopping when one arm is left); the source
does not state the order of the samples within a pass or what is played after it stops: the
increasing order and the replay of the last arm are introduced here. Copy read: the publisher's
PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, arms are `Fin k` and rounds are counted from `0`: applied to a history of $t$ rounds,
`seArm r h` chooses the arm of round $t + 1$, $\hat\mu_i(s)$ is `histMean h s i`, $S_s$ is
`active (histMean h) r s`, and the arm is `scheduleArm (active (histMean h) r) t`. -/
noncomputable def seArm [NeZero k] (r : ℕ → ℝ) {t : ℕ} (h : History k t) : Fin k :=
  scheduleArm (active (histMean h) r) t

private theorem measurable_mem_active_histMean (r : ℕ → ℝ) {t : ℕ} :
    ∀ (s : ℕ) (i : Fin k), Measurable fun h : History k t ↦ i ∈ active (histMean h) r s
  | 0, i => by simp only [active_zero, mem_univ]; exact measurable_const
  | s + 1, i => by
    simp only [mem_active_succ]
    refine (measurable_mem_active_histMean r s i).and (Measurable.forall fun j ↦
      (measurable_mem_active_histMean r s j).imp ?_)
    exact measurableSet_setOfPred.1 (measurableSet_lt
      ((measurable_histMean (s + 1) j).sub (measurable_histMean (s + 1) i)) measurable_const)

/- A property of the arms in play read off a history of `t` rounds that depends only on the sets
of the phases up to `t` is a measurable property of the history. -/
private theorem measurableSet_active_histMean (r : ℕ → ℝ) {t : ℕ} (P : (ℕ → Finset (Fin k)) → Prop)
    (hP : ∀ A A' : ℕ → Finset (Fin k), (∀ s ≤ t, A s = A' s) → (P A ↔ P A')) :
    MeasurableSet {h : History k t | P (active (histMean h) r)} := by
  let V : History k t → Fin (t + 1) → Finset (Fin k) := fun h s ↦ active (histMean h) r s
  let E : (Fin (t + 1) → Finset (Fin k)) → ℕ → Finset (Fin k) :=
    fun B s ↦ if hs : s < t + 1 then B ⟨s, hs⟩ else ∅
  have key : ∀ h : History k t, P (active (histMean h) r) ↔ P (E (V h)) := fun h ↦
    hP _ _ fun s hs ↦ by
      have hst : s < t + 1 := Nat.lt_succ_of_le hs
      simp only [E, V, dite_eq_left hst]
  have hset : {h : History k t | P (active (histMean h) r)} =
      ⋃ B : Fin (t + 1) → Finset (Fin k), {h | V h = B ∧ P (E B)} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, key]
    exact ⟨fun h' ↦ ⟨V h, rfl, h'⟩, fun ⟨B, hB, h'⟩ ↦ hB ▸ h'⟩
  rw [hset]
  refine MeasurableSet.iUnion fun B ↦ measurableSet_setOfPred.2 (Measurable.and ?_
    measurable_const)
  have hV : (fun h ↦ V h = B) = fun h ↦ ∀ s : Fin (t + 1), ∀ i : Fin k, (i ∈ V h s ↔ i ∈ B s) := by
    funext h
    simp only [funext_iff, Finset.ext_iff]
  rw [hV]
  exact Measurable.forall fun s ↦ Measurable.forall fun i ↦
    (measurable_mem_active_histMean r s i).iff measurable_const

/-- **The arm chosen by successive elimination is measurable.** Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii and let $t \ge 0$. Equip the histories of $t$ rounds, the
sequences in $(\{0, \dots, k - 1\} \times \mathbb{R})^t$ of the arms played and the rewards
received, with the product of the discrete σ-algebra on the arms and the Borel σ-algebra on
$\mathbb{R}$, and the arms with the discrete σ-algebra. Then the arm chosen by successive
elimination with radii $r$ after a history of $t$ rounds (`seArm`) is a measurable function of
the history.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 2.1, p. 1082 (an algorithm chooses the arm of time step $t$ from the actions
and rewards up to time $t - 1$) and Section 3.1, Algorithm 3, p. 1086 (successive elimination);
the source does not state measurability, which is proved here. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, the histories are `History k t`, with their product σ-algebra. -/
theorem measurable_seArm [NeZero k] (r : ℕ → ℝ) (t : ℕ) :
    Measurable (seArm r : History k t → Fin k) :=
  measurable_to_countable' fun a ↦ measurableSet_active_histMean r (fun A ↦ scheduleArm A t = a)
    fun A A' hAA' ↦ by
      rw [scheduleArm_congr (A := A') (A' := A) fun s hs ↦
        hAA' s (hs.trans (schedulePos_fst_le A' t))]

/-- **Successive elimination.** Let $k \ge 1$ and let $(r_s)_{s \ge 1}$ be real radii.
Successive elimination with radii $r$ is the policy $\pi = (\pi_t)_{t \ge 1}$ of the
$k$-armed bandit, with arms $0, \dots, k - 1$, for which $\pi_t$ maps a history $h$ of $t - 1$
rounds to the probability measure on the arms that puts mass $1$ on the arm chosen by successive
elimination with radii $r$ after $h$ (`seArm`).

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 2.1, p. 1082 (an algorithm chooses the arm of time step $t$ from the actions
and rewards up to time $t - 1$) and Section 3.1, Algorithm 3, p. 1086 (states successive
elimination as an algorithm that stops when one arm is left, with the radii
$\alpha_t = \sqrt{\ln(c n t^2 / \delta) / t}$); the source does not write it as a policy over all
rounds: that form, with the replay of the last arm after the stop, is introduced here. Copy read:
the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, a policy is a `Policy k`, and rounds are counted from `0`: the kernel
`(sePolicy r).kernel t` maps a history `h` of `t` rounds to the point mass at `seArm r h`, and it
is the text's $\pi_{t+1}$. -/
noncomputable def sePolicy [NeZero k] (r : ℕ → ℝ) : Policy k where
  kernel t := Kernel.deterministic (seArm r) (measurable_seArm r t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_seArm r t)

/-- **Kernels of successive elimination.** Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be real radii and
let $t \ge 0$. The kernel of successive elimination with radii $r$ at round $t + 1$ is the
deterministic kernel that maps every history $h$ of $t$ rounds to the Dirac measure
$\delta_{a(h)}$ on the arms, where $a(h)$ is the arm chosen by successive elimination with radii
$r$ after $h$ (`seArm`).

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (a deterministic algorithm); the source does not
write its choices as kernels: the Dirac kernels are introduced here. Copy read: the publisher's
PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, rounds are counted from `0`, and the kernel is `Kernel.deterministic (seArm r) _`. -/
theorem sePolicy_kernel [NeZero k] (r : ℕ → ℝ) (t : ℕ) :
    (sePolicy (k := k) r).kernel t = Kernel.deterministic (seArm r) (measurable_seArm r t) :=
  rfl

/-! ### The run on reward stacks -/

/-- **Run of successive elimination on reward stacks.** Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be
real radii and let $x = (x_{m,i})_{m \ge 0,\ 0 \le i \le k - 1}$ be real reward stacks,
$x_{m,i}$ being the reward of the $(m + 1)$-th play of arm $i$. For $n \ge 0$, the value is the
history of the first $n$ rounds in which each round plays the arm chosen by successive elimination
with radii $r$ (`seArm`) after the history of the earlier rounds, and receives the first entry of
that arm's stack not received in an earlier round.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 2.1, p. 1082 (sampling arm $a$ at a time step yields a reward drawn from the
law of $R(a)$) and Section 3.1, Algorithm 3, p. 1086 (the samples of successive elimination); the
source does not state the run on fixed sequences of rewards. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, §2, p. 362.
The source indexes an arm’s rewards by its own pull count. The same convention is used here
with a successive-elimination rule rather than the KL-UCB policy.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
noncomputable def seRun [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) (n : ℕ) : History k n :=
  detRun (fun _ h ↦ seArm r h) x n

private theorem seRun_succ [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) (t : ℕ) :
    seRun r x (t + 1) = Fin.snoc (seRun r x t) (seArm r (seRun r x t),
      x (pullCount (seArm r (seRun r x t)) (seRun r x t)) (seArm r (seRun r x t))) :=
  rfl

/- The pull count of arm `i` in a history whose round `u` plays the arm `g u`, as a sum over the
rounds. -/
private theorem pullCount_eq_sum_range {n : ℕ} (i : Fin k) (h : History k n) (g : ℕ → Fin k)
    (hg : ∀ u : Fin n, (h u).1 = g u) :
    pullCount i h = ∑ u ∈ range n, (if g u = i then 1 else 0) := by
  rw [pullCount_eq_sum, ← Fin.sum_univ_eq_sum_range (fun u ↦ if g u = i then 1 else 0)]
  exact sum_congr rfl fun u _ ↦ by rw [hg u]

/- The arms in play read off the history of the first `n` rounds on the stacks `x`, up to the
phase of round `n`, are those of the means of the stacks, once the run has played the schedule of
the latter in the rounds before `n`. -/
private theorem active_histMean_seRun_of [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) {n : ℕ}
    (ih : ∀ m < n, seArm r (seRun r x m) =
      scheduleArm (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r) m) :
    ∀ s ≤ (schedulePos (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r) n).1,
      active (histMean (seRun r x n)) r s =
        active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s := by
  set A := active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r with hA
  have harm : ∀ u : Fin n, (seRun r x n u).1 = scheduleArm A u := fun u ↦ by
    rw [seRun, detRun_apply_fst]
    exact ih u u.isLt
  have hpc : ∀ i, pullCount i (seRun r x n) =
      ∑ u ∈ range n, (if scheduleArm A u = i then 1 else 0) :=
    fun i ↦ pullCount_eq_sum_range i _ _ harm
  obtain ⟨h1, h2, h3⟩ := schedulePos_spec A n
  have hle : ∑ u ∈ range (schedulePos A n).1, (A u).card ≤ n := by
    by_cases hc : 1 < (A (schedulePos A n).1).card
    · have := (h2 hc).1; omega
    · exact (h3 hc).2
  refine fun s hs ↦ active_congr r fun u hu i hi ↦ ?_
  apply histMean_detRun
  rw [← seRun, hpc i]
  calc u + 1 = ∑ v ∈ range (u + 1), 1 := by simp
    _ = ∑ v ∈ range (u + 1), (if i ∈ A v then 1 else 0) := sum_congr rfl fun v hv ↦ by
        rw [ite_eq_left (active_antitone (Nat.lt_succ_iff.1 (mem_range.1 hv)) hi)]
    _ ≤ ∑ v ∈ range (schedulePos A n).1, (if i ∈ A v then 1 else 0) := by
        refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ ↦ by positivity
    _ = ∑ t ∈ range (∑ v ∈ range (schedulePos A n).1, (A v).card),
          (if scheduleArm A t = i then 1 else 0) := (sum_scheduleArm_start A i h1).symm
    _ ≤ ∑ t ∈ range n, (if scheduleArm A t = i then 1 else 0) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hle) fun _ _ _ ↦ by positivity

/-- **Successive elimination on reward stacks.** Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be real
radii and let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the reward of the
$(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$. Let
$\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$ for $s \ge 1$, let $S_0 = \{0, \dots, k - 1\}$
and let $S_{s+1}$ be the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. On the stacks $x$, in which
the reward of each round is the first entry of the chosen arm's stack not received in an earlier
round, successive elimination with radii $r$ (`seArm`) plays in every round $n + 1$, $n \ge 0$,
the arm that the schedule of the sets $S_s$ plays in round $n + 1$: while $|S_s| \ge 2$, phase
$s$ has $|S_s|$ rounds, which play the arms of $S_s$ once each in increasing order, and the first
phase $s$ with $|S_s| \le 1$ never ends, all its rounds playing the arm of $S_s$, or arm $0$ if
$S_s$ is empty.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (states the passes of the algorithm in terms of the
empirical means $\hat p^t_a$ after $t$ samples of each arm still in play); the source does not
state the order of the samples within a pass or the rounds after the stop, which are introduced
here. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, arms and rounds are counted from `0`: `seRun r x n` is the history of the first $n$
rounds on the stacks `x`, $\bar x_i(s)$ is `UCB.empMean (fun m ↦ x m i) s`, the sets $S_s$ are
`active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r`, and the schedule is `scheduleArm`. -/
theorem seArm_seRun [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) (n : ℕ) :
    seArm r (seRun r x n) =
      scheduleArm (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih => exact scheduleArm_congr (active_histMean_seRun_of r x ih)

/- On the stacks `x`, the arms in play read off the history of the first `n` rounds, up to the
phase of round `n`, are those of the means of the stacks. -/
private theorem active_histMean_seRun [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) (n : ℕ) :
    ∀ s ≤ (schedulePos (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r) n).1,
      active (histMean (seRun r x n)) r s =
        active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s :=
  active_histMean_seRun_of r x fun m _ ↦ seArm_seRun r x m

private theorem schedulePos_histMean_seRun [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) (n : ℕ) :
    schedulePos (active (histMean (seRun r x n)) r) n =
      schedulePos (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r) n :=
  schedulePos_congr (active_histMean_seRun r x n)

/-! ### Phases, stopping and sample counts -/

/- If every phase before phase `s` has at least two arms, the samples of the phases before phase
`s` number `∑_{u < s} #(active q r u)`. -/
private theorem samplesThrough_eq_sum_card {q : ℕ → Fin k → ℝ} {r : ℕ → ℝ} {s : ℕ}
    (hs : ∀ u < s, 1 < (active q r u).card) :
    samplesThrough q r s = ∑ u ∈ range s, (active q r u).card := by
  rw [samplesThrough, filter_true_of_mem fun u hu ↦ hs u (mem_range.1 hu)]

private theorem samplesThrough_congr {q q' : ℕ → Fin k → ℝ} {r : ℕ → ℝ} {s : ℕ}
    (h : ∀ u < s, active q' r u = active q r u) : samplesThrough q' r s = samplesThrough q r s := by
  unfold samplesThrough
  rw [filter_congr fun u hu ↦ by rw [h u (mem_range.1 hu)]]
  exact sum_congr rfl fun u hu ↦ by rw [h u (mem_range.1 (mem_filter.1 hu).1)]

/-- **Phases of successive elimination on reward stacks.** Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the
reward of the $(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of
arms in play of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$
of the stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Let $s \ge 0$ be such that
$|S_u| \ge 2$ for every $u < s$, let $N_s = \sum_{u < s,\ |S_u| \ge 2} |S_u|$, and suppose
$|S_s| \ge 2$. Then for every $j < |S_s|$, on the stacks $x$, successive elimination with radii
$r$ (`seArm`) plays in round $N_s + j + 1$ the $(j + 1)$-th smallest arm of $S_s$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm still in play once in each pass
of its loop); the source does not state the order of the samples, which is introduced here. Copy
read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, arms and rounds are counted from `0`: $N_s$ is `samplesThrough`, the round $N_s + j + 1$
is chosen after `seRun r x (N_s + j)`, and the arm is the entry `j` of `(S_s).sort`. -/
theorem seArm_seRun_phase [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) {s j : ℕ}
    (hs : ∀ u < s, 1 < (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r u).card)
    (hc : 1 < (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s).card)
    (hj : j < (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s).card) :
    seArm r (seRun r x (samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s + j)) =
      (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s).sort.getD j 0 := by
  rw [samplesThrough_eq_sum_card hs, seArm_seRun, scheduleArm, schedulePos_phase _ hs hc hj]

/- The run on the stacks plays the arm of the first phase with at most one arm in play from the
start of that phase on, or arm `0` if no arm is in play. -/
private theorem seArm_seRun_of_stop [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) {s n : ℕ}
    (hs : ∀ u < s, 1 < (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r u).card)
    (hstop : (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s).card ≤ 1)
    (hn : samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s ≤ n) :
    seArm r (seRun r x n) =
      (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s).sort.getD 0 0 := by
  rw [samplesThrough_eq_sum_card hs] at hn
  rw [seArm_seRun, scheduleArm, schedulePos_of_stop _ hs (by omega) hn]

/-- **Pull counts of successive elimination at the start of a phase.** Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the
reward of the $(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of
arms in play of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$
of the stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Let $s \ge 0$ be such that
$|S_u| \ge 2$ for every $u < s$, and let $N_s = \sum_{u < s,\ |S_u| \ge 2} |S_u|$. Then on the
stacks $x$, in the first $N_s$ rounds of successive elimination with radii $r$ (`seArm`), each arm
$i$ is played as many times as there are phases $u < s$ with $|S_u| \ge 2$ and $i \in S_u$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm still in play once in each pass
of its loop); the source does not state this count for the run round by round, which is proved
here. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, arms and rounds are counted from `0`, $N_s$ is `samplesThrough`, the history of the first
$N_s$ rounds is `seRun r x N_s`, the count is `pullCount` and the number of phases is
`armSamplesThrough`. -/
theorem pullCount_seRun_samplesThrough [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) {s : ℕ}
    (hs : ∀ u < s, 1 < (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r u).card)
    (i : Fin k) :
    pullCount i (seRun r x (samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s)) =
      armSamplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s i := by
  set A := active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r with hA
  have hfilt : (range s).filter (fun u ↦ 1 < (A u).card ∧ i ∈ A u) =
      (range s).filter (fun u ↦ i ∈ A u) :=
    filter_congr fun u hu ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hs u (mem_range.1 hu), h⟩⟩
  rw [samplesThrough_eq_sum_card hs, armSamplesThrough, hfilt, card_filter,
    pullCount_eq_sum_range i _ (scheduleArm A) fun u ↦ ?_, sum_scheduleArm_start A i hs]
  rw [seRun, detRun_apply_fst]
  exact seArm_seRun r x u

/-- **Successive elimination on reward stacks at the start of a phase.** Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the
reward of the $(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of
arms in play of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$
of the stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Let $s \ge 0$ be such that
$|S_u| \ge 2$ for every $u < s$, let $N_s = \sum_{u < s,\ |S_u| \ge 2} |S_u|$, and let $i$ be an
arm with $i \in S_u$ for every $u < s$. Then on the stacks $x$, in the first $N_s$ rounds of
successive elimination with radii $r$ (`seArm`), arm $i$ is played $s$ times, and the sum of the
rewards of these plays is $\sum_{m < s} x_{m,i}$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (its empirical mean $\hat p^t_a$ of an arm $a$ in
play is the average reward of $a$ by time $t$, after $t$ samples of $a$); the source does not
state this count for the run round by round, which is proved here. Copy read: the publisher's
PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, arms and rounds are counted from `0`, $N_s$ is `samplesThrough`, the history of the first
$N_s$ rounds is `seRun r x N_s`, the count is `pullCount` and the sum of the rewards is
`UCB.rewardSum`. -/
theorem pullCount_rewardSum_seRun_samplesThrough [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ)
    {s : ℕ} (hs : ∀ u < s, 1 < (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r u).card)
    {i : Fin k} (hi : ∀ u < s, i ∈ active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r u) :
    pullCount i (seRun r x (samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s)) = s ∧
    UCB.rewardSum i (seRun r x (samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r s)) =
      ∑ m ∈ range s, x m i := by
  have hpc := pullCount_seRun_samplesThrough r x hs i
  set A := active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r with hA
  have hfilt : (range s).filter (fun u ↦ 1 < (A u).card ∧ i ∈ A u) = range s :=
    filter_true_of_mem fun u hu ↦ ⟨hs u (mem_range.1 hu), hi u (mem_range.1 hu)⟩
  rw [armSamplesThrough, hfilt, card_range] at hpc
  refine ⟨hpc, ?_⟩
  rw [seRun, UCB.rewardSum_detRun, ← seRun, hpc]

/-- **Phase of successive elimination after a history.** Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be
real radii, let $h$ be a history of $t$ rounds of a $k$-armed bandit, with arms in
$\{0, \dots, k - 1\}$, let $\hat\mu_i(s)$ be the mean of the first $s$ rewards of arm $i$ in $h$,
a missing reward counting as $0$, and let $S_0 = \{0, \dots, k - 1\}$ and $S_{s+1}$ be the set of
the arms $i \in S_s$ with $\hat\mu_j(s + 1) - \hat\mu_i(s + 1) < 2 r_{s+1}$ for every
$j \in S_s$. Schedule the rounds $1, 2, \dots$ in phases $s = 0, 1, \dots$: a phase $s$ with
$|S_s| \ge 2$ has $|S_s|$ rounds and is followed by phase $s + 1$, and a phase $s$ with
$|S_s| \le 1$ never ends. The value is the phase of round $t + 1$ in this schedule.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm still in play once in each pass
of its loop); the source does not state the schedule of single samples, which is introduced here.
Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, rounds and phases are counted from `0`, $\hat\mu_i(s)$ is `histMean h s i`, and the value
is the first component of `schedulePos (active (histMean h) r) t`. -/
noncomputable def sePhase (r : ℕ → ℝ) {t : ℕ} (h : History k t) : ℕ :=
  (schedulePos (active (histMean h) r) t).1

/-- **Successive elimination has stopped.** Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be real radii,
let $h$ be a history of $t$ rounds of a $k$-armed bandit, with arms in $\{0, \dots, k - 1\}$, let
$\hat\mu_i(s)$ be the mean of the first $s$ rewards of arm $i$ in $h$, a missing reward counting
as $0$, and let $S_0 = \{0, \dots, k - 1\}$ and $S_{s+1}$ be the set of the arms $i \in S_s$ with
$\hat\mu_j(s + 1) - \hat\mu_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Schedule the rounds
$1, 2, \dots$ in phases $s = 0, 1, \dots$: a phase $s$ with $|S_s| \ge 2$ has $|S_s|$ rounds and
is followed by phase $s + 1$, and a phase $s$ with $|S_s| \le 1$ never ends. Successive
elimination with radii $r$ has stopped after $h$ when $|S_s| \le 1$, where $s$ is the phase of
round $t + 1$ in this schedule.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (stops when one arm is left); the source does not
state a stop when no arm is left, which needs a radius $r_s \le 0$ and is introduced here. Copy
read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, $\hat\mu_i(s)$ is `histMean h s i`, $s$ is `sePhase r h`, and the condition is
`(active (histMean h) r (sePhase r h)).card ≤ 1`. -/
def IsStopped (r : ℕ → ℝ) {t : ℕ} (h : History k t) : Prop :=
  (active (histMean h) r (sePhase r h)).card ≤ 1

/-- **Samples drawn by successive elimination.** Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be real
radii, let $h$ be a history of $t$ rounds of a $k$-armed bandit, with arms in
$\{0, \dots, k - 1\}$, let $\hat\mu_i(s)$ be the mean of the first $s$ rewards of arm $i$ in $h$,
a missing reward counting as $0$, and let $S_0 = \{0, \dots, k - 1\}$ and $S_{u+1}$ be the set of
the arms $i \in S_u$ with $\hat\mu_j(u + 1) - \hat\mu_i(u + 1) < 2 r_{u+1}$ for every
$j \in S_u$. Schedule the rounds $1, 2, \dots$ in phases $u = 0, 1, \dots$: a phase $u$ with
$|S_u| \ge 2$ has $|S_u|$ rounds and is followed by phase $u + 1$, and a phase $u$ with
$|S_u| \le 1$ never ends. The value is $\sum_{u < s,\ |S_u| \ge 2} |S_u|$, where $s$ is the phase
of round $t + 1$ in this schedule: the number of samples of the phases before phase $s$ that have
at least two arms in play.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 2.1, Definition 1, p. 1082 (the sample complexity bounds the number of time
steps until the algorithm terminates), Section 3.1, Algorithm 3, p. 1086 (samples every arm in
play once in each pass of its loop), and the proof of Theorem 8, p. 1087 (counts the samples of
the arms until they are eliminated); the source does not state a count for the rounds of a phase
with at most one arm in play: counting no sample there is introduced here. Copy read: the
publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, $\hat\mu_i(u)$ is `histMean h u i`, $s$ is `sePhase r h`, and the value is
`samplesThrough (histMean h) r (sePhase r h)`. -/
noncomputable def seSamples (r : ℕ → ℝ) {t : ℕ} (h : History k t) : ℕ :=
  samplesThrough (histMean h) r (sePhase r h)

/-- **Stopping of successive elimination is measurable.** Let $k \ge 1$, let $(r_s)_{s \ge 1}$
be real radii and let $t \ge 0$. Equip the histories of $t$ rounds, the sequences in
$(\{0, \dots, k - 1\} \times \mathbb{R})^t$ of the arms played and the rewards received, with the
product of the discrete σ-algebra on the arms and the Borel σ-algebra on $\mathbb{R}$. Then the
set of the histories of $t$ rounds after which successive elimination with radii $r$ has stopped
(`IsStopped`), at most one arm being in play in the phase of round $t + 1$, is measurable.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (stops when one arm is left); the source does not
state measurability, which is proved here. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, the histories are `History k t`, with their product σ-algebra. -/
theorem measurableSet_isStopped (r : ℕ → ℝ) (t : ℕ) :
    MeasurableSet {h : History k t | IsStopped r h} :=
  measurableSet_active_histMean r (fun A ↦ (A (schedulePos A t).1).card ≤ 1) fun A A' hAA' ↦ by
    have hpos : schedulePos A' t = schedulePos A t := schedulePos_congr fun s hs ↦
      (hAA' s (hs.trans (schedulePos_fst_le A t))).symm
    rw [hpos, hAA' _ (schedulePos_fst_le A t)]

/-- **The sample count of successive elimination is measurable.** Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii and let $t \ge 0$. Equip the histories of $t$ rounds, the
sequences in $(\{0, \dots, k - 1\} \times \mathbb{R})^t$ of the arms played and the rewards
received, with the product of the discrete σ-algebra on the arms and the Borel σ-algebra on
$\mathbb{R}$, and the natural numbers with the discrete σ-algebra. Then the number of samples
drawn by successive elimination with radii $r$ before the phase of round $t + 1$ (`seSamples`),
counted over the earlier phases with at least two arms in play, is a measurable function of the
history of $t$ rounds.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 2.1, Definition 1, p. 1082 (the sample complexity bounds the number of time
steps until the algorithm terminates); the source does not state measurability, which is proved
here. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, the histories are `History k t`, with their product σ-algebra. -/
theorem measurable_seSamples (r : ℕ → ℝ) (t : ℕ) :
    Measurable (seSamples r : History k t → ℕ) :=
  measurable_to_countable' fun b ↦ measurableSet_active_histMean r
    (fun A ↦ ∑ u ∈ (range (schedulePos A t).1).filter (fun u ↦ 1 < (A u).card), (A u).card = b)
    fun A A' hAA' ↦ by
      have hpos : schedulePos A' t = schedulePos A t := schedulePos_congr fun s hs ↦
        (hAA' s (hs.trans (schedulePos_fst_le A t))).symm
      have hlt : ∀ u ∈ range (schedulePos A t).1, A u = A' u := fun u hu ↦
        hAA' u ((mem_range.1 hu).le.trans (schedulePos_fst_le A t))
      rw [hpos, filter_congr fun u hu ↦ by rw [hlt u hu],
        sum_congr rfl fun u hu ↦ by rw [hlt u (mem_filter.1 hu).1]]

/-- If some set `A c` of a sequence of sets of arms has at most one element, then there is a first
such index: some `S ≤ c` with `(A S).card ≤ 1` and `1 < (A u).card` for every `u < S`. -/
private theorem exists_first_card_le_one (A : ℕ → Finset (Fin k)) {c : ℕ}
    (hc : (A c).card ≤ 1) : ∃ S ≤ c, (A S).card ≤ 1 ∧ ∀ u < S, 1 < (A u).card := by
  obtain ⟨S, hSc, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun s ↦ (A s).card ≤ 1) c hc
  exact ⟨S, hSc, hmin.prop, fun u hu ↦ lt_of_not_ge (hmin.not_prop_of_lt hu)⟩

/-- **Stopping of successive elimination on reward stacks.** Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the
reward of the $(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of
arms in play of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$
of the stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Let $c \ge 0$ with
$|S_c| \le 1$, let $N_c = \sum_{u < c,\ |S_u| \ge 2} |S_u|$, and let $n \ge N_c$. Then on the
stacks $x$, after the first $n$ rounds of successive elimination with radii $r$ (`seArm`), the
algorithm has stopped, at most one arm being in play in the phase of round $n + 1$; the number of
samples drawn in the phases with at least two arms in play before that phase is $N_c$; and if an
arm $a$ is in $S_c$, the arm played in round $n + 1$ is $a$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (stops when one arm is left and outputs it); the
source does not state the rounds after the stop: the replay of the last arm is introduced here.
Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, arms and rounds are counted from `0`: $N_c$ is `samplesThrough`, the history of the first
$n$ rounds is `seRun r x n`, the stop is `IsStopped`, the number of samples is `seSamples`, and
the arm played in round $n + 1$ is `seArm r (seRun r x n)`. -/
theorem isStopped_seRun [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) {c n : ℕ}
    (hc : (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c).card ≤ 1)
    (hn : samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c ≤ n) :
    IsStopped r (seRun r x n) ∧
      seSamples r (seRun r x n) = samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c ∧
      ∀ a ∈ active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c, seArm r (seRun r x n) = a := by
  set A := active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r with hA
  obtain ⟨S, hSc, hS, hlt⟩ := exists_first_card_le_one A hc
  have hsame : samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c =
      samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r S :=
    samplesThrough_eq_of_card_le_one hS hSc
  rw [hsame] at hn ⊢
  have hn' := hn
  rw [samplesThrough_eq_sum_card hlt] at hn'
  have hpos : schedulePos A n = (S, 0) := schedulePos_of_stop A hlt (by omega) hn'
  have hact : ∀ s ≤ S, active (histMean (seRun r x n)) r s = A s := fun s hs ↦
    active_histMean_seRun r x n s (by rw [hpos]; exact hs)
  have hphase : sePhase r (seRun r x n) = S := by
    rw [sePhase, schedulePos_histMean_seRun, hpos]
  refine ⟨?_, ?_, fun a ha ↦ ?_⟩
  · rw [IsStopped, hphase, hact S le_rfl]
    exact hS
  · rw [seSamples, hphase]
    exact samplesThrough_congr fun u hu ↦ hact u hu.le
  · have haS : a ∈ A S := active_antitone hSc ha
    have hsing : A S = {a} :=
      eq_singleton_iff_unique_mem.2 ⟨haS, fun b hb ↦ card_le_one.1 hS b hb a haS⟩
    rw [seArm_seRun, scheduleArm, hpos]
    change (A S).sort.getD 0 0 = a
    rw [hsing, sort_singleton]
    rfl

/-- **When successive elimination on reward stacks has stopped.** Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the
reward of the $(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of
arms in play of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$
of the stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. For every $n \ge 0$, on the
stacks $x$, successive elimination with radii $r$ (`seArm`) has stopped after its first $n$
rounds, at most one arm being in play in the phase of round $n + 1$, if and only if there is a
$c \ge 0$ with $|S_c| \le 1$ and $\sum_{u < c,\ |S_u| \ge 2} |S_u| \le n$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm in play once in each pass of its
loop and stops when one arm is left); the source does not state this criterion, which is proved
here. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, arms and rounds are counted from `0`: the history of the first $n$ rounds is
`seRun r x n`, the stop is `IsStopped`, and the sum is `samplesThrough`. -/
theorem isStopped_seRun_iff [NeZero k] (r : ℕ → ℝ) (x : ℕ → Fin k → ℝ) (n : ℕ) :
    IsStopped r (seRun r x n) ↔
      ∃ c, (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c).card ≤ 1 ∧
        samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c ≤ n := by
  set A := active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r with hA
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hn⟩ ↦ (isStopped_seRun r x hc hn).1⟩
  obtain ⟨h1, -, h3⟩ := schedulePos_spec A n
  have hphase : sePhase r (seRun r x n) = (schedulePos A n).1 := by
    rw [sePhase, schedulePos_histMean_seRun]
  rw [IsStopped, hphase, active_histMean_seRun r x n _ le_rfl] at h
  change (A (schedulePos A n).1).card ≤ 1 at h
  refine ⟨(schedulePos A n).1, h, ?_⟩
  rw [samplesThrough_eq_sum_card h1]
  exact (h3 (by omega)).2

/-- **Pull counts of successive elimination at the stop.** Let $k \ge 1$, let $(r_s)_{s \ge 1}$
be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the reward of the
$(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of arms in play
of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$ of the
stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Let $c \ge 0$ with
$|S_c| \le 1$ and let $N_c = \sum_{u < c,\ |S_u| \ge 2} |S_u|$. Then on the stacks $x$, in the
first $N_c$ rounds of successive elimination with radii $r$ (`seArm`), each arm $i$ is played as
many times as there are phases $u < c$ with $|S_u| \ge 2$ and $i \in S_u$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm in play once in each pass of its
loop and stops when one arm is left), and the proof of Theorem 8, p. 1087 (counts the samples of
each arm until it is eliminated); the source does not state this count for the run round by
round, which is proved here. Copy read: the publisher's PDF,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.

In Lean, arms and rounds are counted from `0`, $N_c$ is `samplesThrough`, the history of the first
$N_c$ rounds is `seRun r x N_c`, the count is `pullCount` and the number of phases is
`armSamplesThrough`. -/
theorem pullCount_seRun_samplesThrough_of_card_le_one [NeZero k] (r : ℕ → ℝ)
    (x : ℕ → Fin k → ℝ) {c : ℕ}
    (hc : (active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c).card ≤ 1) (i : Fin k) :
    pullCount i (seRun r x (samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c)) =
      armSamplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c i := by
  set A := active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r with hA
  obtain ⟨S, hSc, hS, hlt⟩ := exists_first_card_le_one A hc
  have harm : armSamplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r c i =
      armSamplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r S i := by
    unfold armSamplesThrough
    congr 1
    ext u
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      by_contra hu
      have : (A u).card ≤ (A S).card := card_le_card (active_antitone (not_lt.1 hu))
      change 1 < (A u).card at h1
      omega
    · rintro ⟨hu, h1, h2⟩
      exact ⟨hu.trans_le hSc, h1, h2⟩
  rw [samplesThrough_eq_of_card_le_one hS hSc, harm]
  exact pullCount_seRun_samplesThrough r x hlt i

end Cslib.MachineLearning.SuccessiveElimination
