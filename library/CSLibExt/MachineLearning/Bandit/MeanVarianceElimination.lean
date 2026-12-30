/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
import CSLibExt.MachineLearning.UCB.RegretBound
import CSLibExt.MachineLearning.Bandit.RewardStack
import Mathlib.Probability.Independence.Integration

/-!
# Mean-variance bandits: one elimination policy with both rates

A bandit with `K` arms and reward laws on `[0, 1]` is played for `n` rounds. Arm `i` has mean
`μ_i`, variance `σ_i²` and mean-variance `MV_i = σ_i² - ρ μ_i`, where `ρ ≥ 0` is the tolerance to
risk; smaller is better. If arm `i` is played `T_i` times, the pseudo-regret is
`R_n = (1/n) ∑_i T_i Δ_i + (2/n²) ∑_{i ≠ j} T_i T_j (μ_i - μ_j)²`, with gaps
`Δ_i = MV_i - min_j MV_j`. Its second term is the penalty for mixing arms with different means.

For a regret defined from the variance of the whole reward sequence, Vakili and Zhao give a policy
whose regret is logarithmic on each problem and a policy whose worst-case regret has order
`n^{2/3}`, with different parameters, and leave open whether one policy has both properties. For the
pseudo-regret `R_n` above, which is not the regret of Vakili and Zhao, this module shows that one
policy that knows `n` has both rates, the logarithmic one for `n` large enough: successive
elimination on the empirical mean-variances, stopped after `⌈n^{2/3}⌉` phases.

The policy is stated through a schedule that maps the comparisons of a table of rewards to the
arm of each round. The policy applies the schedule to the table read off the history, and a
causality argument shows that its run follows the schedule of the reward stacks.

## References

* S. Vakili and Q. Zhao, *Risk-Averse Multi-Armed Bandit Problems Under Mean-Variance Measure*, IEEE
  Journal of Selected Topics in Signal Processing 10(6), 2016.
* A. Sani, A. Lazaric and R. Munos, *Risk-Aversion in Multi-armed Bandits*, Advances in Neural
  Information Processing Systems 25, 2012.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit

namespace MeanVarianceElimination

/-! ### The schedule of a comparison oracle -/

section Schedule

variable {K : ℕ} (N : ℕ) (o : Fin (N + 1) → Fin K → Fin K → Bool × Bool)

-- The arms of `A` whose first answers at size `s ≤ N` are `true` against every arm of `A`.
private def keep (s : Fin (N + 1)) (A : Finset (Fin K)) : Finset (Fin K) :=
  A.filter fun i => ∀ j ∈ A, (o s i j).1 = true

-- The active arms after `s` phases: in phase `s + 1 ≤ N`, if at least two arms are active, the
-- arms kept by the test at size `s + 1` (all of them, should none be kept).
private def act : ℕ → Finset (Fin K)
  | 0 => univ
  | s + 1 =>
    if h : s + 1 ≤ N ∧ 2 ≤ (act s).card then
      if (keep N o ⟨s + 1, by omega⟩ (act s)).Nonempty then keep N o ⟨s + 1, by omega⟩ (act s)
      else act s
    else act s

-- Phase `s + 1` is played.
private def go (s : ℕ) : Prop := s + 1 ≤ N ∧ 2 ≤ (act N o s).card

-- Whether a phase is played is decidable.
private instance (s : ℕ) : Decidable (go N o s) := by unfold go; infer_instance

-- The first round of phase `s + 1`.
private def start : ℕ → ℕ
  | 0 => 0
  | s + 1 => start s + if go N o s then (act N o s).card else 0

-- The number of phases played.
private def stopPhase : ℕ := Nat.find (p := fun s => ¬ go N o s) ⟨N, fun h => by
  have := h.1; omega⟩

-- The arms active after the last phase whose second answers at its size are `true` against every
-- active arm.
private def best : Finset (Fin K) :=
  (act N o (stopPhase N o)).filter fun i => ∀ j ∈ act N o (stopPhase N o),
    (o ⟨min (stopPhase N o) N, by omega⟩ i j).2 = true

-- The arm played after the last phase: the least arm of `best`.
private def final [NeZero K] : Fin K :=
  if h : (best N o).Nonempty then (best N o).min' h else 0

-- The phase of round `t`.
private def phaseOf (t : ℕ) : ℕ := Nat.findGreatest (fun s => start N o s ≤ t) N

-- The arm of round `t` (counted from `0`): in phase `s + 1` the active arms in increasing order,
-- then the final arm.
private def sched [NeZero K] (t : ℕ) : Fin K :=
  if go N o (phaseOf N o t) ∧ t < start N o (phaseOf N o t + 1) then
    ((act N o (phaseOf N o t)).sort (· ≤ ·)).getD (t - start N o (phaseOf N o t)) 0
  else final N o

-- The number of rounds before `t` that play arm `i`.
private def cnt [NeZero K] (i : Fin K) (t : ℕ) : ℕ :=
  ((range t).filter fun u => sched N o u = i).card

variable {N o}

-- The active sets decrease from one phase to the next.
private theorem act_succ_subset (s : ℕ) : act N o (s + 1) ⊆ act N o s := by
  rw [act]
  split_ifs
  · exact filter_subset _ _
  · exact subset_rfl
  · exact subset_rfl

-- The active sets decrease.
private theorem act_anti {s s' : ℕ} (h : s ≤ s') : act N o s' ⊆ act N o s := by
  induction s', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ s' _ ih => exact (act_succ_subset s').trans ih

-- After the last phase the active set no longer changes.
private theorem act_succ_of_not_go {s : ℕ} (h : ¬ go N o s) : act N o (s + 1) = act N o s := by
  rw [act]
  exact dite_eq_right_of_eq_false (eq_false h)

-- The active set after a played phase.
private theorem act_succ_of_go {s : ℕ} (h : go N o s) : act N o (s + 1) =
    if (keep N o ⟨s + 1, by have := h.1; omega⟩ (act N o s)).Nonempty then
      keep N o ⟨s + 1, by have := h.1; omega⟩ (act N o s) else act N o s := by
  rw [act]
  exact dite_eq_left_of_eq_true (eq_true h)

-- An active arm that passes the test stays active.
private theorem mem_act_succ {s : ℕ} {i : Fin K} (hi : i ∈ act N o s)
    (hk : ∀ hs : s + 1 ≤ N, ∀ j ∈ act N o s, (o ⟨s + 1, by omega⟩ i j).1 = true) :
    i ∈ act N o (s + 1) := by
  by_cases hg : go N o s
  · rw [act_succ_of_go hg]
    have hm : i ∈ keep N o ⟨s + 1, by have := hg.1; omega⟩ (act N o s) :=
      mem_filter.2 ⟨hi, hk hg.1⟩
    split_ifs with hne
    · exact hm
    · exact absurd ⟨i, hm⟩ hne
  · rw [act_succ_of_not_go hg]; exact hi

-- In a played phase, an arm that fails the test against an active arm leaves, if some active arm
-- passes it.
private theorem not_mem_act_succ {s : ℕ} (hg : go N o s) {i j k : Fin K} (hj : j ∈ act N o s)
    (hij : (o ⟨s + 1, by have := hg.1; omega⟩ i j).1 = false) (hk : k ∈ act N o s)
    (hkk : ∀ l ∈ act N o s, (o ⟨s + 1, by have := hg.1; omega⟩ k l).1 = true) :
    i ∉ act N o (s + 1) := by
  rw [act_succ_of_go hg]
  have hm : k ∈ keep N o ⟨s + 1, by have := hg.1; omega⟩ (act N o s) := mem_filter.2 ⟨hk, hkk⟩
  split_ifs with hne
  · intro h
    have := (mem_filter.1 h).2 j hj
    rw [hij] at this
    exact Bool.false_ne_true this
  · exact absurd ⟨k, hm⟩ hne

-- If a phase is played, so is every earlier phase.
private theorem go_anti {s s' : ℕ} (h : s ≤ s') (hg : go N o s') : go N o s := by
  induction s', h using Nat.le_induction with
  | base => exact hg
  | succ s' _ ih =>
    refine ih ⟨by have := hg.1; omega, ?_⟩
    exact hg.2.trans (card_le_card (act_succ_subset s'))

-- At most `N` phases are played.
private theorem stopPhase_le : stopPhase N o ≤ N :=
  Nat.find_min' _ fun h => by have := h.1; omega

-- The phase after the last one is not played.
private theorem not_go_stopPhase : ¬ go N o (stopPhase N o) :=
  Nat.find_spec (p := fun s => ¬ go N o s) _

-- Every phase up to the last one is played.
private theorem go_of_lt_stopPhase {s : ℕ} (h : s < stopPhase N o) : go N o s := by
  by_contra hg
  exact absurd (Nat.find_min' (p := fun s => ¬ go N o s) _ hg) (by unfold stopPhase at h; omega)

-- No phase after the last one is played.
private theorem not_go_of_le {s : ℕ} (h : stopPhase N o ≤ s) : ¬ go N o s :=
  fun hg => not_go_stopPhase (go_anti h hg)

-- After the last phase the active set is that of the last phase.
private theorem act_stop {s : ℕ} (h : stopPhase N o ≤ s) :
    act N o s = act N o (stopPhase N o) := by
  induction s, h using Nat.le_induction with
  | base => rfl
  | succ s hs ih => rw [act_succ_of_not_go (not_go_of_le hs), ih]

-- A played phase lasts as many rounds as it has active arms.
private theorem start_succ_of_go {s : ℕ} (h : go N o s) :
    start N o (s + 1) = start N o s + (act N o s).card := by
  simp only [start, h, ↓reduceIte]

-- A phase that is not played lasts no round.
private theorem start_succ_of_not_go {s : ℕ} (h : ¬ go N o s) :
    start N o (s + 1) = start N o s := by
  simp only [start, h, ↓reduceIte, add_zero]

-- The first rounds of the phases increase.
private theorem start_mono {s s' : ℕ} (h : s ≤ s') : start N o s ≤ start N o s' := by
  induction s', h using Nat.le_induction with
  | base => exact le_rfl
  | succ s' _ ih => rw [start]; omega

-- After the last phase the first round no longer changes.
private theorem start_stop {s : ℕ} (h : stopPhase N o ≤ s) :
    start N o s = start N o (stopPhase N o) := by
  induction s, h using Nat.le_induction with
  | base => rfl
  | succ s hs ih => rw [start_succ_of_not_go (not_go_of_le hs), ih]

-- The active set is never empty.
private theorem act_nonempty [NeZero K] (s : ℕ) : (act N o s).Nonempty := by
  induction s with
  | zero => exact univ_nonempty
  | succ s ih =>
    by_cases hg : go N o s
    · rw [act_succ_of_go hg]
      split_ifs with hne
      · exact hne
      · exact ih
    · rw [act_succ_of_not_go hg]; exact ih

-- A played phase lasts at least one round.
private theorem start_lt_succ_of_go {s : ℕ} (h : go N o s) : start N o s < start N o (s + 1) := by
  rw [start_succ_of_go h]; have := h.2; omega

-- In a played phase, the rounds of the phase have that phase.
private theorem phaseOf_eq {s t : ℕ} (hg : go N o s) (h1 : start N o s ≤ t)
    (h2 : t < start N o (s + 1)) : phaseOf N o t = s := by
  rw [phaseOf, Nat.findGreatest_eq_iff]
  refine ⟨by have := hg.1; omega, fun _ => h1, fun k hk _ hle => ?_⟩
  have := start_mono (N := N) (o := o) (show s + 1 ≤ k by omega)
  omega

-- A sorted list of distinct elements has each element at one position.
private theorem card_getD_eq {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (d a : α) :
    ((range l.length).filter fun k => l.getD k d = a).card = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [card_filter, List.length_cons, sum_range_succ', ← card_filter]
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons]
    rw [ih hl.2]
    by_cases hab : a = b
    · subst hab
      simp [hl.1]
    · simp [hab, Ne.symm hab]

-- In a played phase, round `t` plays the active arm of rank `t - start`.
private theorem sched_of_phase [NeZero K] {s t : ℕ} (hg : go N o s) (h1 : start N o s ≤ t)
    (h2 : t < start N o (s + 1)) :
    sched N o t = ((act N o s).sort (· ≤ ·)).getD (t - start N o s) 0 := by
  rw [sched, phaseOf_eq hg h1 h2]
  simp only [hg, h2, and_self, ↓reduceIte]

-- After the last phase, every round plays the final arm.
private theorem sched_of_stop [NeZero K] {t : ℕ} (h : start N o (stopPhase N o) ≤ t) :
    sched N o t = final N o := by
  have hp : phaseOf N o t = N := by
    rw [phaseOf, Nat.findGreatest_eq_iff]
    refine ⟨le_rfl, fun _ => ?_, fun k hk hle => absurd hle (by omega)⟩
    rw [start_stop stopPhase_le]; exact h
  have hn : ¬ go N o N := fun hc => absurd hc.1 (by omega)
  rw [sched, hp]
  simp only [hn, false_and, ↓reduceIte]

-- The play count of an arm grows by one when the arm is played.
private theorem cnt_succ [NeZero K] (i : Fin K) (t : ℕ) :
    cnt N o i (t + 1) = cnt N o i t + if sched N o t = i then 1 else 0 := by
  rw [cnt, cnt, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

-- The play counts increase with the round.
private theorem cnt_mono [NeZero K] (i : Fin K) {t t' : ℕ} (h : t ≤ t') :
    cnt N o i t ≤ cnt N o i t' :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 h))

-- The plays of an arm in one phase.
private theorem cnt_start_succ [NeZero K] (i : Fin K) (s : ℕ) :
    cnt N o i (start N o (s + 1)) =
      cnt N o i (start N o s) + if go N o s ∧ i ∈ act N o s then 1 else 0 := by
  by_cases hg : go N o s
  · have hsplit : cnt N o i (start N o (s + 1)) = cnt N o i (start N o s) +
        ((Ico (start N o s) (start N o (s + 1))).filter fun u => sched N o u = i).card := by
      rw [cnt, cnt, ← card_union_of_disjoint (disjoint_filter_filter (by
        rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive _ _ _)), ← filter_union,
        range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _)
          (start_mono (Nat.le_succ s))]
    rw [hsplit, start_succ_of_go hg, card_filter, sum_Ico_eq_sum_range]
    have e : ∀ k ∈ range (start N o s + (act N o s).card - start N o s),
        (if sched N o (start N o s + k) = i then 1 else 0) =
          if ((act N o s).sort (· ≤ ·)).getD k 0 = i then 1 else 0 := by
      intro k hk
      rw [mem_range] at hk
      rw [sched_of_phase hg (by omega) (by rw [start_succ_of_go hg]; omega),
        Nat.add_sub_cancel_left]
    rw [sum_congr rfl e, ← card_filter, Nat.add_sub_cancel_left]
    have hl := card_getD_eq ((act N o s).sort (· ≤ ·)) (sort_nodup _ _) 0 i
    rw [length_sort] at hl
    rw [hl]
    simp only [mem_sort, hg, true_and]
  · rw [start_succ_of_not_go hg]
    simp only [hg, false_and, ↓reduceIte, add_zero]

-- The plays of an arm before phase `s + 1`.
private theorem cnt_start [NeZero K] (i : Fin K) (s : ℕ) :
    cnt N o i (start N o s) = ((range s).filter fun s' => go N o s' ∧ i ∈ act N o s').card := by
  induction s with
  | zero => simp [cnt, start]
  | succ s ih =>
    rw [cnt_start_succ, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl

-- An arm active in a played phase `s + 1` has `s + 1` plays when the phase ends.
private theorem cnt_start_succ_of_mem [NeZero K] {s : ℕ} (hg : go N o s) {i : Fin K}
    (hi : i ∈ act N o s) : cnt N o i (start N o (s + 1)) = s + 1 := by
  rw [cnt_start, filter_true_of_mem, card_range]
  intro s' hs'
  rw [mem_range] at hs'
  exact ⟨go_anti (by omega) hg, act_anti (by omega) hi⟩

-- An arm active after the last phase has `stopPhase` plays when it ends.
private theorem cnt_start_stop_of_mem [NeZero K] {i : Fin K} (hi : i ∈ act N o (stopPhase N o)) :
    cnt N o i (start N o (stopPhase N o)) = stopPhase N o := by
  rw [cnt_start, filter_true_of_mem, card_range]
  intro s' hs'
  rw [mem_range] at hs'
  exact ⟨go_of_lt_stopPhase hs', act_anti hs'.le hi⟩

-- An arm other than the final arm has at most as many plays as phases in which it is active.
private theorem cnt_le_of_ne_final [NeZero K] {i : Fin K} (hi : i ≠ final N o) (t : ℕ) :
    cnt N o i t ≤ ((range (stopPhase N o)).filter fun s => i ∈ act N o s).card := by
  have h : ∀ t, cnt N o i t ≤ cnt N o i (start N o (stopPhase N o)) := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      by_cases ht : t + 1 ≤ start N o (stopPhase N o)
      · exact cnt_mono i ht
      · rw [cnt_succ, sched_of_stop (by omega)]
        simp only [Ne.symm hi, ↓reduceIte, add_zero]
        exact ih
  refine (h t).trans ?_
  rw [cnt_start]
  exact card_le_card fun s hs => by
    rw [mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.2⟩


end Schedule

/-! ### Causality: the schedule reads only comparisons already observed -/

section Causality

variable {K N : ℕ} [NeZero K] {o o' : Fin (N + 1) → Fin K → Fin K → Bool × Bool} {t : ℕ}

-- The hypothesis: at every size `s`, the comparisons of two arms that both have at least `s`
-- plays before round `t` agree.
private def Agree (o o' : Fin (N + 1) → Fin K → Fin K → Bool × Bool) (t : ℕ) : Prop :=
  ∀ (s : Fin (N + 1)) (i j : Fin K), (s : ℕ) ≤ cnt N o i t → (s : ℕ) ≤ cnt N o j t →
    o s i j = o' s i j

-- Under `Agree`, the active sets agree up to every phase begun before round `t`.
private theorem act_congr (h : Agree o o' t) :
    ∀ s, start N o s ≤ t → ∀ s' ≤ s, act N o s' = act N o' s' := by
  intro s
  induction s with
  | zero => intro _ s' hs'; obtain rfl : s' = 0 := by omega
            rfl
  | succ s ih =>
    intro hst s' hs'
    have hs : start N o s ≤ t := (start_mono (Nat.le_succ s)).trans hst
    rcases Nat.lt_or_ge s' (s + 1) with hlt | hge
    · exact ih hs s' (by omega)
    obtain rfl : s' = s + 1 := by omega
    have hA := ih hs s le_rfl
    by_cases hg : go N o s
    · have hg' : go N o' s := by unfold go at hg ⊢; rw [← hA]; exact hg
      have hk : keep N o ⟨s + 1, by have := hg.1; omega⟩ (act N o s) =
          keep N o' ⟨s + 1, by have := hg.1; omega⟩ (act N o' s) := by
        rw [← hA]
        unfold keep
        refine filter_congr fun i hi => ?_
        have hci : s + 1 ≤ cnt N o i t :=
          (cnt_start_succ_of_mem hg hi).symm.le.trans (cnt_mono i hst)
        refine forall₂_congr fun j hj => ?_
        have hcj : s + 1 ≤ cnt N o j t :=
          (cnt_start_succ_of_mem hg hj).symm.le.trans (cnt_mono j hst)
        rw [h ⟨s + 1, by have := hg.1; omega⟩ i j hci hcj]
      rw [act_succ_of_go hg, act_succ_of_go hg', hk]
      split_ifs
      · rfl
      · exact hA
    · have hg' : ¬ go N o' s := by unfold go at hg ⊢; rw [← hA]; exact hg
      rw [act_succ_of_not_go hg, act_succ_of_not_go hg', hA]

-- Under `Agree`, the played phases agree up to every phase begun before round `t`.
private theorem go_congr (h : Agree o o' t) {s : ℕ} (hs : start N o s ≤ t) {s' : ℕ}
    (hs' : s' ≤ s) : go N o s' ↔ go N o' s' := by
  unfold go; rw [act_congr h s hs s' hs']

-- Under `Agree`, the first rounds agree up to the phase after one begun before `t`.
private theorem start_congr (h : Agree o o' t) {s : ℕ} (hs : start N o s ≤ t) :
    ∀ s' ≤ s + 1, start N o s' = start N o' s' := by
  intro s' hs'
  induction s' with
  | zero => rfl
  | succ s' ih =>
    rw [start, start, ih (by omega), act_congr h s hs s' (by omega)]
    simp only [go_congr h hs (show s' ≤ s by omega)]

-- Under `Agree`, the phases of round `t` agree.
private theorem phaseOf_congr (h : Agree o o' t) : phaseOf N o' t = phaseOf N o t := by
  set p := phaseOf N o t with hp
  have hle : p ≤ N := Nat.findGreatest_le N
  have hP : start N o p ≤ t :=
    Nat.findGreatest_spec (P := fun s => start N o s ≤ t) (Nat.zero_le N) (Nat.zero_le t)
  rw [phaseOf, Nat.findGreatest_eq_iff]
  refine ⟨hle, fun _ => by rw [← start_congr h hP p (by omega)]; exact hP, fun k hk hkN => ?_⟩
  have hnot : ¬ start N o (p + 1) ≤ t :=
    Nat.findGreatest_is_greatest (P := fun s => start N o s ≤ t)
      (lt_of_eq_of_lt rfl (Nat.lt_succ_self p)) (by omega)
  have e := start_congr h hP (p + 1) le_rfl
  have hm := start_mono (N := N) (o := o') (show p + 1 ≤ k by omega)
  omega

-- Under `Agree`, the numbers of phases agree once the last phase has begun.
private theorem stopPhase_congr (h : Agree o o' t) {s : ℕ} (hs : start N o s ≤ t)
    (hst : stopPhase N o ≤ s) : stopPhase N o' = stopPhase N o := by
  rw [stopPhase, Nat.find_eq_iff]
  refine ⟨?_, fun m hm => ?_⟩
  · rw [← go_congr h hs hst]; exact not_go_stopPhase
  · rw [not_not, ← go_congr h hs (by omega)]; exact go_of_lt_stopPhase hm

-- Under `Agree`, the arms of round `t` agree.
private theorem sched_congr (h : Agree o o' t) : sched N o' t = sched N o t := by
  set p := phaseOf N o t with hp
  have hle : p ≤ N := Nat.findGreatest_le N
  have hP : start N o p ≤ t :=
    Nat.findGreatest_spec (P := fun s => start N o s ≤ t) (Nat.zero_le N) (Nat.zero_le t)
  have hA := act_congr h p hP p le_rfl
  have hG := go_congr h hP (le_refl p)
  have hS := start_congr h hP
  unfold sched
  rw [phaseOf_congr h, ← hp, ← hS (p + 1) le_rfl, ← hS p (by omega), ← hA]
  split_ifs with hc' hc hc
  · rfl
  · exact absurd ⟨hG.2 hc'.1, hc'.2⟩ hc
  · exact absurd ⟨hG.1 hc.1, hc.2⟩ hc'
  · -- The last phase is over.
    have hng : ¬ go N o p := by
      intro hg
      have hnot : ¬ start N o (p + 1) ≤ t :=
        Nat.findGreatest_is_greatest (P := fun s => start N o s ≤ t)
          (lt_of_eq_of_lt rfl (Nat.lt_succ_self p)) (by have := hg.1; omega)
      exact hc ⟨hg, by omega⟩
    have hSp : stopPhase N o ≤ p := Nat.find_min' _ hng
    have hSS := stopPhase_congr h hP hSp
    have hAS := act_congr h p hP (stopPhase N o) hSp
    have hSt : start N o (stopPhase N o) ≤ t := (start_mono hSp).trans hP
    have hb : best N o' = best N o := by
      have h1 := stopPhase_le (N := N) (o := o')
      have h2 := stopPhase_le (N := N) (o := o)
      have hfin : (⟨min (stopPhase N o') N, by omega⟩ : Fin (N + 1)) =
          ⟨min (stopPhase N o) N, by omega⟩ :=
        Fin.ext (by simp only [hSS])
      unfold best
      rw [hfin, hSS, ← hAS]
      refine filter_congr fun i hi => forall₂_congr fun j hj => ?_
      have hm : ((⟨min (stopPhase N o) N, by omega⟩ : Fin (N + 1)) : ℕ) = stopPhase N o :=
        min_eq_left stopPhase_le
      rw [h _ i j (by rw [hm, ← cnt_start_stop_of_mem hi]; exact cnt_mono i hSt)
        (by rw [hm, ← cnt_start_stop_of_mem hj]; exact cnt_mono j hSt)]
    unfold final
    rw [hb]

end Causality

/-! ### The run of the policy follows the schedule of the reward stacks -/

section Run

variable {K N : ℕ} [NeZero K] (cmpOf : (ℕ → Fin K → ℝ) → Fin (N + 1) → Fin K → Fin K → Bool × Bool)

-- The reward table read off a history: entry `m` of arm `i` is the reward of the `(m + 1)`-th
-- play of arm `i`, and `0` if there is none.
private def tab {t : ℕ} (h : History K t) : ℕ → Fin K → ℝ := fun m i => nthReward i h m

-- The comparisons at size `s` of two arms read only their first `s` entries.
private def Local : Prop :=
  ∀ (r r' : ℕ → Fin K → ℝ) (s : Fin (N + 1)) (i j : Fin K),
    (∀ m < (s : ℕ), r m i = r' m i ∧ r m j = r' m j) → cmpOf r s i j = cmpOf r' s i j

-- The policy: the schedule of the comparisons of the reward table read off the history.
private def polArm (t : ℕ) (h : History K t) : Fin K := sched N (cmpOf (tab h)) t

-- Along the run of the policy on stacks `x`, the play counts are those of the schedule of
-- the comparisons of `x`, and so is the arm of each round.
private theorem run_sched (hloc : Local cmpOf) (x : ℕ → Fin K → ℝ) :
    ∀ t, (∀ i, pullCount i (detRun (polArm cmpOf) x t) = cnt N (cmpOf x) i t) ∧
      polArm cmpOf t (detRun (polArm cmpOf) x t) = sched N (cmpOf x) t := by
  have key : ∀ t, (∀ i, pullCount i (detRun (polArm cmpOf) x t) = cnt N (cmpOf x) i t) →
      polArm cmpOf t (detRun (polArm cmpOf) x t) = sched N (cmpOf x) t := by
    intro t hc
    refine sched_congr (fun s i j hi hj => hloc _ _ s i j fun m hm => ⟨?_, ?_⟩)
    · change x m i = nthReward i (detRun (polArm cmpOf) x t) m
      rw [nthReward_detRun, hc i]
      simp only [show m < cnt N (cmpOf x) i t by omega, ↓reduceIte]
    · change x m j = nthReward j (detRun (polArm cmpOf) x t) m
      rw [nthReward_detRun, hc j]
      simp only [show m < cnt N (cmpOf x) j t by omega, ↓reduceIte]
  intro t
  induction t with
  | zero =>
    have hc : ∀ i, pullCount i (detRun (polArm cmpOf) x 0) = cnt N (cmpOf x) i 0 := fun i => by
      simp [cnt, pullCount, detRun]
    exact ⟨hc, key 0 hc⟩
  | succ t ih =>
    have hc : ∀ i, pullCount i (detRun (polArm cmpOf) x (t + 1)) =
        cnt N (cmpOf x) i (t + 1) := fun i => by
      rw [detRun_succ, pullCount_snoc, ih.1 i, ih.2, cnt_succ]
    exact ⟨hc, key (t + 1) hc⟩

end Run

/-! ### Estimates on the reward stacks -/

section Stack

variable {K : ℕ} (ν : StochasticBandit K)

-- The coordinate `x m i` of the stacks is measurable.
private theorem measurable_coord (m : ℕ) (i : Fin K) :
    Measurable fun x : ℕ → Fin K → ℝ => x m i :=
  (measurable_pi_apply i).comp (measurable_pi_apply m)

-- The integral of a function of a stack entry is its integral under the law of the arm.
private theorem integral_comp_coord {g : ℝ → ℝ} (hg : Measurable g) (m : ℕ) (i : Fin K) :
    ∫ x, g (x m i) ∂UCB.stackLaw ν = ∫ r, g r ∂ν.law i := by
  rw [← map_stack_apply ν m i, integral_map (measurable_coord m i).aemeasurable
    hg.aestronglyMeasurable]

-- Entries of the stacks lie in `[0, 1]` almost surely, when the laws do.
private theorem ae_coord_mem (hsupp : ∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) :
    ∀ᵐ x ∂UCB.stackLaw ν, ∀ m i, x m i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro m
  rw [ae_all_iff]; intro i
  have h : ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.2 (hsupp i)
  rw [← map_stack_apply ν m i] at h
  exact ae_of_ae_map (measurable_coord m i).aemeasurable h

-- For a function `g` with values in `[0, 1]` on `[0, 1]`, the centred value has second moment at
-- most `1/4`.
private theorem integral_sq_sub_le {L : Measure ℝ} [IsProbabilityMeasure L]
    (hsupp : L (Set.Icc 0 1)ᶜ = 0) {g : ℝ → ℝ} (hg : Measurable g)
    (hg01 : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r, (g r - ∫ y, g y ∂L) ^ 2 ∂L ≤ 1 / 4 := by
  have hae : ∀ᵐ r ∂L, g r ∈ Set.Icc (0 : ℝ) 1 := by
    have h : ∀ᵐ r ∂L, r ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.2 hsupp
    filter_upwards [h] with r hr using hg01 r hr
  have hint : Integrable g L := (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (hae.mono fun r hr => by rw [Real.norm_of_nonneg hr.1]; exact hr.2)
  set c := ∫ y, g y ∂L with hc
  have hc0 : 0 ≤ c := integral_nonneg_of_ae (hae.mono fun r hr => hr.1)
  have hle : ∀ᵐ r ∂L, (g r - c) ^ 2 ≤ g r - 2 * c * g r + c ^ 2 := hae.mono fun r hr => by
    nlinarith [hr.1, hr.2]
  have hint3 : Integrable (fun r => g r - 2 * c * g r) L := hint.sub (hint.const_mul _)
  have hint4 : Integrable (fun r => 2 * c * g r) L := hint.const_mul _
  have hint2 : Integrable (fun r => g r - 2 * c * g r + c ^ 2) L := hint3.add (integrable_const _)
  have hint1 : Integrable (fun r => (g r - c) ^ 2) L :=
    (integrable_const (1 : ℝ)).mono' ((hg.sub_const c).pow_const 2).aestronglyMeasurable
      (hae.mono fun r hr => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have : g r - c ≤ 1 := by
          have : c ≤ 1 := by
            calc c ≤ ∫ _y, (1 : ℝ) ∂L := integral_mono_ae hint (integrable_const 1)
                  (hae.mono fun r hr => hr.2)
              _ = 1 := by simp
          linarith [hr.2, hr.1]
        have : -1 ≤ g r - c := by
          have : c ≤ 1 := by
            calc c ≤ ∫ _y, (1 : ℝ) ∂L := integral_mono_ae hint (integrable_const 1)
                  (hae.mono fun r hr => hr.2)
              _ = 1 := by simp
          linarith [hr.1]
        nlinarith)
  calc ∫ r, (g r - c) ^ 2 ∂L ≤ ∫ r, (g r - 2 * c * g r + c ^ 2) ∂L :=
        integral_mono_ae hint1 hint2 hle
    _ = c - 2 * c * c + c ^ 2 := by
        rw [integral_add hint3 (integrable_const _), integral_sub hint hint4, integral_const_mul,
          integral_const, probReal_univ, one_smul, ← hc]
    _ ≤ 1 / 4 := by nlinarith [sq_nonneg (c - 1 / 2)]

end Stack

/-! ### Averages of the first entries of a stack -/

section Average

variable {K : ℕ} (ν : StochasticBandit K)

-- The entries `g (x m i) - c` of the stacks are independent.
private theorem iIndepFun_comp_coord (i : Fin K) {g : ℝ → ℝ} (hg : Measurable g) (c : ℝ) :
    iIndepFun (fun (m : ℕ) (x : ℕ → Fin K → ℝ) => g (x m i) - c) (UCB.stackLaw ν) :=
  ((iIndepFun_stack ν).precomp (g := fun m : ℕ => (m, i)) fun _ _ h => (Prod.mk.inj h).1).comp
    (fun _ r => g r - c) fun _ => hg.sub_const _

-- The second moment of a sum of `N` independent centred entries with values in `[0, 1]` is at
-- most `N / 4`.
private theorem integral_sum_sq_le (hsupp : ∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) (i : Fin K)
    {g : ℝ → ℝ} (hg : Measurable g) (hg01 : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ∈ Set.Icc (0 : ℝ) 1)
    (N : ℕ) :
    ∫ x, (∑ m ∈ range N, (g (x m i) - ∫ r, g r ∂ν.law i)) ^ 2 ∂UCB.stackLaw ν ≤ N / 4 := by
  set c := ∫ r, g r ∂ν.law i with hc
  set Y : ℕ → (ℕ → Fin K → ℝ) → ℝ := fun m x => g (x m i) - c with hY
  have hYm : ∀ m, Measurable (Y m) := fun m => (hg.comp (measurable_coord m i)).sub_const _
  have hb : ∀ m, ∀ᵐ x ∂UCB.stackLaw ν, |Y m x| ≤ 1 := by
    intro m
    have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := by
      have h : ∀ᵐ r ∂ν.law i, g r ∈ Set.Icc (0 : ℝ) 1 :=
        (show ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1 from mem_ae_iff.2 (hsupp i)).mono
          fun r hr => hg01 r hr
      have hint : Integrable g (ν.law i) := (integrable_const (1 : ℝ)).mono'
        hg.aestronglyMeasurable (h.mono fun r hr => by rw [Real.norm_of_nonneg hr.1]; exact hr.2)
      refine ⟨integral_nonneg_of_ae (h.mono fun r hr => hr.1), ?_⟩
      calc c ≤ ∫ _r, (1 : ℝ) ∂ν.law i := integral_mono_ae hint (integrable_const 1)
            (h.mono fun r hr => hr.2)
        _ = 1 := by simp
    filter_upwards [ae_coord_mem ν hsupp] with x hx
    have := hg01 _ (hx m i)
    rw [abs_le]
    constructor <;> linarith [this.1, this.2, hc01.1, hc01.2]
  have hint : ∀ m, Integrable (Y m) (UCB.stackLaw ν) := fun m =>
    (integrable_const (1 : ℝ)).mono' (hYm m).aestronglyMeasurable
      ((hb m).mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
  have hint2 : ∀ m l, Integrable (fun x => Y m x * Y l x) (UCB.stackLaw ν) := fun m l =>
    (integrable_const (1 : ℝ)).mono' ((hYm m).mul (hYm l)).aestronglyMeasurable
      (((hb m).and (hb l)).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (Y m x), abs_nonneg (Y l x), hx.1, hx.2])
  have hmean : ∀ m, ∫ x, Y m x ∂UCB.stackLaw ν = 0 := fun m => by
    have hg' : Integrable (fun x : ℕ → Fin K → ℝ => g (x m i)) (UCB.stackLaw ν) :=
      ((hint m).add (integrable_const c)).congr (ae_of_all _ fun x => by simp [hY])
    rw [integral_sub hg' (integrable_const c),
      integral_comp_coord ν hg m i, integral_const, probReal_univ, one_smul, sub_self]
  have hind := iIndepFun_comp_coord ν i hg c
  have hcross : ∀ m l, m ≠ l → ∫ x, Y m x * Y l x ∂UCB.stackLaw ν = 0 := fun m l hml => by
    have := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral (hind.indepFun hml)
      (hYm m).aestronglyMeasurable (hYm l).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, hmean, zero_mul]
  have hdiag : ∀ m, ∫ x, Y m x * Y m x ∂UCB.stackLaw ν ≤ 1 / 4 := fun m => by
    have e : (fun x => Y m x * Y m x) = fun x => (fun r => (g r - c) ^ 2) (x m i) := by
      funext x; simp only [hY]; ring
    rw [e, integral_comp_coord ν ((hg.sub_const c).pow_const 2) m i]
    exact integral_sq_sub_le (hsupp i) hg hg01
  have e : (fun x => (∑ m ∈ range N, Y m x) ^ 2) =
      fun x => ∑ m ∈ range N, ∑ l ∈ range N, Y m x * Y l x := by
    funext x; rw [sq, sum_mul_sum]
  change ∫ x, (∑ m ∈ range N, Y m x) ^ 2 ∂UCB.stackLaw ν ≤ N / 4
  rw [e, integral_finsetSum _ fun m _ => integrable_finsetSum _ fun l _ => hint2 m l]
  calc ∑ m ∈ range N, ∫ x, ∑ l ∈ range N, Y m x * Y l x ∂UCB.stackLaw ν
      = ∑ m ∈ range N, ∫ x, Y m x * Y m x ∂UCB.stackLaw ν := by
        refine sum_congr rfl fun m hm => ?_
        rw [integral_finsetSum _ fun l _ => hint2 m l, sum_eq_single m
          (fun l _ hlm => hcross m l (Ne.symm hlm)) (fun h => absurd hm h)]
    _ ≤ ∑ _m ∈ range N, (1 / 4 : ℝ) := sum_le_sum fun m _ => hdiag m
    _ = N / 4 := by rw [sum_const, card_range, nsmul_eq_mul]; ring

-- The mean absolute deviation of the average of the first `N ≥ 1` entries is at most
-- `1 / (2 √N)`.
private theorem integral_abs_avg_le (hsupp : ∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) (i : Fin K)
    {g : ℝ → ℝ} (hg : Measurable g) (hg01 : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ x, |(∑ m ∈ range N, g (x m i)) / N - ∫ r, g r ∂ν.law i| ∂UCB.stackLaw ν ≤
      1 / (2 * √N) := by
  set c := ∫ r, g r ∂ν.law i
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNR
  set a : ℝ := 1 / (2 * √N) with ha
  have ha0 : 0 < a := by positivity
  set Z : (ℕ → Fin K → ℝ) → ℝ := fun x => ∑ m ∈ range N, (g (x m i) - c) with hZ
  have hZm : Measurable Z := Finset.measurable_sum _ fun m _ =>
    (hg.comp (measurable_coord m i)).sub_const _
  have hpt : ∀ x, |(∑ m ∈ range N, g (x m i)) / N - c| ≤ (Z x ^ 2 / (N ^ 2 * a) + a) / 2 := by
    intro x
    have e : (∑ m ∈ range N, g (x m i)) / N - c = Z x / N := by
      simp only [hZ]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; field_simp
    rw [e, abs_div, abs_of_pos hNR]
    have h1 : 0 ≤ (|Z x| / N - a) ^ 2 := sq_nonneg _
    have h2 : (|Z x| / N) ^ 2 = Z x ^ 2 / N ^ 2 := by rw [div_pow, sq_abs]
    have : |Z x| / N ≤ ((|Z x| / N) ^ 2 / a + a) / 2 := by
      rw [div_add' _ _ _ ha0.ne', div_div, le_div_iff₀ (by positivity)]
      nlinarith
    rw [h2, div_div] at this
    exact this
  have hbZ : ∀ᵐ x ∂UCB.stackLaw ν, |Z x| ≤ N := by
    have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := by
      have h : ∀ᵐ r ∂ν.law i, g r ∈ Set.Icc (0 : ℝ) 1 :=
        (show ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1 from mem_ae_iff.2 (hsupp i)).mono
          fun r hr => hg01 r hr
      have hint : Integrable g (ν.law i) := (integrable_const (1 : ℝ)).mono'
        hg.aestronglyMeasurable (h.mono fun r hr => by rw [Real.norm_of_nonneg hr.1]; exact hr.2)
      refine ⟨integral_nonneg_of_ae (h.mono fun r hr => hr.1), ?_⟩
      calc c ≤ ∫ _r, (1 : ℝ) ∂ν.law i := integral_mono_ae hint (integrable_const 1)
            (h.mono fun r hr => hr.2)
        _ = 1 := by simp
    filter_upwards [ae_coord_mem ν hsupp] with x hx
    calc |Z x| ≤ ∑ m ∈ range N, |g (x m i) - c| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ range N, (1 : ℝ) := sum_le_sum fun m _ => by
          have := hg01 _ (hx m i)
          rw [abs_le]; constructor <;> linarith [this.1, this.2, hc01.1, hc01.2]
      _ = N := by simp
  have hZ2 : Integrable (fun x => Z x ^ 2) (UCB.stackLaw ν) :=
    (integrable_const ((N : ℝ) ^ 2)).mono' (hZm.pow_const 2).aestronglyMeasurable
      (hbZ.mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hR : Integrable (fun x => (Z x ^ 2 / (N ^ 2 * a) + a) / 2) (UCB.stackLaw ν) :=
    ((hZ2.div_const _).add (integrable_const _)).div_const _
  have hL : Integrable (fun x => |(∑ m ∈ range N, g (x m i)) / N - c|) (UCB.stackLaw ν) :=
    hR.mono' ((continuous_abs.measurable.comp (((Finset.measurable_sum _ fun m _ =>
      hg.comp (measurable_coord m i)).div_const _).sub_const _)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt x)
  have hsum := integral_sum_sq_le ν hsupp i hg hg01 N
  calc ∫ x, |(∑ m ∈ range N, g (x m i)) / N - c| ∂UCB.stackLaw ν
      ≤ ∫ x, (Z x ^ 2 / (N ^ 2 * a) + a) / 2 ∂UCB.stackLaw ν := integral_mono hL hR hpt
    _ = ((∫ x, Z x ^ 2 ∂UCB.stackLaw ν) / (N ^ 2 * a) + a) / 2 := by
        rw [integral_div, integral_add (hZ2.div_const _) (integrable_const _), integral_div,
          integral_const, probReal_univ, one_smul]
    _ ≤ ((N / 4) / (N ^ 2 * a) + a) / 2 := by gcongr
    _ = a := by
        rw [ha]
        field_simp
        rw [Real.sq_sqrt hNR.le]
        ring

end Average

/-! ### The policy -/

section Policy

variable {K : ℕ}

-- The empirical mean-variance of the first `s` entries of arm `i` of a table:
-- `avg(x²) - avg(x)² - ρ avg(x)`.
private noncomputable def mvHat (ρ : ℝ) (r : ℕ → Fin K → ℝ) (i : Fin K) (s : ℕ) : ℝ :=
  (∑ m ∈ range s, r m i ^ 2) / s - ((∑ m ∈ range s, r m i) / s) ^ 2 -
    ρ * ((∑ m ∈ range s, r m i) / s)

-- The confidence radius `(3 + ρ) √(log n / s)`.
private noncomputable def rad (n : ℕ) (ρ : ℝ) (s : ℕ) : ℝ := (3 + ρ) * √(Real.log n / s)

-- The number of phases `⌈n^{2/3}⌉`.
private noncomputable def numPhases (n : ℕ) : ℕ := ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊

-- The comparisons of a table: at size `s`, whether `M̂_i(s) ≤ M̂_j(s) + 2 rad(s)` and whether
-- `M̂_i(s) ≤ M̂_j(s)`.
private noncomputable def cmpOf (n : ℕ) (ρ : ℝ) (r : ℕ → Fin K → ℝ) :
    Fin (numPhases n + 1) → Fin K → Fin K → Bool × Bool := fun s i j =>
  (decide (mvHat ρ r i s ≤ mvHat ρ r j s + 2 * rad n ρ s), decide (mvHat ρ r i s ≤ mvHat ρ r j s))

-- The empirical mean-variance of `s` entries reads only the first `s` entries.
private theorem mvHat_congr {ρ : ℝ} {r r' : ℕ → Fin K → ℝ} {i : Fin K} {s : ℕ}
    (h : ∀ m < s, r m i = r' m i) : mvHat ρ r i s = mvHat ρ r' i s := by
  have h1 : ∑ m ∈ range s, r m i = ∑ m ∈ range s, r' m i :=
    sum_congr rfl fun m hm => h m (mem_range.1 hm)
  have h2 : ∑ m ∈ range s, r m i ^ 2 = ∑ m ∈ range s, r' m i ^ 2 :=
    sum_congr rfl fun m hm => by rw [h m (mem_range.1 hm)]
  unfold mvHat; rw [h1, h2]

-- The comparisons are local.
private theorem local_cmpOf (n : ℕ) (ρ : ℝ) : Local (cmpOf (K := K) n ρ) := by
  intro r r' s i j h
  unfold cmpOf
  rw [mvHat_congr fun m hm => (h m hm).1, mvHat_congr fun m hm => (h m hm).2]

-- The empirical mean-variance of the table of a history is measurable.
private theorem measurable_mvHat_tab (ρ : ℝ) (i : Fin K) (s t : ℕ) :
    Measurable fun h : History K t => mvHat ρ (tab h) i s := by
  have h1 : Measurable fun h : History K t => ∑ m ∈ range s, tab h m i :=
    Finset.measurable_sum _ fun m _ => measurable_nthReward i m
  have h2 : Measurable fun h : History K t => ∑ m ∈ range s, tab h m i ^ 2 :=
    Finset.measurable_sum _ fun m _ => (measurable_nthReward i m).pow_const 2
  exact ((h2.div_const _).sub ((h1.div_const _).pow_const 2)).sub
    (measurable_const.mul (h1.div_const _))

-- The comparisons of the table of a history are measurable.
private theorem measurable_cmpOf_tab (n : ℕ) (ρ : ℝ) (t : ℕ) :
    Measurable fun h : History K t => cmpOf n ρ (tab h) := by
  refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  refine Measurable.prodMk (measurable_to_bool ?_) (measurable_to_bool ?_)
  · simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact measurableSet_le (measurable_mvHat_tab ρ i s t)
      ((measurable_mvHat_tab ρ j s t).add_const _)
  · simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact measurableSet_le (measurable_mvHat_tab ρ i s t) (measurable_mvHat_tab ρ j s t)

-- The arm chosen by the policy is a measurable function of the history.
private theorem measurable_polArm [NeZero K] (n : ℕ) (ρ : ℝ) (t : ℕ) :
    Measurable (polArm (cmpOf (K := K) n ρ) t) :=
  (measurable_of_countable fun c => sched (numPhases n) c t).comp (measurable_cmpOf_tab n ρ t)

-- The policy as a `Policy`.
private noncomputable def elimPolicy (K : ℕ) [NeZero K] (n : ℕ) (ρ : ℝ) : Policy K where
  kernel t := Kernel.deterministic _ (measurable_polArm (K := K) n ρ t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_polArm n ρ t)

-- The policy plays the arm `polArm` with probability one.
private theorem elimPolicy_kernel [NeZero K] (n : ℕ) (ρ : ℝ) (t : ℕ) (h : History K t) :
    (elimPolicy K n ρ).kernel t h = Measure.dirac (polArm (cmpOf n ρ) t h) :=
  Kernel.deterministic_apply (measurable_polArm n ρ t) h

-- The first comparison is the elimination test.
private theorem cmpOf_fst {n : ℕ} {ρ : ℝ} {r : ℕ → Fin K → ℝ} {s : Fin (numPhases n + 1)}
    {i j : Fin K} : (cmpOf n ρ r s i j).1 = true ↔
      mvHat ρ r i s ≤ mvHat ρ r j s + 2 * rad n ρ s := by
  simp [cmpOf]

-- The second comparison compares the empirical mean-variances.
private theorem cmpOf_snd {n : ℕ} {ρ : ℝ} {r : ℕ → Fin K → ℝ} {s : Fin (numPhases n + 1)}
    {i j : Fin K} : (cmpOf n ρ r s i j).2 = true ↔ mvHat ρ r i s ≤ mvHat ρ r j s := by
  simp [cmpOf]

-- The final arm is active after the last phase and has the least empirical mean-variance there.
private theorem final_spec [NeZero K] (n : ℕ) (ρ : ℝ) (r : ℕ → Fin K → ℝ) :
    final (numPhases n) (cmpOf n ρ r) ∈
      act (numPhases n) (cmpOf n ρ r) (stopPhase (numPhases n) (cmpOf n ρ r)) ∧
    ∀ j ∈ act (numPhases n) (cmpOf n ρ r) (stopPhase (numPhases n) (cmpOf n ρ r)),
      mvHat ρ r (final (numPhases n) (cmpOf n ρ r)) (stopPhase (numPhases n) (cmpOf n ρ r)) ≤
        mvHat ρ r j (stopPhase (numPhases n) (cmpOf n ρ r)) := by
  have hmin : min (stopPhase (numPhases n) (cmpOf n ρ r)) (numPhases n) =
      stopPhase (numPhases n) (cmpOf n ρ r) := min_eq_left stopPhase_le
  obtain ⟨i0, hi0, hmin0⟩ := (act (numPhases n) (cmpOf n ρ r)
    (stopPhase (numPhases n) (cmpOf n ρ r))).exists_min_image
    (fun i => mvHat ρ r i (stopPhase (numPhases n) (cmpOf n ρ r))) (act_nonempty _)
  have hne : (best (numPhases n) (cmpOf n ρ r)).Nonempty := ⟨i0, mem_filter.2 ⟨hi0, fun j hj => by
    rw [cmpOf_snd]; simp only [hmin]; exact hmin0 j hj⟩⟩
  have hmem : final (numPhases n) (cmpOf n ρ r) ∈ best (numPhases n) (cmpOf n ρ r) := by
    unfold final; simp only [hne, ↓reduceDIte]; exact min'_mem _ _
  obtain ⟨h1, h2⟩ := mem_filter.1 hmem
  refine ⟨h1, fun j hj => ?_⟩
  have := h2 j hj
  rw [cmpOf_snd] at this
  simpa only [hmin] using this

end Policy

/-! ### Elimination on good stacks -/

section Good

variable {K : ℕ} [NeZero K] (n : ℕ) (ρ : ℝ) (MV : Fin K → ℝ) (x : ℕ → Fin K → ℝ)

-- The good event: every empirical mean-variance of at most `N` entries is within the radius.
private def Good : Prop :=
  ∀ i s, 1 ≤ s → s ≤ numPhases n → |mvHat ρ x i s - MV i| < rad n ρ s

variable {n ρ MV x}

-- On the good event, an arm of least mean-variance passes every test.
omit [NeZero K] in
private theorem pass_of_good (hG : Good n ρ MV x) {istar : Fin K} (hbest : ∀ j, MV istar ≤ MV j)
    {s : ℕ} (hs : s + 1 ≤ numPhases n) (j : Fin K) :
    (cmpOf n ρ x ⟨s + 1, by omega⟩ istar j).1 = true := by
  rw [cmpOf_fst]
  have h1 := abs_lt.1 (hG istar (s + 1) (by omega) hs)
  have h2 := abs_lt.1 (hG j (s + 1) (by omega) hs)
  have := hbest j
  simp only
  linarith [h1.1, h1.2, h2.1, h2.2]

-- On the good event, an arm of least mean-variance stays active.
omit [NeZero K] in
private theorem best_mem_act (hG : Good n ρ MV x) {istar : Fin K} (hbest : ∀ j, MV istar ≤ MV j) :
    ∀ s, istar ∈ act (numPhases n) (cmpOf n ρ x) s := by
  intro s
  induction s with
  | zero => exact mem_univ _
  | succ s ih => exact mem_act_succ ih fun hs j _ => pass_of_good hG hbest hs j

-- On the good event, the mean-variance of the final arm exceeds the least one by at most the
-- deviations at `N` entries.
private theorem final_gap_le (hG : Good n ρ MV x) {istar : Fin K}
    (hbest : ∀ j, MV istar ≤ MV j) :
    MV (final (numPhases n) (cmpOf n ρ x)) - MV istar ≤
      ∑ i, |mvHat ρ x i (numPhases n) - MV i| := by
  obtain ⟨hb, hbmin⟩ := final_spec n ρ x
  have hstar := best_mem_act hG hbest (stopPhase (numPhases n) (cmpOf n ρ x))
  have h0 : ∀ i, 0 ≤ |mvHat ρ x i (numPhases n) - MV i| := fun i => abs_nonneg _
  by_cases hbs : final (numPhases n) (cmpOf n ρ x) = istar
  · rw [hbs, sub_self]; exact sum_nonneg fun i _ => h0 i
  rcases (stopPhase_le (N := numPhases n) (o := cmpOf n ρ x)).lt_or_eq with hlt | heq
  · -- Fewer than `N` phases: one arm is left.
    have hng := not_go_stopPhase (N := numPhases n) (o := cmpOf n ρ x)
    have hcard : (act (numPhases n) (cmpOf n ρ x)
        (stopPhase (numPhases n) (cmpOf n ρ x))).card ≤ 1 := by
      by_contra hc
      exact hng ⟨by omega, by omega⟩
    exact absurd (card_le_one.1 hcard _ hb istar hstar) hbs
  · have hle := hbmin istar hstar
    rw [heq] at hle
    have e1 := le_abs_self (MV (final (numPhases n) (cmpOf n ρ x)) -
      mvHat ρ x (final (numPhases n) (cmpOf n ρ x)) (numPhases n))
    have e2 := le_abs_self (mvHat ρ x istar (numPhases n) - MV istar)
    rw [abs_sub_comm] at e1
    have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ {final (numPhases n) (cmpOf n ρ x),
      istar}) fun i _ _ => h0 i
    rw [sum_pair hbs] at hsum
    linarith

-- The phase at which arm `i` with gap `Δ` leaves on the good event.
private noncomputable def exitPhase (n : ℕ) (ρ Δ : ℝ) : ℕ :=
  ⌊16 * (3 + ρ) ^ 2 * Real.log n / Δ ^ 2⌋₊ + 1

-- At its exit phase, four radii are smaller than the gap.
private theorem four_rad_lt (hρ : 0 ≤ ρ) {Δ : ℝ} (hΔ : 0 < Δ) (hn : 1 ≤ n) :
    4 * rad n ρ (exitPhase n ρ Δ) < Δ := by
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  set e := exitPhase n ρ Δ with he_def
  have he : 16 * (3 + ρ) ^ 2 * Real.log n / Δ ^ 2 < e := by
    simp only [he_def, exitPhase, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have he0 : (0 : ℝ) < e := lt_of_le_of_lt (by positivity) he
  have hlt : 16 * (3 + ρ) ^ 2 * (Real.log n / e) < Δ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at he
    rw [← mul_div_assoc, div_lt_iff₀ he0]
    linarith
  have h4 : 4 * rad n ρ e = √(16 * (3 + ρ) ^ 2 * (Real.log n / e)) := by
    rw [rad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by linarith)]
    ring
  rw [h4]
  calc √(16 * (3 + ρ) ^ 2 * (Real.log n / e)) < √(Δ ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
    _ = Δ := Real.sqrt_sq hΔ.le

-- On the good event, if phase `e` (the exit phase of arm `i`) is played, arm `i` is not active
-- after it.
omit [NeZero K] in
private theorem not_mem_act_exit (hρ : 0 ≤ ρ) (hn : 1 ≤ n) (hG : Good n ρ MV x)
    {istar i : Fin K} (hbest : ∀ j, MV istar ≤ MV j) (hgap : MV istar < MV i)
    (hg : go (numPhases n) (cmpOf n ρ x) (exitPhase n ρ (MV i - MV istar) - 1)) :
    i ∉ act (numPhases n) (cmpOf n ρ x) (exitPhase n ρ (MV i - MV istar)) := by
  set e := exitPhase n ρ (MV i - MV istar)
  have he1 : 1 ≤ e := Nat.le_add_left 1 _
  have hs : e - 1 + 1 = e := by omega
  have hmem := best_mem_act hG hbest (e - 1)
  have hrad := four_rad_lt (n := n) hρ (sub_pos.2 hgap) hn
  have hfail : (cmpOf n ρ x ⟨e - 1 + 1, by have := hg.1; omega⟩ i istar).1 = false := by
    rw [Bool.eq_false_iff, ne_eq, cmpOf_fst]
    have h1 := abs_lt.1 (hG i (e - 1 + 1) (by omega) hg.1)
    have h2 := abs_lt.1 (hG istar (e - 1 + 1) (by omega) hg.1)
    simp only [hs] at h1 h2 ⊢
    intro hle
    linarith [h1.1, h1.2, h2.1, h2.2]
  have := not_mem_act_succ hg hmem hfail hmem fun l _ => pass_of_good hG hbest hg.1 l
  rwa [hs] at this

-- On the good event, an arm `i` worse than a best arm is active in at most `exitPhase` phases.
omit [NeZero K] in
private theorem card_active_le (hρ : 0 ≤ ρ) (hn : 1 ≤ n) (hG : Good n ρ MV x) {istar i : Fin K}
    (hbest : ∀ j, MV istar ≤ MV j) (hgap : MV istar < MV i) :
    ((range (stopPhase (numPhases n) (cmpOf n ρ x))).filter fun s =>
      i ∈ act (numPhases n) (cmpOf n ρ x) s).card ≤ exitPhase n ρ (MV i - MV istar) := by
  set e := exitPhase n ρ (MV i - MV istar)
  refine (card_le_card fun s hs => ?_).trans (card_range e).le
  rw [mem_filter, mem_range] at hs
  rw [mem_range]
  by_contra hse
  exact not_mem_act_exit hρ hn hG hbest hgap (go_of_lt_stopPhase (by omega))
    (act_anti (by omega) hs.2)

-- On the good event, with a unique best arm whose gaps are large enough, the final arm is the
-- best arm.
private theorem final_eq_best (hρ : 0 ≤ ρ) (hn : 1 ≤ n) (hG : Good n ρ MV x) {istar : Fin K}
    (hbest : ∀ i ≠ istar, MV istar < MV i)
    (hcond : ∀ i ≠ istar, exitPhase n ρ (MV i - MV istar) ≤ numPhases n) :
    final (numPhases n) (cmpOf n ρ x) = istar := by
  have hle : ∀ j, MV istar ≤ MV j := fun j => by
    by_cases h : j = istar
    · rw [h]
    · exact (hbest j h).le
  have hstar := best_mem_act hG hle (stopPhase (numPhases n) (cmpOf n ρ x))
  have hb := (final_spec n ρ x).1
  by_contra hne
  by_cases heS : exitPhase n ρ (MV (final (numPhases n) (cmpOf n ρ x)) - MV istar) ≤
      stopPhase (numPhases n) (cmpOf n ρ x)
  · have he1 : 1 ≤ exitPhase n ρ (MV (final (numPhases n) (cmpOf n ρ x)) - MV istar) :=
      Nat.le_add_left 1 _
    exact not_mem_act_exit hρ hn hG hle (hbest _ hne) (go_of_lt_stopPhase (by omega))
      (act_anti heS hb)
  · push Not at heS
    have hng := not_go_stopPhase (N := numPhases n) (o := cmpOf n ρ x)
    have hcardS : (act (numPhases n) (cmpOf n ρ x)
        (stopPhase (numPhases n) (cmpOf n ρ x))).card ≤ 1 := by
      by_contra hc
      exact hng ⟨by have := hcond _ hne; omega, by omega⟩
    exact hne (card_le_one.1 hcardS _ hb istar hstar)

end Good

/-! ### Hoeffding's inequality on the stacks -/

section Hoeffding

variable {K : ℕ} (ν : StochasticBandit K)

-- The sum of the first `s` values `g (x m i)` deviates from `s ∫ g` by at least `s √(log n / s)`
-- with probability at most `2 / n²`.
private theorem prob_dev_le (hsupp : ∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) (i : Fin K) {g : ℝ → ℝ}
    (hg : Measurable g) (hg01 : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ∈ Set.Icc (0 : ℝ) 1) {n s : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (UCB.stackLaw ν).real {x | s * √(Real.log n / s) ≤
      |∑ m ∈ range s, g (x m i) - s * ∫ r, g r ∂ν.law i|} ≤ 2 / (n : ℝ) ^ 2 := by
  set c := ∫ r, g r ∂ν.law i with hc
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  set ε := s * √(Real.log n / s) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hX : ∀ m, HasSubgaussianMGF (fun x : ℕ → Fin K → ℝ => g (x m i) - c)
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (UCB.stackLaw ν) := fun m => by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := UCB.stackLaw ν) (a := 0) (b := 1)
      (X := fun x : ℕ → Fin K → ℝ => g (x m i)) (hg.comp (measurable_coord m i)).aemeasurable
      ((ae_coord_mem ν hsupp).mono fun x hx => hg01 _ (hx m i))
    rwa [integral_comp_coord ν hg m i] at h
  have hind := iIndepFun_comp_coord ν i hg c
  have hind' : iIndepFun (fun (m : ℕ) (x : ℕ → Fin K → ℝ) => -(g (x m i) - c)) (UCB.stackLaw ν) :=
    hind.comp (fun _ r => -r) fun _ => measurable_neg
  have h1 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (n := s)
    (fun m _ => hX m) hε0
  have h2 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind' (n := s)
    (fun m _ => (hX m).neg) hε0
  have hpar : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
    simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num
  have hexp : Real.exp (-ε ^ 2 / (2 * s * (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) =
      1 / (n : ℝ) ^ 2 := by
    rw [hpar, hε, mul_pow, Real.sq_sqrt (by positivity)]
    rw [show -((s : ℝ) ^ 2 * (Real.log n / s)) / (2 * s * (1 / 4)) = -(2 * Real.log n) by
      field_simp; ring]
    rw [Real.exp_neg, ← Real.log_rpow hnR, Real.exp_log (by positivity)]
    norm_num
  rw [hexp] at h1 h2
  have hsub : {x : ℕ → Fin K → ℝ | ε ≤ |∑ m ∈ range s, g (x m i) - s * c|} ⊆
      {x | ε ≤ ∑ m ∈ range s, (g (x m i) - c)} ∪ {x | ε ≤ ∑ m ∈ range s, -(g (x m i) - c)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rw [sum_neg_distrib, UCB.sum_range_sub]
    rcases le_abs.1 hx with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := add_le_add h1 h2
    _ = 2 / (n : ℝ) ^ 2 := by ring

end Hoeffding

/-! ### The pseudo-regret of given play counts -/

section Regret

variable {K : ℕ}

-- The pseudo-regret charges at most the gap of an arm `b` and `(D + 4) / n` per play of another
-- arm.
private theorem regret_le_of_arm (T Δ μ : Fin K → ℝ) {n D : ℝ} (b : Fin K) (hn : 0 < n)
    (hT : ∀ i, 0 ≤ T i) (hsum : ∑ i, T i = n) (hΔ0 : ∀ i, 0 ≤ Δ i) (hΔ : ∀ i, Δ i ≤ D)
    (hμ : ∀ i j, (μ i - μ j) ^ 2 ≤ 1) :
    (∑ i, T i * Δ i) / n + 2 / n ^ 2 * ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤
      Δ b + (D + 4) / n * ∑ i ∈ univ.erase b, T i := by
  set S := ∑ i ∈ univ.erase b, T i with hS
  have hSb : T b + S = n := by rw [hS, add_sum_erase _ _ (mem_univ b), hsum]
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => hT i
  have hD0 : 0 ≤ D := (hΔ0 b).trans (hΔ b)
  have h1 : ∑ i, T i * Δ i ≤ n * Δ b + D * S := by
    rw [← add_sum_erase _ _ (mem_univ b), hS, mul_sum]
    have : T b * Δ b ≤ n * Δ b := mul_le_mul_of_nonneg_right (by linarith) (hΔ0 b)
    have : ∑ i ∈ univ.erase b, T i * Δ i ≤ ∑ i ∈ univ.erase b, D * T i :=
      sum_le_sum fun i _ => by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hΔ i) (hT i)
    linarith
  have h2 : ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤ 2 * n * S := by
    have hrow : ∀ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤ T i * (n - T i) := by
      intro i
      calc ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤ ∑ j ∈ univ.erase i, T i * T j :=
            sum_le_sum fun j _ => by
              have := mul_nonneg (hT i) (hT j)
              nlinarith [hμ i j]
        _ = T i * (n - T i) := by
            rw [← mul_sum, sum_erase_eq_sub (mem_univ i), hsum]
    calc ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤ ∑ i, T i * (n - T i) :=
          sum_le_sum fun i _ => hrow i
      _ = n * n - ∑ i, T i ^ 2 := by
          rw [show (fun i => T i * (n - T i)) = fun i => n * T i - T i ^ 2 by funext i; ring,
            sum_sub_distrib, ← mul_sum, hsum]
      _ ≤ n * n - T b ^ 2 := by
          have := single_le_sum (f := fun i => T i ^ 2) (fun i _ => sq_nonneg (T i)) (mem_univ b)
          linarith
      _ ≤ 2 * n * S := by nlinarith
  have e1 : (∑ i, T i * Δ i) / n ≤ Δ b + D / n * S := by
    rw [div_le_iff₀ hn]
    have : (Δ b + D / n * S) * n = n * Δ b + D * S := by field_simp
    linarith
  have e2 : 2 / n ^ 2 * ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤ 4 / n * S := by
    calc 2 / n ^ 2 * ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤
          2 / n ^ 2 * (2 * n * S) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 / n * S := by field_simp; ring
  have : (D + 4) / n * S = D / n * S + 4 / n * S := by ring
  linarith

-- The pseudo-regret is at most `D + 2`.
private theorem regret_le_crude (T Δ μ : Fin K → ℝ) {n D : ℝ} (hn : 0 < n) (hT : ∀ i, 0 ≤ T i)
    (hsum : ∑ i, T i = n) (hΔ : ∀ i, Δ i ≤ D) (hμ : ∀ i j, (μ i - μ j) ^ 2 ≤ 1) :
    (∑ i, T i * Δ i) / n + 2 / n ^ 2 * ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤
      D + 2 := by
  have h1 : ∑ i, T i * Δ i ≤ D * n := by
    rw [← hsum, mul_sum]
    exact sum_le_sum fun i _ => by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hΔ i) (hT i)
  have h2 : ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤ n * n := by
    calc ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤ ∑ i, ∑ j, T i * T j :=
          sum_le_sum fun i _ => (sum_le_sum fun j _ => by
            have := mul_nonneg (hT i) (hT j); nlinarith [hμ i j]).trans
            (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ =>
              mul_nonneg (hT i) (hT j))
      _ = n * n := by rw [← sum_mul_sum, hsum]
  have e1 : (∑ i, T i * Δ i) / n ≤ D := by rw [div_le_iff₀ hn]; linarith
  have e2 : 2 / n ^ 2 * ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 ≤ 2 := by
    calc _ ≤ 2 / n ^ 2 * (n * n) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 := by field_simp
  linarith

-- The pseudo-regret is nonnegative.
private theorem regret_nonneg' (T Δ μ : Fin K → ℝ) {n : ℝ} (hn : 0 < n) (hT : ∀ i, 0 ≤ T i)
    (hΔ0 : ∀ i, 0 ≤ Δ i) :
    0 ≤ (∑ i, T i * Δ i) / n +
      2 / n ^ 2 * ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 := by
  have h1 : 0 ≤ ∑ i, T i * Δ i := sum_nonneg fun i _ => mul_nonneg (hT i) (hΔ0 i)
  have h2 : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hT i) (hT j)) (sq_nonneg _)
  positivity

-- The deviation of the empirical mean-variance is at most the deviation of the average of the
-- squares plus `2 + ρ` times that of the average.
private theorem abs_mv_sub_le {A1 A2 c1 c2 ρ : ℝ} (hA1 : A1 ∈ Set.Icc (0 : ℝ) 1)
    (hc1 : c1 ∈ Set.Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) :
    |(A2 - A1 ^ 2 - ρ * A1) - (c2 - c1 ^ 2 - ρ * c1)| ≤ |A2 - c2| + (2 + ρ) * |A1 - c1| := by
  have e : (A2 - A1 ^ 2 - ρ * A1) - (c2 - c1 ^ 2 - ρ * c1) =
      (A2 - c2) - (A1 - c1) * (A1 + c1) - ρ * (A1 - c1) := by ring
  rw [e]
  have h1 : |(A1 - c1) * (A1 + c1)| ≤ 2 * |A1 - c1| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith [hA1.1, hA1.2,
      hc1.1, hc1.2]) (abs_nonneg _)
  have h2 : |ρ * (A1 - c1)| = ρ * |A1 - c1| := by rw [abs_mul, abs_of_nonneg hρ]
  calc _ ≤ |(A2 - c2) - (A1 - c1) * (A1 + c1)| + |ρ * (A1 - c1)| := abs_sub _ _
    _ ≤ |A2 - c2| + |(A1 - c1) * (A1 + c1)| + |ρ * (A1 - c1)| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by rw [h2]; linarith

end Regret

/-! ### The bandit -/

-- The identity maps `[0, 1]` to itself.
private theorem id01 : ∀ r ∈ Set.Icc (0 : ℝ) 1, (fun r : ℝ => r) r ∈ Set.Icc (0 : ℝ) 1 :=
  fun _ hr => hr

-- The square maps `[0, 1]` to itself.
private theorem sq01 : ∀ r ∈ Set.Icc (0 : ℝ) 1, (fun r : ℝ => r ^ 2) r ∈ Set.Icc (0 : ℝ) 1 :=
  fun r hr => ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩

section Bandit

variable {K : ℕ} (ν : StochasticBandit K) (hsupp : ∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0)
include hsupp

-- The rewards lie in `[0, 1]` almost surely.
private theorem ae_mem (i : Fin K) : ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1 :=
  mem_ae_iff.2 (hsupp i)

-- A measurable function with values in `[0, 1]` on `[0, 1]` is integrable.
private theorem integrable_of_mem {g : ℝ → ℝ} (hg : Measurable g)
    (hg01 : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ∈ Set.Icc (0 : ℝ) 1) (i : Fin K) :
    Integrable g (ν.law i) :=
  (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable ((ae_mem ν hsupp i).mono fun r hr => by
    have := hg01 r hr; rw [Real.norm_of_nonneg this.1]; exact this.2)

-- Its integral lies in `[0, 1]`.
private theorem integral_mem {g : ℝ → ℝ} (hg : Measurable g)
    (hg01 : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ∈ Set.Icc (0 : ℝ) 1) (i : Fin K) :
    ∫ r, g r ∂ν.law i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (ae_mem ν hsupp i).mono fun r hr => hg01 r hr
  refine ⟨integral_nonneg_of_ae (h.mono fun r hr => hr.1), ?_⟩
  calc ∫ r, g r ∂ν.law i ≤ ∫ _r, (1 : ℝ) ∂ν.law i :=
        integral_mono_ae (integrable_of_mem ν hsupp hg hg01 i) (integrable_const 1)
          (h.mono fun r hr => hr.2)
    _ = 1 := by simp


-- The mean-variance is `E x² - (E x)² - ρ E x`.
private theorem mv_eq (ρ : ℝ) (i : Fin K) :
    (∫ x, (x - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i =
      (∫ r, r ^ 2 ∂ν.law i) - (∫ r, r ∂ν.law i) ^ 2 - ρ * ∫ r, r ∂ν.law i := by
  have h1 : Integrable (fun x : ℝ => x) (ν.law i) :=
    integrable_of_mem ν hsupp (g := fun r => r) measurable_id id01 i
  have h2 : Integrable (fun x : ℝ => x ^ 2) (ν.law i) :=
    integrable_of_mem ν hsupp (g := fun r => r ^ 2) (measurable_id.pow_const 2) sq01 i
  have h4 : Integrable (fun x : ℝ => 2 * ν.mean i * x) (ν.law i) := h1.const_mul _
  have e : (fun x : ℝ => (x - ν.mean i) ^ 2) =
      fun x => x ^ 2 - 2 * ν.mean i * x + ν.mean i ^ 2 := by funext x; ring
  have h3 : Integrable (fun x : ℝ => x ^ 2 - 2 * ν.mean i * x) (ν.law i) :=
    h2.sub (h1.const_mul _)
  rw [e, integral_add h3 (integrable_const _), integral_sub h2 h4,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  unfold StochasticBandit.mean
  ring

end Bandit

/-! ### Constants -/

-- The cube root of the horizon.
private theorem cube_root {n : ℕ} (hn : 1 ≤ n) :
    let u : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
    1 ≤ u ∧ u ^ 3 = n ∧ (n : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2 ∧ (n : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / u := by
  intro u
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.one_le_rpow hnR (by norm_num), ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  · rw [Real.rpow_neg (by linarith)]
    exact (one_div _).symm

-- `n^{2/3} ≤ N ≤ 2 n^{2/3}` and `N ≥ 1`.
private theorem numPhases_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((2 : ℝ) / 3) ≤ numPhases n ∧ (numPhases n : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) ∧
      1 ≤ numPhases n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hnR (by norm_num)
  refine ⟨Nat.le_ceil _, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) by linarith)
    unfold numPhases; linarith
  · unfold numPhases
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [ne_eq, Nat.ceil_eq_zero, not_le]; linarith)

/-! ### The bad event -/

section Bad

variable {K : ℕ} (ν : StochasticBandit K) (n : ℕ)

-- The deviation event of the first `s` values `g (x m i)`.
private def devSet (g : ℝ → ℝ) (i : Fin K) (s : ℕ) : Set (ℕ → Fin K → ℝ) :=
  {x | s * √(Real.log n / s) ≤ |∑ m ∈ range s, g (x m i) - s * ∫ r, g r ∂ν.law i|}

-- The number of deviation events, of the averages and of the averages of the squares, at sizes
-- `1, …, N`.
private noncomputable def bad (x : ℕ → Fin K → ℝ) : ℝ :=
  ∑ i, ∑ s ∈ Icc 1 (numPhases n),
    ((devSet ν n (fun r => r) i s).indicator 1 x + (devSet ν n (fun r => r ^ 2) i s).indicator 1 x)

-- The deviation events are measurable.
private theorem measurableSet_devSet {g : ℝ → ℝ} (hg : Measurable g) (i : Fin K) (s : ℕ) :
    MeasurableSet (devSet ν n g i s) :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp
    ((Finset.measurable_sum _ fun m _ => hg.comp (measurable_coord m i)).sub_const _))

-- `bad` is nonnegative.
private theorem bad_nonneg (x : ℕ → Fin K → ℝ) : 0 ≤ bad ν n x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

-- `bad` is integrable.
private theorem integrable_bad : Integrable (bad ν n) (UCB.stackLaw ν) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun s _ =>
    ((integrable_const (1 : ℝ)).indicator (measurableSet_devSet ν n measurable_id i s)).add
      ((integrable_const (1 : ℝ)).indicator
        (measurableSet_devSet ν n (measurable_id.pow_const 2) i s))

-- The expectation of `bad` is at most `4 K N / n²`.
private theorem integral_bad_le (hsupp : ∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) (hn : 1 ≤ n) :
    ∫ x, bad ν n x ∂UCB.stackLaw ν ≤ K * numPhases n * (4 / (n : ℝ) ^ 2) := by
  have hI : ∀ (g : ℝ → ℝ), Measurable g → ∀ i s,
      Integrable ((devSet ν n g i s).indicator (1 : (ℕ → Fin K → ℝ) → ℝ)) (UCB.stackLaw ν) :=
    fun g hg i s => (integrable_const (1 : ℝ)).indicator (measurableSet_devSet ν n hg i s)
  have hInt : ∀ i s, Integrable (fun x => (devSet ν n (fun r => r) i s).indicator
      (1 : (ℕ → Fin K → ℝ) → ℝ) x + (devSet ν n (fun r => r ^ 2) i s).indicator 1 x)
      (UCB.stackLaw ν) := fun i s =>
    (hI (fun r => r) measurable_id i s).add (hI (fun r => r ^ 2) (measurable_id.pow_const 2) i s)
  unfold bad
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun s _ => hInt i s]
  calc ∑ i, ∫ x, ∑ s ∈ Icc 1 (numPhases n), ((devSet ν n (fun r => r) i s).indicator 1 x +
        (devSet ν n (fun r => r ^ 2) i s).indicator 1 x) ∂UCB.stackLaw ν
      ≤ ∑ _i : Fin K, ∑ _s ∈ Icc 1 (numPhases n), (4 / (n : ℝ) ^ 2) := by
        refine sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ fun s _ => hInt i s]
        refine sum_le_sum fun s hs => ?_
        have hs1 := (mem_Icc.1 hs).1
        rw [integral_add (hI (fun r => r) measurable_id i s)
            (hI (fun r => r ^ 2) (measurable_id.pow_const 2) i s),
          integral_indicator_one (measurableSet_devSet ν n (g := fun r => r) measurable_id i s),
          integral_indicator_one (measurableSet_devSet ν n (g := fun r => r ^ 2)
            (measurable_id.pow_const 2) i s)]
        have h1 : (UCB.stackLaw ν).real (devSet ν n (fun r => r) i s) ≤ 2 / (n : ℝ) ^ 2 :=
          prob_dev_le ν hsupp i (g := fun r => r) measurable_id id01 hn hs1
        have h2 : (UCB.stackLaw ν).real (devSet ν n (fun r => r ^ 2) i s) ≤ 2 / (n : ℝ) ^ 2 :=
          prob_dev_le ν hsupp i (g := fun r => r ^ 2) (measurable_id.pow_const 2) sq01 hn hs1
        exact (add_le_add h1 h2).trans_eq (by ring)
    _ = K * numPhases n * (4 / (n : ℝ) ^ 2) := by
        simp only [sum_const, Nat.card_Icc, card_univ, Fintype.card_fin, nsmul_eq_mul,
          add_tsub_cancel_right]
        ring

-- A deviation event at size `s ∈ [1, N]` contributes `1` to `bad`.
private theorem one_le_bad {x : ℕ → Fin K → ℝ} {i : Fin K} {s : ℕ} (hs : s ∈ Icc 1 (numPhases n))
    (h : x ∈ devSet ν n (fun r => r) i s ∨ x ∈ devSet ν n (fun r => r ^ 2) i s) :
    1 ≤ bad ν n x := by
  have hterm : 1 ≤ (devSet ν n (fun r => r) i s).indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x +
      (devSet ν n (fun r => r ^ 2) i s).indicator 1 x := by
    have h0 := Set.indicator_nonneg (s := devSet ν n (fun r => r) i s)
      (f := (1 : (ℕ → Fin K → ℝ) → ℝ)) (fun _ _ => zero_le_one) x
    have h0' := Set.indicator_nonneg (s := devSet ν n (fun r => r ^ 2) i s)
      (f := (1 : (ℕ → Fin K → ℝ) → ℝ)) (fun _ _ => zero_le_one) x
    rcases h with h | h
    · rw [Set.indicator_of_mem h]; simp only [Pi.one_apply]; linarith
    · rw [Set.indicator_of_mem h (1 : (ℕ → Fin K → ℝ) → ℝ)]; simp only [Pi.one_apply]; linarith
  refine hterm.trans ((single_le_sum (f := fun s => (devSet ν n (fun r => r) i s).indicator
    (1 : (ℕ → Fin K → ℝ) → ℝ) x + (devSet ν n (fun r => r ^ 2) i s).indicator 1 x)
    (fun s _ => add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hs).trans ?_)
  exact single_le_sum (f := fun i => ∑ s ∈ Icc 1 (numPhases n),
    ((devSet ν n (fun r => r) i s).indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x +
      (devSet ν n (fun r => r ^ 2) i s).indicator 1 x))
    (fun i _ => sum_nonneg fun s _ => add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (mem_univ i)

-- Outside the deviation events, on stacks with entries in `[0, 1]`, the good event holds.
private theorem good_of_bad_lt (hsupp : ∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {x : ℕ → Fin K → ℝ} (hx : ∀ m i, x m i ∈ Set.Icc (0 : ℝ) 1) (hb : bad ν n x < 1) :
    Good n ρ (fun i => (∫ y, (y - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i) x := by
  intro i s hs1 hsN
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hsI : s ∈ Icc 1 (numPhases n) := mem_Icc.2 ⟨hs1, hsN⟩
  have h1 : x ∉ devSet ν n (fun r => r) i s := fun h => absurd (one_le_bad ν n hsI (Or.inl h))
    (not_le.2 hb)
  have h2 : x ∉ devSet ν n (fun r => r ^ 2) i s := fun h => absurd (one_le_bad ν n hsI (Or.inr h))
    (not_le.2 hb)
  simp only [devSet, Set.mem_ofPred_eq, not_le] at h1 h2
  set e := √(Real.log n / s)
  set c1 := ∫ r, r ∂ν.law i
  set c2 := ∫ r, r ^ 2 ∂ν.law i
  set A1 := (∑ m ∈ range s, x m i) / s
  set A2 := (∑ m ∈ range s, x m i ^ 2) / s
  have hA1 : A1 ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ ∑ m ∈ range s, x m i := sum_nonneg fun m _ => (hx m i).1
    have hle : ∑ m ∈ range s, x m i ≤ s := by
      calc ∑ m ∈ range s, x m i ≤ ∑ _m ∈ range s, (1 : ℝ) := sum_le_sum fun m _ => (hx m i).2
        _ = s := by simp
    exact ⟨div_nonneg h0 hsR.le, (div_le_one hsR).2 hle⟩
  have hc1 : c1 ∈ Set.Icc (0 : ℝ) 1 := integral_mem ν hsupp (g := fun r => r) measurable_id id01 i
  have hd1 : |A1 - c1| < e := by
    have : A1 - c1 = (∑ m ∈ range s, x m i - s * c1) / s := by simp only [A1]; field_simp
    rw [this, abs_div, abs_of_pos hsR, div_lt_iff₀ hsR]; linarith [h1]
  have hd2 : |A2 - c2| < e := by
    have : A2 - c2 = (∑ m ∈ range s, x m i ^ 2 - s * c2) / s := by simp only [A2]; field_simp
    rw [this, abs_div, abs_of_pos hsR, div_lt_iff₀ hsR]; linarith [h2]
  have hmv : mvHat ρ x i s = A2 - A1 ^ 2 - ρ * A1 := rfl
  simp only
  rw [mv_eq ν hsupp ρ i, hmv, rad]
  calc |A2 - A1 ^ 2 - ρ * A1 - (c2 - c1 ^ 2 - ρ * c1)| ≤ |A2 - c2| + (2 + ρ) * |A1 - c1| :=
        abs_mv_sub_le hA1 hc1 hρ
    _ < e + (2 + ρ) * e := by
        have := mul_le_mul_of_nonneg_left hd1.le (show 0 ≤ 2 + ρ by linarith)
        linarith
    _ = (3 + ρ) * e := by ring

end Bad

/-! ### The deviation of the empirical mean-variances at `N` entries -/

section Deviation

variable {K : ℕ} (ν : StochasticBandit K)

-- The empirical mean-variance of the stacks is measurable.
private theorem measurable_mvHat (ρ : ℝ) (i : Fin K) (s : ℕ) :
    Measurable fun x : ℕ → Fin K → ℝ => mvHat ρ x i s := by
  have h1 : Measurable fun x : ℕ → Fin K → ℝ => ∑ m ∈ range s, x m i :=
    Finset.measurable_sum _ fun m _ => measurable_coord m i
  have h2 : Measurable fun x : ℕ → Fin K → ℝ => ∑ m ∈ range s, x m i ^ 2 :=
    Finset.measurable_sum _ fun m _ => (measurable_coord m i).pow_const 2
  exact ((h2.div_const _).sub ((h1.div_const _).pow_const 2)).sub
    (measurable_const.mul (h1.div_const _))

-- The expected sum over the arms of the deviations of `M̂_i(N)` is at most
-- `K (3 + ρ) / (2 √N)`.
private theorem integral_dev_le (hsupp : ∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun x => ∑ i, |mvHat ρ x i N -
      ((∫ y, (y - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i)|) (UCB.stackLaw ν) ∧
    ∫ x, ∑ i, |mvHat ρ x i N - ((∫ y, (y - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i)|
      ∂UCB.stackLaw ν ≤ K * ((3 + ρ) / (2 * √N)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  -- The two averages.
  set D1 : Fin K → (ℕ → Fin K → ℝ) → ℝ := fun i x =>
    |(∑ m ∈ range N, (fun r : ℝ => r) (x m i)) / N - ∫ r, (fun r : ℝ => r) r ∂ν.law i| with hD1
  set D2 : Fin K → (ℕ → Fin K → ℝ) → ℝ := fun i x =>
    |(∑ m ∈ range N, (fun r : ℝ => r ^ 2) (x m i)) / N - ∫ r, (fun r : ℝ => r ^ 2) r ∂ν.law i|
    with hD2
  have hm1 : ∀ i, Measurable (D1 i) := fun i => continuous_abs.measurable.comp
    (((Finset.measurable_sum _ fun m _ => measurable_coord m i).div_const _).sub_const _)
  have hm2 : ∀ i, Measurable (D2 i) := fun i => continuous_abs.measurable.comp
    (((Finset.measurable_sum _ fun m _ => (measurable_coord m i).pow_const 2).div_const _).sub_const
      _)
  have hb1 : ∀ i, ∀ᵐ x ∂UCB.stackLaw ν, D1 i x ≤ 1 := fun i =>
    (ae_coord_mem ν hsupp).mono fun x hx => by
      have hc := integral_mem ν hsupp (g := fun r => r) measurable_id id01 i
      have h0 : 0 ≤ ∑ m ∈ range N, x m i := sum_nonneg fun m _ => (hx m i).1
      have hle : ∑ m ∈ range N, x m i ≤ N := by
        calc ∑ m ∈ range N, x m i ≤ ∑ _m ∈ range N, (1 : ℝ) := sum_le_sum fun m _ => (hx m i).2
          _ = N := by simp
      have hA : (∑ m ∈ range N, x m i) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg h0 hNR.le, (div_le_one hNR).2 hle⟩
      simp only [hD1]
      rw [abs_le]; constructor <;> linarith [hA.1, hA.2, hc.1, hc.2]
  have hb2 : ∀ i, ∀ᵐ x ∂UCB.stackLaw ν, D2 i x ≤ 1 := fun i =>
    (ae_coord_mem ν hsupp).mono fun x hx => by
      have hc := integral_mem ν hsupp (g := fun r => r ^ 2) (measurable_id.pow_const 2) sq01 i
      have h0 : 0 ≤ ∑ m ∈ range N, x m i ^ 2 := sum_nonneg fun m _ => sq_nonneg _
      have hle : ∑ m ∈ range N, x m i ^ 2 ≤ N := by
        calc ∑ m ∈ range N, x m i ^ 2 ≤ ∑ _m ∈ range N, (1 : ℝ) :=
              sum_le_sum fun m _ => (sq01 _ (hx m i)).2
          _ = N := by simp
      have hA : (∑ m ∈ range N, x m i ^ 2) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg h0 hNR.le, (div_le_one hNR).2 hle⟩
      simp only [hD2]
      rw [abs_le]; constructor <;> linarith [hA.1, hA.2, hc.1, hc.2]
  have hi1 : ∀ i, Integrable (D1 i) (UCB.stackLaw ν) := fun i =>
    (integrable_const (1 : ℝ)).mono' (hm1 i).aestronglyMeasurable ((hb1 i).mono fun x hx => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hx)
  have hi2 : ∀ i, Integrable (D2 i) (UCB.stackLaw ν) := fun i =>
    (integrable_const (1 : ℝ)).mono' (hm2 i).aestronglyMeasurable ((hb2 i).mono fun x hx => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hx)
  have hi4 : ∀ i, Integrable (fun x => (2 + ρ) * D1 i x) (UCB.stackLaw ν) := fun i =>
    (hi1 i).const_mul _
  have hi3 : ∀ i, Integrable (fun x => D2 i x + (2 + ρ) * D1 i x) (UCB.stackLaw ν) := fun i =>
    (hi2 i).add (hi4 i)
  have hB : Integrable (fun x => ∑ i, (D2 i x + (2 + ρ) * D1 i x)) (UCB.stackLaw ν) :=
    integrable_finsetSum _ fun i _ => hi3 i
  have hpt : ∀ᵐ x ∂UCB.stackLaw ν, ∑ i, |mvHat ρ x i N -
      ((∫ y, (y - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i)| ≤ ∑ i, (D2 i x + (2 + ρ) * D1 i x) :=
    (ae_coord_mem ν hsupp).mono fun x hx => sum_le_sum fun i _ => by
      have hc := integral_mem ν hsupp (g := fun r => r) measurable_id id01 i
      have h0 : 0 ≤ ∑ m ∈ range N, x m i := sum_nonneg fun m _ => (hx m i).1
      have hle : ∑ m ∈ range N, x m i ≤ N := by
        calc ∑ m ∈ range N, x m i ≤ ∑ _m ∈ range N, (1 : ℝ) := sum_le_sum fun m _ => (hx m i).2
          _ = N := by simp
      have hA : (∑ m ∈ range N, x m i) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg h0 hNR.le, (div_le_one hNR).2 hle⟩
      rw [mv_eq ν hsupp ρ i]
      exact abs_mv_sub_le hA hc hρ
  have hL : Integrable (fun x => ∑ i, |mvHat ρ x i N -
      ((∫ y, (y - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i)|) (UCB.stackLaw ν) :=
    hB.mono' ((Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp
      ((measurable_mvHat ρ i N).sub_const _)).aestronglyMeasurable)
      (hpt.mono fun x hx => by
        rw [Real.norm_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)]; exact hx)
  refine ⟨hL, (integral_mono_ae hL hB hpt).trans ?_⟩
  rw [integral_finsetSum _ fun i _ => hi3 i]
  calc ∑ i, ∫ x, (D2 i x + (2 + ρ) * D1 i x) ∂UCB.stackLaw ν
      ≤ ∑ _i : Fin K, (1 / (2 * √N) + (2 + ρ) * (1 / (2 * √N))) := by
        refine sum_le_sum fun i _ => ?_
        rw [integral_add (hi2 i) (hi4 i), integral_const_mul]
        have h1 : ∫ x, D1 i x ∂UCB.stackLaw ν ≤ 1 / (2 * √N) :=
          integral_abs_avg_le ν hsupp i (g := fun r => r) measurable_id id01 hN
        have h2 : ∫ x, D2 i x ∂UCB.stackLaw ν ≤ 1 / (2 * √N) :=
          integral_abs_avg_le ν hsupp i (g := fun r => r ^ 2) (measurable_id.pow_const 2) sq01 hN
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 + ρ by linarith)
        linarith
    _ = K * ((3 + ρ) / (2 * √N)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Deviation

/-! ### Pathwise bounds on the pseudo-regret -/

section Pathwise

variable {K : ℕ} [NeZero K] (ν : StochasticBandit K) (hsupp : ∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0)
  {ρ : ℝ} (hρ : 0 ≤ ρ) {n : ℕ} (hn : 1 ≤ n)

-- The pseudo-regret of play counts `T` over `n` rounds, with gaps `Δ` and means `μ`.
private noncomputable def regExpr (n : ℝ) (T Δ μ : Fin K → ℝ) : ℝ :=
  (∑ i, T i * Δ i) / n + 2 / n ^ 2 * ∑ i, ∑ j ∈ univ.erase i, T i * T j * (μ i - μ j) ^ 2

-- The mean-variances.
private noncomputable def mvOf (ρ : ℝ) (i : Fin K) : ℝ :=
  (∫ y, (y - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i

-- The gaps.
private noncomputable def gapOf (ρ : ℝ) (i : Fin K) : ℝ :=
  mvOf ν ρ i - univ.inf' univ_nonempty (mvOf ν ρ)

-- The play counts of the policy over `n` rounds on stacks `x`.
private noncomputable def playsOf (n : ℕ) (ρ : ℝ) (x : ℕ → Fin K → ℝ) (i : Fin K) : ℝ :=
  pullCount i (detRun (polArm (cmpOf n ρ)) x n)

-- The means lie in `[0, 1]`.
include hsupp in
omit [NeZero K] in
private theorem mean_mem (i : Fin K) : ν.mean i ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem ν hsupp (g := fun r => r) measurable_id id01 i

-- The mean-variances lie in `[-ρ, 1/4]`.
include hsupp hρ in
omit [NeZero K] in
private theorem mvOf_mem (i : Fin K) : mvOf ν ρ i ∈ Set.Icc (-ρ) (1 / 4) := by
  have hc1 := mean_mem ν hsupp i
  have hv : 0 ≤ ∫ y, (y - ν.mean i) ^ 2 ∂ν.law i := integral_nonneg fun y => sq_nonneg _
  have h2 : ∫ r, r ^ 2 ∂ν.law i ≤ ∫ r, r ∂ν.law i :=
    integral_mono_ae (integrable_of_mem ν hsupp (g := fun r => r ^ 2) (measurable_id.pow_const 2)
      sq01 i) (integrable_of_mem ν hsupp (g := fun r => r) measurable_id id01 i)
      ((ae_mem ν hsupp i).mono fun r hr => by nlinarith [hr.1, hr.2])
  have e := mv_eq ν hsupp ρ i
  have hm : ν.mean i = ∫ r, r ∂ν.law i := rfl
  unfold mvOf
  constructor
  · nlinarith [hc1.1, hc1.2]
  · rw [e, ← hm]; nlinarith [hc1.1, hc1.2, sq_nonneg (ν.mean i - 1 / 2)]

-- The gaps lie in `[0, 1/4 + ρ]`.
include hsupp hρ in
private theorem gapOf_mem (i : Fin K) : gapOf ν ρ i ∈ Set.Icc 0 (1 / 4 + ρ) := by
  have h1 := mvOf_mem ν hsupp hρ i
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty (mvOf ν ρ)
  have h2 := mvOf_mem ν hsupp hρ j
  unfold gapOf
  rw [hj]
  refine ⟨sub_nonneg.2 (hj ▸ inf'_le _ (mem_univ i)), by linarith [h1.2, h2.1]⟩

-- Two means differ by at most `1`.
include hsupp in
omit [NeZero K] in
private theorem sq_mean_sub_le (i j : Fin K) : (ν.mean i - ν.mean j) ^ 2 ≤ 1 := by
  have h1 := mean_mem ν hsupp i
  have h2 := mean_mem ν hsupp j
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

-- The play counts of the policy are those of the schedule.
private theorem playsOf_eq (x : ℕ → Fin K → ℝ) (i : Fin K) :
    playsOf n ρ x i = cnt (numPhases n) (cmpOf n ρ x) i n := by
  unfold playsOf
  rw [(run_sched _ (local_cmpOf n ρ) x n).1 i]

-- The play counts sum to `n`.
private theorem sum_playsOf (x : ℕ → Fin K → ℝ) : ∑ i, playsOf n ρ x i = n := by
  unfold playsOf
  exact_mod_cast sum_pullCount _

-- An arm other than the final arm is played at most `N` times.
private theorem playsOf_le (x : ℕ → Fin K → ℝ) {i : Fin K}
    (hi : i ≠ final (numPhases n) (cmpOf n ρ x)) : playsOf n ρ x i ≤ numPhases n := by
  rw [playsOf_eq]
  have := (cnt_le_of_ne_final hi n).trans ((card_filter_le _ _).trans (card_range _).le)
  exact_mod_cast this.trans stopPhase_le

include hsupp hρ hn in
-- Pathwise bound for the worst case.
private theorem regret_le_path1 {x : ℕ → Fin K → ℝ} (hx : ∀ m i, x m i ∈ Set.Icc (0 : ℝ) 1) :
    regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean ≤
      ∑ i, |mvHat ρ x i (numPhases n) - mvOf ν ρ i| + (1 / 4 + ρ) * bad ν n x +
        (1 / 4 + ρ + 4) / n * ((K - 1) * numPhases n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set b := final (numPhases n) (cmpOf n ρ x)
  have h := regret_le_of_arm (playsOf n ρ x) (gapOf ν ρ) ν.mean b hnR
    (fun i => Nat.cast_nonneg _) (sum_playsOf x) (fun i => (gapOf_mem ν hsupp hρ i).1)
    (fun i => (gapOf_mem ν hsupp hρ i).2) (sq_mean_sub_le ν hsupp)
  have hT : ∑ i ∈ univ.erase b, playsOf n ρ x i ≤ (K - 1) * numPhases n := by
    calc ∑ i ∈ univ.erase b, playsOf n ρ x i ≤ ∑ _i ∈ univ.erase b, (numPhases n : ℝ) :=
          sum_le_sum fun i hi => playsOf_le x (ne_of_mem_erase hi)
      _ = (K - 1) * numPhases n := by
          rw [sum_const, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne K)), Nat.cast_one]
  have hgap : gapOf ν ρ b ≤ ∑ i, |mvHat ρ x i (numPhases n) - mvOf ν ρ i| +
      (1 / 4 + ρ) * bad ν n x := by
    have hs0 : 0 ≤ ∑ i, |mvHat ρ x i (numPhases n) - mvOf ν ρ i| :=
      sum_nonneg fun i _ => abs_nonneg _
    by_cases hb : bad ν n x < 1
    · have hG := good_of_bad_lt ν n hsupp hρ hx hb
      obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty (mvOf ν ρ)
      have hle : ∀ k, mvOf ν ρ j ≤ mvOf ν ρ k := fun k => hj ▸ inf'_le _ (mem_univ k)
      have := final_gap_le hG hle
      have hD : 0 ≤ (1 / 4 + ρ) * bad ν n x := mul_nonneg (by linarith) (bad_nonneg ν n x)
      unfold gapOf
      rw [hj]
      exact this.trans (le_add_of_nonneg_right hD)
    · push Not at hb
      have := (gapOf_mem ν hsupp hρ b).2
      have : (1 / 4 + ρ) * 1 ≤ (1 / 4 + ρ) * bad ν n x :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      linarith
  have hDn : 0 ≤ (1 / 4 + ρ + 4) / n := by positivity
  calc regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean
      ≤ gapOf ν ρ b + (1 / 4 + ρ + 4) / n * ∑ i ∈ univ.erase b, playsOf n ρ x i := h
    _ ≤ _ := add_le_add hgap (mul_le_mul_of_nonneg_left hT hDn)

include hsupp hρ hn in
-- Pathwise bound for a problem with a unique best arm whose gaps are large enough.
private theorem regret_le_path2 {x : ℕ → Fin K → ℝ} (hx : ∀ m i, x m i ∈ Set.Icc (0 : ℝ) 1)
    {istar : Fin K} (hbest : ∀ i ≠ istar, mvOf ν ρ istar < mvOf ν ρ i)
    (hcond : ∀ i ≠ istar, exitPhase n ρ (mvOf ν ρ i - mvOf ν ρ istar) ≤ numPhases n) :
    regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean ≤
      (1 / 4 + ρ + 4) / n * ∑ i ∈ univ.erase istar,
        (exitPhase n ρ (mvOf ν ρ i - mvOf ν ρ istar) : ℝ) +
      (1 / 4 + ρ + 2) * ((if 2 ≤ K then 1 else 0) * bad ν n x) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : ∀ j, mvOf ν ρ istar ≤ mvOf ν ρ j := fun j => by
    by_cases h : j = istar
    · rw [h]
    · exact (hbest j h).le
  have hinf : univ.inf' univ_nonempty (mvOf ν ρ) = mvOf ν ρ istar :=
    le_antisymm (inf'_le _ (mem_univ _)) (le_inf' _ _ fun j _ => hle j)
  have hgap0 : gapOf ν ρ istar = 0 := by unfold gapOf; rw [hinf, sub_self]
  have h := regret_le_of_arm (playsOf n ρ x) (gapOf ν ρ) ν.mean istar hnR
    (fun i => Nat.cast_nonneg _) (sum_playsOf x) (fun i => (gapOf_mem ν hsupp hρ i).1)
    (fun i => (gapOf_mem ν hsupp hρ i).2) (sq_mean_sub_le ν hsupp)
  rw [hgap0, zero_add] at h
  have hE0 : 0 ≤ ∑ i ∈ univ.erase istar, (exitPhase n ρ (mvOf ν ρ i - mvOf ν ρ istar) : ℝ) :=
    sum_nonneg fun i _ => Nat.cast_nonneg _
  have hDn : 0 ≤ (1 / 4 + ρ + 4) / n := by positivity
  have hB0 : 0 ≤ (1 / 4 + ρ + 2) * ((if 2 ≤ K then 1 else 0) * bad ν n x) :=
    mul_nonneg (by linarith) (mul_nonneg (by split_ifs <;> norm_num) (bad_nonneg ν n x))
  by_cases hb : bad ν n x < 1
  · have hG := good_of_bad_lt ν n hsupp hρ hx hb
    have hfin := final_eq_best hρ hn hG hbest hcond
    have hT : ∑ i ∈ univ.erase istar, playsOf n ρ x i ≤
        ∑ i ∈ univ.erase istar, (exitPhase n ρ (mvOf ν ρ i - mvOf ν ρ istar) : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hne := ne_of_mem_erase hi
      rw [playsOf_eq]
      have h1 := cnt_le_of_ne_final (N := numPhases n) (o := cmpOf n ρ x)
        (show i ≠ final (numPhases n) (cmpOf n ρ x) by rw [hfin]; exact hne) n
      have h2 := card_active_le hρ hn hG hle (hbest i hne)
      exact_mod_cast h1.trans h2
    calc regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean
        ≤ (1 / 4 + ρ + 4) / n * ∑ i ∈ univ.erase istar, playsOf n ρ x i := h
      _ ≤ _ := le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hT hDn) hB0
  · push Not at hb
    by_cases hK : 2 ≤ K
    · have hc := regret_le_crude (playsOf n ρ x) (gapOf ν ρ) ν.mean hnR
        (fun i => Nat.cast_nonneg _) (sum_playsOf x) (fun i => (gapOf_mem ν hsupp hρ i).2)
        (sq_mean_sub_le ν hsupp)
      have : (1 / 4 + ρ + 2) * 1 ≤ (1 / 4 + ρ + 2) * ((if 2 ≤ K then 1 else 0) * bad ν n x) := by
        simp only [hK, ↓reduceIte, one_mul]; exact mul_le_mul_of_nonneg_left hb (by linarith)
      have h0 : 0 ≤ (1 / 4 + ρ + 4) / n * ∑ i ∈ univ.erase istar,
          (exitPhase n ρ (mvOf ν ρ i - mvOf ν ρ istar) : ℝ) := mul_nonneg hDn hE0
      unfold regExpr at hc ⊢
      linarith
    · -- One arm: nothing else is played.
      have hK1 : univ.erase istar = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        exact ne_of_mem_erase hi (Subsingleton.elim (h := Fin.subsingleton_iff_le_one.2
          (by omega)) i istar)
      rw [hK1, sum_empty, mul_zero] at h
      unfold regExpr
      linarith [mul_nonneg hDn hE0]

end Pathwise

/-! ### Arithmetic of the constants -/

-- The worst-case constant.
private theorem arith_worst {K : ℕ} (hK : 1 ≤ K) {ρ u N : ℝ} (hρ : 0 ≤ ρ) (hu : 1 ≤ u)
    (hN1 : u ^ 2 ≤ N) (hN2 : N ≤ 2 * u ^ 2) :
    K * ((3 + ρ) / (2 * √N)) + (1 / 4 + ρ) * (K * N * (4 / (u ^ 3) ^ 2)) +
      (1 / 4 + ρ + 4) / u ^ 3 * ((K - 1) * N) ≤ (12 + 11 * ρ) * K * (1 / u) := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hu0 : 0 < u := by linarith
  have hsq : u ≤ √N := Real.le_sqrt_of_sq_le hN1
  have hv : 0 ≤ 1 / u := by positivity
  have t1 : K * ((3 + ρ) / (2 * √N)) ≤ K * ((3 + ρ) / 2) * (1 / u) := by
    calc K * ((3 + ρ) / (2 * √N)) ≤ K * ((3 + ρ) / (2 * u)) := by gcongr
      _ = K * ((3 + ρ) / 2) * (1 / u) := by field_simp
  have hu3 : 1 / u ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hu
  have t2 : K * N * (4 / (u ^ 3) ^ 2) ≤ 8 * K * (1 / u) := by
    calc K * N * (4 / (u ^ 3) ^ 2) ≤ K * (2 * u ^ 2) * (4 / (u ^ 3) ^ 2) := by gcongr
      _ = 8 * K * (1 / u) * (1 / u ^ 3) := by field_simp; ring
      _ ≤ 8 * K * (1 / u) * 1 := by gcongr
      _ = 8 * K * (1 / u) := mul_one _
  have t3 : (1 / 4 + ρ + 4) / u ^ 3 * ((K - 1) * N) ≤ (1 / 4 + ρ + 4) * (2 * K) * (1 / u) := by
    have hK1 : (K : ℝ) - 1 ≤ K := by linarith
    have hN0 : 0 ≤ N := by nlinarith
    calc (1 / 4 + ρ + 4) / u ^ 3 * ((K - 1) * N) ≤ (1 / 4 + ρ + 4) / u ^ 3 * (K * (2 * u ^ 2)) := by
          gcongr
      _ = (1 / 4 + ρ + 4) * (2 * K) * (1 / u) := by field_simp
  have hD0 : 0 ≤ 1 / 4 + ρ := by linarith
  have t2' := mul_le_mul_of_nonneg_left t2 hD0
  nlinarith [mul_nonneg hρ (mul_nonneg (show (0 : ℝ) ≤ K by linarith) hv)]

-- The constant for a unique best arm, arm by arm.
private theorem arith_gap {ρ L Δ e : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hΔ : 0 < Δ)
    (he : e ≤ 16 * (3 + ρ) ^ 2 * L / Δ ^ 2 + 1) :
    (1 / 4 + ρ + 4) * e + (1 / 4 + ρ + 2) * 16 ≤ 16 * (3 + ρ) ^ 2 * (5 + ρ) * (L / Δ ^ 2 + 1) := by
  have hy : 0 ≤ L / Δ ^ 2 := by positivity
  have he' : e ≤ 16 * (3 + ρ) ^ 2 * (L / Δ ^ 2) + 1 := by rw [← mul_div_assoc]; exact he
  have hq : 9 ≤ (3 + ρ) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left he' (show 0 ≤ 1 / 4 + ρ + 4 by linarith)
  nlinarith [mul_nonneg hy hρ, mul_nonneg (mul_nonneg hy hρ) hρ, mul_nonneg hρ hρ,
    mul_nonneg (mul_nonneg hρ hρ) hρ, mul_nonneg hy (mul_nonneg hρ hρ),
    mul_nonneg hy (sq_nonneg (3 + ρ)), mul_nonneg (mul_nonneg hy (sq_nonneg (3 + ρ))) hρ]

end MeanVarianceElimination

open MeanVarianceElimination in
/-- **One policy for mean-variance bandits that knows the horizon $n$ has worst-case expected
pseudo-regret of order $n^{-1/3}$ and, on each problem with a unique best arm and for $n$ large
enough, expected pseudo-regret of order $(\log n)/n$.** Let $K \ge 1$ arms have reward laws on $[0,
1]$, let $\rho \ge 0$ and let $n \ge 1$ be the horizon. Arm $i$ has mean $\mu_i$, variance
$\sigma_i^2$, mean-variance $\mathrm{MV}_i = \sigma_i^2 - \rho \mu_i$, smaller being better, and gap
$\Delta_i = \mathrm{MV}_i - \min_j \mathrm{MV}_j$. If arm $i$ is played $T_i$ times in the $n$
rounds, the pseudo-regret is $$R_n = \frac1n \sum_i T_i \Delta_i + \frac{2}{n^2} \sum_i \sum_{j \ne
i} T_i T_j (\mu_i - \mu_j)^2.$$

Let $N = \lceil n^{2/3} \rceil$, let $\hat M_i(s)$ be the average of the squares of the first $s$
rewards of arm $i$, minus the square of their average, minus $\rho$ times their average, and let
$\mathrm{rad}(s) = (3 + \rho) \sqrt{\log n / s}$. At first all arms are active. In phase
$s = 1, 2, \dots$ the policy plays each active arm once, in increasing order, and then keeps the
active arms $i$ with $\hat M_i(s) \le \hat M_j(s) + 2\, \mathrm{rad}(s)$ for every active arm $j$.
Phases stop after phase $N$ or when one arm is left. Until round $n$, the policy then plays the
active arm with the least $\hat M_i$ at the last phase, the least index among ties. The policy
depends on $n$ and $\rho$ only and plays a deterministic function of the history. For every bandit
with laws on $[0, 1]$:

1. $\mathbb E R_n \le (12 + 11 \rho)\, K n^{-1/3}$;
2. if $i^\star$ is the only arm of least mean-variance and
   $16 (3 + \rho)^2 \log n < \Delta_i^2\, n^{2/3}$ for every $i \ne i^\star$, then
   $$\mathbb E R_n \le \frac{16 (3 + \rho)^2 (5 + \rho)}{n}
     \sum_{i \ne i^\star} \Bigl(\frac{\log n}{\Delta_i^2} + 1\Bigr).$$

Item 2 needs a unique best arm.

Source: derived here; neither of the following works has one policy with both rates. S. Vakili and
Q. Zhao, *Risk-Averse Multi-Armed Bandit Problems Under Mean-Variance Measure*, IEEE Journal of
Selected Topics in Signal Processing 10(6), 2016 give policies with each rate, with different
parameters, for a regret defined from the variance of the whole reward sequence, and leave open
whether one policy has both. A. Sani, A. Lazaric and R. Munos, *Risk-Aversion in Multi-armed
Bandits*, Advances in Neural Information Processing Systems 25, 2012 define the pseudo-regret, and
their explore-then-exploit rule has the rate of item 1. Derived here: the policy, elimination
stopped after $\lceil n^{2/3} \rceil$ phases, both bounds with their constants, and the proofs. -/
theorem meanVariance_elimination_regret_le (K : ℕ) [NeZero K] {ρ : ℝ} (hρ : 0 ≤ ρ) {n : ℕ}
    (hn : 1 ≤ n) :
    let mv : StochasticBandit K → Fin K → ℝ := fun ν i =>
      (∫ x, (x - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i
    let R : StochasticBandit K → History K n → ℝ := fun ν h =>
      (∑ i, (pullCount i h : ℝ) * (mv ν i - univ.inf' univ_nonempty (mv ν))) / n +
        2 / (n : ℝ) ^ 2 * ∑ i, ∑ j ∈ univ.erase i,
          (pullCount i h : ℝ) * pullCount j h * (ν.mean i - ν.mean j) ^ 2
    ∃ π : Policy K, (∃ f : ∀ t, History K t → Fin K, ∀ t h, π.kernel t h = Measure.dirac (f t h)) ∧
      ∀ ν : StochasticBandit K, (∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) →
        ∫ h, R ν h ∂canonicalLaw ν π n ≤ (12 + 11 * ρ) * K * (n : ℝ) ^ (-(1 / 3 : ℝ)) ∧
        ∀ istar : Fin K, (∀ i ≠ istar, mv ν istar < mv ν i) →
          (∀ i ≠ istar, 16 * (3 + ρ) ^ 2 * Real.log n <
            (mv ν i - mv ν istar) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) →
          ∫ h, R ν h ∂canonicalLaw ν π n ≤
            16 * (3 + ρ) ^ 2 * (5 + ρ) / n *
              ∑ i ∈ univ.erase istar, (Real.log n / (mv ν i - mv ν istar) ^ 2 + 1) := by
  intro mv R
  refine ⟨elimPolicy K n ρ, ⟨polArm (cmpOf n ρ), elimPolicy_kernel n ρ⟩, fun ν hsupp => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hu1, hu3, hu2, hu13⟩ := cube_root hn
  obtain ⟨hN1, hN2, hN⟩ := numPhases_bounds hn
  set u : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  set N := numPhases n
  have hD0 : 0 ≤ 1 / 4 + ρ := by linarith
  -- The expected regret as an integral over the stacks.
  have hT : ∀ i, Measurable fun h : History K n => (pullCount i h : ℝ) := fun i =>
    measurable_from_nat.comp (measurable_pullCount i)
  have hRm : Measurable (R ν) :=
    ((Finset.measurable_sum _ fun i _ => (hT i).mul_const _).div_const _).add
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
        fun j _ => ((hT i).mul (hT j)).mul_const _))
  have hE : ∫ h, R ν h ∂canonicalLaw ν (elimPolicy K n ρ) n =
      ∫ x, regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean ∂UCB.stackLaw ν := by
    rw [integral_canonicalLaw_eq_integral_detRun ν _ (measurable_polArm n ρ) (fun t => rfl) n hRm]
    rfl
  have hRint : Integrable (fun x => regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean)
      (UCB.stackLaw ν) := by
    refine (integrable_const (1 / 4 + ρ + 2)).mono'
      (hRm.comp (measurable_detRun (measurable_polArm n ρ) n)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h0 := regret_nonneg' (playsOf n ρ x) (gapOf ν ρ) ν.mean hnR (fun i => Nat.cast_nonneg _)
      (fun i => (gapOf_mem ν hsupp hρ i).1)
    have h1 := regret_le_crude (playsOf n ρ x) (gapOf ν ρ) ν.mean hnR (fun i => Nat.cast_nonneg _)
      (sum_playsOf x) (fun i => (gapOf_mem ν hsupp hρ i).2) (sq_mean_sub_le ν hsupp)
    change ‖regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean from h0)]
    exact h1
  have hbad := integral_bad_le ν n hsupp hn
  rw [hE]
  refine ⟨?_, fun istar hbest hcond => ?_⟩
  · -- The worst case.
    obtain ⟨hdevI, hdev⟩ := integral_dev_le ν hsupp hρ hN
    have hA : Integrable (fun x => ∑ i, |mvHat ρ x i N - mvOf ν ρ i|) (UCB.stackLaw ν) := hdevI
    have hBd : Integrable (fun x => (1 / 4 + ρ) * bad ν n x) (UCB.stackLaw ν) :=
      (integrable_bad ν n).const_mul _
    have hAB : Integrable (fun x => ∑ i, |mvHat ρ x i N - mvOf ν ρ i| + (1 / 4 + ρ) * bad ν n x)
        (UCB.stackLaw ν) := hA.add hBd
    have hB : Integrable (fun x => ∑ i, |mvHat ρ x i N - mvOf ν ρ i| + (1 / 4 + ρ) * bad ν n x +
        (1 / 4 + ρ + 4) / n * ((K - 1) * N)) (UCB.stackLaw ν) := hAB.add (integrable_const _)
    calc ∫ x, regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean ∂UCB.stackLaw ν
        ≤ ∫ x, (∑ i, |mvHat ρ x i N - mvOf ν ρ i| + (1 / 4 + ρ) * bad ν n x +
            (1 / 4 + ρ + 4) / n * ((K - 1) * N)) ∂UCB.stackLaw ν :=
          integral_mono_ae hRint hB ((ae_coord_mem ν hsupp).mono fun x hx =>
            regret_le_path1 ν hsupp hρ hn hx)
      _ = (∫ x, ∑ i, |mvHat ρ x i N - mvOf ν ρ i| ∂UCB.stackLaw ν) +
            (1 / 4 + ρ) * ∫ x, bad ν n x ∂UCB.stackLaw ν + (1 / 4 + ρ + 4) / n * ((K - 1) * N) := by
          rw [integral_add hAB (integrable_const _), integral_add hA hBd, integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ K * ((3 + ρ) / (2 * √N)) + (1 / 4 + ρ) * (K * N * (4 / (n : ℝ) ^ 2)) +
            (1 / 4 + ρ + 4) / n * ((K - 1) * N) := by
          gcongr
          exact hdev
      _ ≤ (12 + 11 * ρ) * K * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [hu13, ← hu3]
          exact arith_worst (Nat.one_le_iff_ne_zero.2 (NeZero.ne K)) hρ hu1 (hu2 ▸ hN1)
            (hu2 ▸ hN2)
  · -- A unique best arm.
    have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hgap : ∀ i ≠ istar, 0 < mvOf ν ρ i - mvOf ν ρ istar := fun i hi => sub_pos.2 (hbest i hi)
    have hcond' : ∀ i ≠ istar, exitPhase n ρ (mvOf ν ρ i - mvOf ν ρ istar) ≤ N := by
      intro i hi
      have hy : 16 * (3 + ρ) ^ 2 * Real.log n / (mvOf ν ρ i - mvOf ν ρ istar) ^ 2 <
          (n : ℝ) ^ ((2 : ℝ) / 3) := by
        have hc : 16 * (3 + ρ) ^ 2 * Real.log n <
            (mvOf ν ρ i - mvOf ν ρ istar) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := hcond i hi
        rw [div_lt_iff₀ (by have := hgap i hi; positivity)]
        linarith
      have hfl := Nat.floor_le (show 0 ≤ 16 * (3 + ρ) ^ 2 * Real.log n /
        (mvOf ν ρ i - mvOf ν ρ istar) ^ 2 by have := hgap i hi; positivity)
      have : (⌊16 * (3 + ρ) ^ 2 * Real.log n / (mvOf ν ρ i - mvOf ν ρ istar) ^ 2⌋₊ : ℝ) < N := by
        linarith
      unfold exitPhase
      exact_mod_cast this
    set B : ℝ := (1 / 4 + ρ + 4) / n * ∑ i ∈ univ.erase istar,
      (exitPhase n ρ (mvOf ν ρ i - mvOf ν ρ istar) : ℝ) with hBdef
    have hBb : Integrable (fun x => (1 / 4 + ρ + 2) * ((if 2 ≤ K then 1 else 0) * bad ν n x))
        (UCB.stackLaw ν) := ((integrable_bad ν n).const_mul _).const_mul _
    have h16 : (if 2 ≤ K then (1 : ℝ) else 0) * (K * N * (4 / (n : ℝ) ^ 2)) ≤
        ∑ _i ∈ univ.erase istar, (16 / (n : ℝ)) := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
      split_ifs with hK
      · rw [one_mul, Nat.cast_sub (by omega), Nat.cast_one, ← hu3]
        have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
        have hN2' : (N : ℝ) ≤ 2 * u ^ 2 := hu2 ▸ hN2
        have hu0 : 0 < u := by linarith
        calc (K : ℝ) * N * (4 / (u ^ 3) ^ 2) ≤ K * (2 * u ^ 2) * (4 / (u ^ 3) ^ 2) := by gcongr
          _ = 8 * K / u ^ 3 * (1 / u) := by field_simp; ring
          _ ≤ 8 * K / u ^ 3 * 1 := by
              gcongr; rw [div_le_one hu0]; exact hu1
          _ ≤ (K - 1) * (16 / u ^ 3) := by
              rw [mul_one, div_eq_mul_one_div, mul_comm (8 : ℝ), mul_assoc, div_eq_mul_one_div 16,
                ← mul_assoc, ← mul_assoc]
              have : 0 ≤ 1 / u ^ 3 := by positivity
              nlinarith
      · rw [zero_mul]
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
        exact mul_nonneg (by linarith) (by positivity)
    calc ∫ x, regExpr n (playsOf n ρ x) (gapOf ν ρ) ν.mean ∂UCB.stackLaw ν
        ≤ ∫ x, (B + (1 / 4 + ρ + 2) * ((if 2 ≤ K then 1 else 0) * bad ν n x)) ∂UCB.stackLaw ν :=
          integral_mono_ae hRint ((integrable_const B).add hBb)
            ((ae_coord_mem ν hsupp).mono fun x hx => regret_le_path2 ν hsupp hρ hn hx hbest hcond')
      _ = B + (1 / 4 + ρ + 2) * ((if 2 ≤ K then 1 else 0) * ∫ x, bad ν n x ∂UCB.stackLaw ν) := by
          rw [integral_add (integrable_const B) hBb, integral_const, probReal_univ, one_smul,
            integral_const_mul, integral_const_mul]
      _ ≤ B + (1 / 4 + ρ + 2) * ((if 2 ≤ K then 1 else 0) * (K * N * (4 / (n : ℝ) ^ 2))) := by
          gcongr
      _ ≤ B + (1 / 4 + ρ + 2) * ∑ _i ∈ univ.erase istar, (16 / (n : ℝ)) := by
          gcongr
      _ = ∑ i ∈ univ.erase istar, ((1 / 4 + ρ + 4) *
            (exitPhase n ρ (mvOf ν ρ i - mvOf ν ρ istar) : ℝ) + (1 / 4 + ρ + 2) * 16) / n := by
          rw [hBdef, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          field_simp
      _ ≤ ∑ i ∈ univ.erase istar, 16 * (3 + ρ) ^ 2 * (5 + ρ) *
            (Real.log n / (mvOf ν ρ i - mvOf ν ρ istar) ^ 2 + 1) / n := by
          refine sum_le_sum fun i hi => ?_
          have hne := ne_of_mem_erase hi
          gcongr
          refine arith_gap hρ hL (hgap i hne) ?_
          unfold exitPhase
          push_cast
          gcongr
          exact Nat.floor_le (by have := hgap i hne; positivity)
      _ = 16 * (3 + ρ) ^ 2 * (5 + ρ) / n *
            ∑ i ∈ univ.erase istar, (Real.log n / (mv ν i - mv ν istar) ^ 2 + 1) := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          change _ = _ * (Real.log n / (mvOf ν ρ i - mvOf ν ρ istar) ^ 2 + 1)
          ring

end Cslib.MachineLearning.Bandit
