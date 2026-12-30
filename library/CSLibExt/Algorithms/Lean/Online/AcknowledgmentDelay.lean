/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith

/-!
# Acknowledging packets online: waiting until the total delay is one costs at most twice the best

**Question.** Packets arrive at times $a_1, \dots, a_n$, and each must be acknowledged at some
time at or after its arrival; one acknowledgment, sent at a time $t$, acknowledges every packet
that has arrived and is still waiting. Each acknowledgment costs $1$ and each packet costs the time
it waits. When should acknowledgments be sent when the arrivals are revealed online?

**The rule.** From the packets not yet acknowledged, acknowledge at the first time at which those
that have arrived have waited a total time $1$; then go on with the packets that arrive later.

* `Feasible`, `ackTime`, `cost`: schedules of acknowledgment times and their cost.
* `waiting`, `phaseEnd`, `ruleAcks`: the rule.
* `cost_ruleAcks_le`: for arrivals in increasing order, and indeed listed in any order, the rule
  costs at most twice the cost of every schedule that acknowledges every packet.
* `cost_ruleAcks_singleton`: with one packet the rule pays $2$ and the best schedule $1$, so the
  factor $2$ is attained.

**Reading.** Each phase of the rule costs exactly $2$: one acknowledgment and a total waiting
time $1$. Every schedule pays at least $1$ per phase, since it either acknowledges during the
phase or lets the packets of the phase wait a total time at least $1$.

## References

* D. R. Dooly, S. A. Goldman and S. D. Scott, *On-line analysis of the TCP acknowledgment delay
  problem*, Journal of the ACM 48 (2001), 243–273.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.AcknowledgmentDelay

/-! ### Schedules and their cost -/

/-- **Schedules that acknowledge every packet.** A finite set $S$ of times acknowledges a list
$a$ of arrival times when every arrival is followed, at or after it, by a time of $S$.

Source: introduced here. -/
def Feasible (S : Finset ℝ) (a : List ℝ) : Prop :=
  ∀ x ∈ a, ∃ t ∈ S, x ≤ t

/-- **Acknowledgment time of a packet.** For a schedule $S$ and a packet arriving at time $x$, the
first time of $S$ at or after $x$.

Source: introduced here. -/
noncomputable def ackTime (S : Finset ℝ) (x : ℝ) : ℝ :=
  sInf {t | t ∈ S ∧ x ≤ t}

/-- **Cost of a schedule.** For a schedule $S$ and arrival times $a_1, \dots, a_n$, the number of
times of $S$ plus the total waiting time of the packets, each packet waiting from its arrival to
its acknowledgment time. Every time of $S$ costs $1$, even when no packet waits for it.

Source: D. R. Dooly, S. A. Goldman and S. D. Scott, *On-line analysis of the TCP acknowledgment
delay problem*, Journal of the ACM 48 (2001). -/
noncomputable def cost (S : Finset ℝ) (a : List ℝ) : ℝ :=
  S.card + (a.map fun x => ackTime S x - x).sum

/-! ### The rule -/

/-- **Total waiting time.** For arrival times $r$ and a time $t$, the total time that the packets
of $r$ arrived by $t$ have waited at $t$.

Source: introduced here. -/
noncomputable def waiting (r : List ℝ) (t : ℝ) : ℝ :=
  (r.map fun y => max (t - y) 0).sum

/-- **End of a phase.** For arrival times $r$, the first time at which the packets of $r$ arrived
by then have waited a total time $1$.

Source: D. R. Dooly, S. A. Goldman and S. D. Scott, *On-line analysis of the TCP acknowledgment
delay problem*, Journal of the ACM 48 (2001). -/
noncomputable def phaseEnd (r : List ℝ) : ℝ :=
  sInf {t | 1 ≤ waiting r t}

-- The total waiting time is continuous in the time.
private theorem continuous_waiting (r : List ℝ) : Continuous (waiting r) :=
  continuous_list_sum r fun _ _ => (continuous_id.sub continuous_const).max continuous_const

-- One more packet adds its own waiting time.
private theorem waiting_cons (y : ℝ) (r : List ℝ) (t : ℝ) :
    waiting (y :: r) t = max (t - y) 0 + waiting r t := by
  simp [waiting]

-- Waiting times are nonnegative.
private theorem waiting_nonneg (r : List ℝ) (t : ℝ) : 0 ≤ waiting r t :=
  List.sum_nonneg fun _ h => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
    exact le_max_right _ _

-- The times at which the packets have waited a total time at least `1`.
private theorem phase_set (x : ℝ) (rest : List ℝ) :
    IsClosed {t | 1 ≤ waiting (x :: rest) t} ∧ {t | 1 ≤ waiting (x :: rest) t}.Nonempty ∧
      BddBelow {t | 1 ≤ waiting (x :: rest) t} := by
  refine ⟨isClosed_le continuous_const (continuous_waiting _), ⟨x + 1, ?_⟩,
    ⟨-((x :: rest).map abs).sum, fun t ht => ?_⟩⟩
  · change 1 ≤ waiting (x :: rest) (x + 1)
    rw [waiting_cons]
    have := waiting_nonneg rest (x + 1)
    have : max (x + 1 - x) 0 = 1 := by simp
    linarith
  · by_contra hlt
    push Not at hlt
    have h0 : waiting (x :: rest) t = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      have : |y| ≤ ((x :: rest).map abs).sum :=
        List.single_le_sum (fun z hz => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz; exact abs_nonneg w) _ (List.mem_map_of_mem hy)
      have := neg_abs_le y
      exact max_eq_right (by linarith)
    simp only [Set.mem_ofPred_eq, h0] at ht
    linarith

-- At the end of a phase the packets have waited a total time exactly `1`.
private theorem waiting_phaseEnd (x : ℝ) (rest : List ℝ) :
    waiting (x :: rest) (phaseEnd (x :: rest)) = 1 := by
  obtain ⟨hcl, hne, hbdd⟩ := phase_set x rest
  have hmem : 1 ≤ waiting (x :: rest) (phaseEnd (x :: rest)) := hcl.csInf_mem hne hbdd
  refine le_antisymm (not_lt.1 fun hgt => ?_) hmem
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuous_waiting _).tendsto (phaseEnd (x :: rest)) |>.eventually (lt_mem_nhds hgt))
  have hin : 1 ≤ waiting (x :: rest) (phaseEnd (x :: rest) - ε / 2) :=
    (hball (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)).le
  have := csInf_le hbdd hin
  unfold phaseEnd at this
  linarith

-- Some packet arrives before the end of its phase.
private theorem exists_lt_phaseEnd (x : ℝ) (rest : List ℝ) :
    ∃ y ∈ x :: rest, y < phaseEnd (x :: rest) := by
  by_contra h
  push Not at h
  have h0 : waiting (x :: rest) (phaseEnd (x :: rest)) = 0 :=
    List.sum_eq_zero fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact max_eq_right (by linarith [h y hy])
  have := waiting_phaseEnd x rest
  linarith

/-- **Acknowledgment times of the rule.** For arrival times $r$, the rule acknowledges at the end
of the phase of $r$, then goes on with the packets that arrive after that time.

Source: D. R. Dooly, S. A. Goldman and S. D. Scott, *On-line analysis of the TCP acknowledgment
delay problem*, Journal of the ACM 48 (2001). -/
noncomputable def ruleAcks : List ℝ → List ℝ
  | [] => []
  | x :: rest =>
    phaseEnd (x :: rest) :: ruleAcks ((x :: rest).filter fun y => decide (phaseEnd (x :: rest) < y))
termination_by r => r.length
decreasing_by
  obtain ⟨y, hy, hlt⟩ := exists_lt_phaseEnd x rest
  exact List.length_filter_lt_length_iff_exists.2 ⟨y, hy, by simp [hlt.le]⟩

/-! ### Acknowledgment times -/

-- The first time of the schedule at or after the arrival.
private theorem ackTime_eq {S : Finset ℝ} {y t : ℝ} (ht : t ∈ S) (hyt : y ≤ t)
    (hmin : ∀ s ∈ S, y ≤ s → t ≤ s) : ackTime S y = t :=
  IsLeast.csInf_eq ⟨⟨ht, hyt⟩, fun s hs => hmin s hs.1 hs.2⟩

-- A lower bound on the times of the schedule at or after the arrival bounds the acknowledgment.
private theorem le_ackTime {S : Finset ℝ} {y b : ℝ} (hS : ∃ s ∈ S, y ≤ s)
    (h : ∀ s ∈ S, y ≤ s → b ≤ s) : b ≤ ackTime S y := by
  obtain ⟨s, hs, hys⟩ := hS
  exact le_csInf ⟨s, hs, hys⟩ fun s hs => h s hs.1 hs.2

-- An earlier time does not acknowledge a later packet.
private theorem ackTime_insert_of_lt {A : Finset ℝ} {t y : ℝ} (hty : t < y) :
    ackTime (insert t A) y = ackTime A y := by
  unfold ackTime
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hs, hys⟩
    · exact absurd hys (not_le.2 hty)
    · exact ⟨hs, hys⟩
  · rintro ⟨hs, hys⟩
    exact ⟨Or.inr hs, hys⟩

/-! ### The cost of the rule -/

-- The rule acknowledges at the end of the first phase, then goes on with the later packets.
private theorem ruleAcks_cons (x : ℝ) (rest : List ℝ) :
    ruleAcks (x :: rest) = phaseEnd (x :: rest) ::
      ruleAcks ((x :: rest).filter fun y => decide (phaseEnd (x :: rest) < y)) := by
  rw [ruleAcks]

-- The packets after a time.
private theorem mem_later {r : List ℝ} {t y : ℝ} (hy : y ∈ r.filter fun y => decide (t < y)) :
    y ∈ r ∧ t < y := by
  simpa using List.mem_filter.1 hy

-- The packets by a time.
private theorem mem_earlier {r : List ℝ} {t y : ℝ}
    (hy : y ∈ r.filter fun y => decide ¬(t < y)) : y ∈ r ∧ y ≤ t := by
  simpa using List.mem_filter.1 hy

-- Every acknowledgment of the rule comes after some arrival.
private theorem exists_lt_of_mem_ruleAcks (r : List ℝ) : ∀ s ∈ ruleAcks r, ∃ y ∈ r, y < s := by
  induction r using ruleAcks.induct with
  | case1 => simp [ruleAcks]
  | case2 x rest ih =>
    intro s hs
    rw [ruleAcks_cons] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact exists_lt_phaseEnd x rest
    · obtain ⟨y, hy, hys⟩ := ih s hs
      exact ⟨y, (mem_later hy).1, hys⟩

-- The waiting time of a phase splits into the packets acknowledged and the later ones.
private theorem waiting_split (r : List ℝ) (t : ℝ) :
    waiting r t = ((r.filter fun y => decide ¬(t < y)).map fun y => t - y).sum := by
  rw [waiting, ← List.sum_map_filter_add_sum_map_filter_not (fun y => t < y)]
  have h1 : ((r.filter fun y => decide (t < y)).map fun y => max (t - y) 0).sum = 0 :=
    List.sum_eq_zero fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact max_eq_right (by linarith [(mem_later hy).2])
  rw [h1, zero_add]
  congr 1
  exact List.map_congr_left fun y hy => max_eq_left (by linarith [(mem_earlier hy).2])

-- The rule pays twice its number of acknowledgments.
private theorem cost_ruleAcks (r : List ℝ) :
    cost (ruleAcks r).toFinset r = 2 * (ruleAcks r).length := by
  induction r using ruleAcks.induct with
  | case1 => simp [ruleAcks, cost]
  | case2 x rest ih =>
    set r := x :: rest
    set t := phaseEnd r
    set R := r.filter fun y => decide (t < y)
    have hgt : ∀ s ∈ ruleAcks R, t < s := fun s hs => by
      obtain ⟨y, hy, hys⟩ := exists_lt_of_mem_ruleAcks R s hs
      exact (mem_later hy).2.trans hys
    have hnot : t ∉ (ruleAcks R).toFinset := fun h => lt_irrefl t (hgt t (List.mem_toFinset.1 h))
    have hA : (ruleAcks r).toFinset = insert t (ruleAcks R).toFinset := by
      rw [ruleAcks_cons, List.toFinset_cons]
    have hP : ∀ y ∈ r.filter (fun y => decide ¬(t < y)),
        ackTime (ruleAcks r).toFinset y - y = t - y := fun y hy => by
      rw [hA, ackTime_eq (Finset.mem_insert_self _ _) (mem_earlier hy).2 fun s hs _ => by
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact le_rfl
        · exact (hgt s (List.mem_toFinset.1 hs)).le]
    have hR : ∀ y ∈ R, ackTime (ruleAcks r).toFinset y - y =
        ackTime (ruleAcks R).toFinset y - y := fun y hy => by
      rw [hA, ackTime_insert_of_lt (mem_later hy).2]
    have hlen : (ruleAcks r).length = (ruleAcks R).length + 1 := by
      rw [ruleAcks_cons, List.length_cons]
    unfold cost at ih ⊢
    rw [← List.sum_map_filter_add_sum_map_filter_not (fun y => t < y), List.map_congr_left hR,
      List.map_congr_left hP, ← waiting_split, waiting_phaseEnd, hA,
      Finset.card_insert_of_notMem hnot, hlen]
    push_cast
    linarith

-- Every schedule pays at least one per phase of the rule, from the times after `L`.
private theorem length_ruleAcks_le (r : List ℝ) :
    ∀ L : ℝ, (∀ y ∈ r, L < y) → ∀ S : Finset ℝ, Feasible S r →
      ((ruleAcks r).length : ℝ) ≤ (S.filter fun s => L < s).card + (r.map fun y =>
        ackTime S y - y).sum := by
  induction r using ruleAcks.induct with
  | case1 => intro L _ S _; simp [ruleAcks]
  | case2 x rest ih =>
    intro L hL S hS
    set r := x :: rest
    set t := phaseEnd r
    set R := r.filter fun y => decide (t < y)
    have hLt : L < t := by
      obtain ⟨y, hy, hlt⟩ := exists_lt_phaseEnd x rest
      exact (hL y hy).trans hlt
    have ih' := ih t (fun y hy => (mem_later hy).2) S fun y hy => hS y (mem_later hy).1
    have hwait : ∀ y ∈ r, 0 ≤ ackTime S y - y := fun y hy =>
      sub_nonneg.2 (le_ackTime (hS y hy) fun _ _ h => h)
    have hsub : S.filter (fun s => t < s) ⊆ S.filter (fun s => L < s) := fun s hs => by
      simp only [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hLt.trans hs.2⟩
    rw [ruleAcks_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      ← List.sum_map_filter_add_sum_map_filter_not (fun y => t < y)]
    by_cases hA : ∃ s ∈ S, L < s ∧ s < t
    · -- The schedule acknowledges during the phase.
      obtain ⟨s, hs, hLs, hst⟩ := hA
      have hcard : (S.filter fun s => t < s).card + 1 ≤ (S.filter fun s => L < s).card := by
        refine Finset.card_lt_card ⟨hsub, fun h => ?_⟩
        have := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hs, hLs⟩))).2
        exact absurd this (not_lt.2 hst.le)
      have hP : 0 ≤ ((r.filter fun y => decide ¬(t < y)).map fun y => ackTime S y - y).sum :=
        List.sum_nonneg fun z hz => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
          exact hwait y (mem_earlier hy).1
      have : ((S.filter fun s => t < s).card : ℝ) + 1 ≤ (S.filter fun s => L < s).card := by
        exact_mod_cast hcard
      linarith
    · -- The packets of the phase wait until its end.
      push Not at hA
      have hcard : ((S.filter fun s => t < s).card : ℝ) ≤ (S.filter fun s => L < s).card := by
        exact_mod_cast Finset.card_le_card hsub
      have hP : 1 ≤ ((r.filter fun y => decide ¬(t < y)).map fun y => ackTime S y - y).sum := by
        calc (1 : ℝ) = waiting r t := (waiting_phaseEnd x rest).symm
          _ = ((r.filter fun y => decide ¬(t < y)).map fun y => t - y).sum := waiting_split r t
          _ ≤ _ := List.sum_le_sum fun y hy => by
            have hyr := (mem_earlier hy).1
            have : t ≤ ackTime S y := le_ackTime (hS y hyr) fun s hs hys =>
              hA s hs ((hL y hyr).trans_le hys)
            linarith
      linarith

/-- **For arrivals in increasing order, and indeed listed in any order, the rule costs at most
twice the cost of every schedule that acknowledges every packet.** Let $a$ be a list of arrival
times and $S$ a finite set of times that acknowledges every packet of $a$; the rule depends only on
the arrival times, not on the order in which they are listed. Then the cost of the rule, which
acknowledges at the first time at which the packets not yet acknowledged that have arrived have
waited a total time $1$, is at most twice the cost of $S$.

Source: D. R. Dooly, S. A. Goldman and S. D. Scott, *On-line analysis of the TCP acknowledgment
delay problem*, Journal of the ACM 48 (2001), in substance. -/
theorem cost_ruleAcks_le {a : List ℝ} {S : Finset ℝ} (hS : Feasible S a) :
    cost (ruleAcks a).toFinset a ≤ 2 * cost S a := by
  have hL : ∀ y ∈ a, -(a.map abs).sum - 1 < y := fun y hy => by
    have : |y| ≤ (a.map abs).sum := List.single_le_sum (fun z hz => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz; exact abs_nonneg w) _ (List.mem_map_of_mem hy)
    linarith [neg_abs_le y]
  have h := length_ruleAcks_le a _ hL S hS
  have hcard : ((S.filter fun s => -(a.map abs).sum - 1 < s).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  rw [cost_ruleAcks]
  unfold cost
  linarith

/-- **With one packet the rule pays 2 and the best schedule pays 1.** For a packet arriving at
time $x$, the rule acknowledges once and lets the packet wait a time $1$, so it pays $2$, while
acknowledging at time $x$ pays $1$.

Source: D. R. Dooly, S. A. Goldman and S. D. Scott, *On-line analysis of the TCP acknowledgment
delay problem*, Journal of the ACM 48 (2001), in substance. -/
theorem cost_ruleAcks_singleton (x : ℝ) :
    cost (ruleAcks [x]).toFinset [x] = 2 ∧ cost {x} [x] = 1 := by
  refine ⟨?_, ?_⟩
  · rw [cost_ruleAcks, ruleAcks_cons]
    obtain ⟨y, hy, hlt⟩ := exists_lt_phaseEnd x []
    rw [List.mem_singleton] at hy
    subst hy
    have : ([y].filter fun z => decide (phaseEnd [y] < z)) = [] := by
      simp [not_lt.2 hlt.le]
    rw [this]
    simp [ruleAcks]
  · simp [cost, ackTime_eq (Finset.mem_singleton_self x) le_rfl fun s hs h => by
      rw [Finset.mem_singleton] at hs; rw [hs]]

end Cslib.Algorithms.Lean.Online.AcknowledgmentDelay
