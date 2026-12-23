/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.RotatingCoordinator.Safety
public import CSLibExt.Foundations.Semantics.LTS.Fairness
import Mathlib.Basic.Finite.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Termination of rotating-coordinator consensus

With an eventually strong failure detector (◇S) and a majority of correct processes, every correct
process eventually decides in Chandra and Toueg's rotating-coordinator consensus algorithm.

An `ArticleRun` is a safety abstraction: a correct process may poll forever at an enabled
instruction. The runs considered here, `FairRun`, add two clauses.

* **Progress.** Every correct process is weakly fair for its own instructions, in the sense of
  `LTS.OmegaExecution.WeaklyFair`. There is no bound on when it acts, and nothing is asked of a
  process that is blocked at a wait of the algorithm.
* **Handler.** A correct process R-delivers a decision request only after its own proposal, which
  arms its delivery handler. Reliable broadcast puts no bound on when it delivers, so a request can
  wait for the proposal. `Decides` ignores an earlier delivery, and reliable broadcast never repeats
  one, so without this clause a correct process can lose the only request sent to it and never
  decide.

The tests in `CSLibExtTest` give a fair run in which a coordinator has crashed, and show that
neither clause can be dropped.

## Main definitions

* `Event.instructions p`: the instructions of the algorithm's loop that process `p` executes.
* `FairRun`: the runs described above.

## Main results

* `FairRun.terminates`: every correct process eventually decides in a fair run.

## References

* T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*,
  Journal of the ACM 43(2):225–267, 1996,
  Section 6.2, Figure 6, Lemma 6.2.2 and Theorem 6.2.3 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Distributed.RotatingCoordinator

open Filter

variable {n : ℕ} {V : Type*} {ev : ℕ → Event n V}

-- The instructions that process `p` executes in the algorithm's loop: starting a round, sending its
-- estimate and replying to the coordinator, and, when `p` coordinates the round, selecting a value,
-- sending it to one process and ending the round. The proposal, polls, receptions and R-deliveries
-- are not among them.
def Event.instructions (p : Proc n) : Set (Event n V) :=
  {e | match e with
    | .advance q _ | .report q .. | .ack q .. | .nack q _ => q = p
    | .choose r .. | .send _ r _ | .finish r _ => coord n r = p
    | _ => False}

-- Runs of the algorithm in which every correct process makes progress. `ArticleRun` supplies the
-- execution, a detector of class ◇S with a permitted history, a correct majority, the proposals of
-- the correct processes, reliable channels and the reliable broadcast of decision requests. The
-- logs in `progress` are those of the execution: the first is empty and `ev` determines the others.
structure FairRun [DecidableEq V] (ev : ℕ → Event n V)
    (F : FailureDetector.FailurePattern (Proc n)) (D : FailureDetector.Detector (Proc n))
    (H : FailureDetector.History (Proc n)) : Prop extends ArticleRun ev F D H where
  /-- A correct process that from some tick on always has an enabled instruction executes
  instructions at arbitrarily late ticks. -/
  progress : ∃ (logs : ℕ → List (Event n V)) (execution : (lts F H).OmegaExecution ⟨logs⟩ ⟨ev⟩),
    logs 0 = [] ∧ ∀ p ∈ F.correct, execution.WeaklyFair (Event.instructions p)
  /-- A correct process R-delivers a decision request only after its own proposal. -/
  handler : ∀ p ∈ F.correct, ∀ t r v, ev t = .deliver p r v →
    Seen ev t fun e => e.invoker = some p

/-! ### Events -/

private theorem eq_advance {e : Event n V} {p : Proc n} {r : ℕ} (hr : 0 < r)
    (h : e.slot p = 5 * r + 1) : e = .advance p r := by
  cases e <;> simp only [Event.slot, Event.actor] at h <;> split_ifs at h <;> simp_all <;> omega

private theorem eq_report {e : Event n V} {p : Proc n} {r : ℕ} (h : e.slot p = 5 * r + 2) :
    ∃ s v, e = .report p r s v := by
  cases e <;> simp only [Event.slot, Event.actor] at h <;> split_ifs at h <;> simp_all <;> omega

private theorem eq_choose {e : Event n V} {p : Proc n} {r : ℕ} (h : e.slot p = 5 * r + 3) :
    p = coord n r ∧ ∃ s v, e = .choose r s v := by
  cases e <;> simp only [Event.slot, Event.actor] at h <;> split_ifs at h <;> simp_all <;> omega

private theorem eq_reply {e : Event n V} {p : Proc n} {r : ℕ} (h : e.slot p = 5 * r + 4) :
    (∃ v, e = .ack p r v) ∨ e = .nack p r := by
  cases e <;> simp only [Event.slot, Event.actor] at h <;> split_ifs at h <;> simp_all <;> omega

private theorem eq_finish {e : Event n V} {p : Proc n} {r : ℕ} (h : e.slot p = 5 * r + 5) :
    p = coord n r ∧ ∃ out, e = .finish r out := by
  cases e <;> simp only [Event.slot, Event.actor] at h <;> split_ifs at h <;> simp_all <;> omega

-- The only instructions without a number are the individual sends of a suggestion.
private theorem route_of_slot_eq_zero {e : Event n V} {p : Proc n}
    (he : e ∈ Event.instructions p) (h : e.slot p = 0) : ∃ q r, e.route = some (q, r) := by
  cases e <;> simp_all [Event.instructions, Event.slot, Event.actor, Event.route]

private theorem eq_deliver_of_upcall {e : Event n V} {p : Proc n} (h : (e.upcall p).isSome) :
    ∃ r v, e = .deliver p r v := by
  cases e <;> simp_all [Event.upcall]

private theorem eq_deliver_of_rb {e : Event n V} {p : Proc n} {r : ℕ} {v : V}
    (h : e.rb = some (.deliver p (r, v))) : e = .deliver p r v := by
  cases e with
  | finish k out => cases out <;> simp [Event.rb] at h
  | _ => simp_all [Event.rb]

-- A register that was written holds a value.
private theorem isSome_latest {A : Type*} {f : Event n V → Option A} {i t : ℕ} (hi : i < t)
    (h : (f (ev i)).isSome) : (latest ev f t).isSome := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases hk : f (ev k) with
    | some a => simp [latest, hk]
    | none =>
      have : i ≠ k := by rintro rfl; simp [hk] at h
      simpa [latest, hk] using ih (by omega)

private theorem isSome_selection {i t r s : ℕ} {v : V} (hi : i < t) (h : ev i = .choose r s v) :
    (latest ev (Event.selection r) t).isSome :=
  isSome_latest hi (by simp [h, Event.selection])

variable [DecidableEq V] {F : FailureDetector.FailurePattern (Proc n)}
    {D : FailureDetector.Detector (Proc n)} {H : FailureDetector.History (Proc n)}

/-! ### The program order of one process -/

private theorem guard_at (h : ∀ t, Enabled ev F H t (ev t)) {t : ℕ} {e : Event n V}
    (he : ev t = e) : Guard ev H t e := he ▸ (h t).2.2

-- An individual send follows the selection of its value by the coordinator.
private theorem choose_of_route (h : ∀ t, Enabled ev F H t (ev t)) {i r : ℕ} {q : Proc n}
    (hi : (ev i).route = some (q, r)) :
    ∃ j < i, ∃ s v, ev j = .choose r s v ∧ ev i = .send q r v := by
  obtain ⟨v, he⟩ : ∃ v, ev i = .send q r v := by cases he : ev i <;> simp_all [Event.route]
  obtain ⟨j, hj, s, hs⟩ := select_at (guard_at h he).1
  exact ⟨j, hj, s, v, hs, he⟩

private theorem ready_of_slot (h : ∀ t, Enabled ev F H t (ev t)) {t r : ℕ} {p : Proc n}
    (ht : (ev t).slot p = 5 * r + 4) : ReadyToReply ev t p r := by
  rcases eq_reply ht with ⟨v, he⟩ | he <;> exact (guard_at h he).1

-- The numbers of the instructions that `p` executes in every round, and of those that it executes
-- in the rounds that it coordinates.
private def Mandatory (p : Proc n) (k : ℕ) : Prop :=
  ∃ r, 0 < r ∧ (k = 5 * r + 1 ∨ k = 5 * r + 2 ∨ k = 5 * r + 4 ∨
    p = coord n r ∧ (k = 5 * r + 3 ∨ k = 5 * r + 5))

-- No such instruction is skipped.
private theorem exists_slot_eq (h : ∀ t, Enabled ev F H t (ev t)) {p : Proc n} {k : ℕ}
    (hk : Mandatory p k) {t : ℕ} (ht : k ≤ (ev t).slot p) : ∃ i, (ev i).slot p = k := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases ht.eq_or_lt with heq | hlt
    · exact ⟨t, heq.symm⟩
    suffices ∃ i < t, k ≤ (ev i).slot p from this.elim fun i hi => ih i hi.1 hi.2
    obtain ⟨r, hr, hk⟩ := hk
    obtain ⟨m, hm⟩ : ∃ m, (ev t).slot p = 5 * m + 1 ∨ (ev t).slot p = 5 * m + 2 ∨
        (ev t).slot p = 5 * m + 3 ∨ (ev t).slot p = 5 * m + 4 ∨ (ev t).slot p = 5 * m + 5 :=
      ⟨((ev t).slot p - 1) / 5, by omega⟩
    rcases hm with hm | hm | hm | hm | hm
    · obtain ⟨-, -, rfl | ⟨i, hi⟩⟩ := guard_at h (eq_advance (by omega) hm)
      · omega
      refine ⟨i, i.isLt, ?_⟩
      split_ifs at hi with hc
      · omega
      · rcases eq_or_ne r (m - 1) with rfl | hrm
        · simp only [hc, false_and, or_false] at hk
          omega
        · omega
    · obtain ⟨s, v, he⟩ := eq_report hm
      obtain ⟨-, ⟨i, hi⟩, -⟩ := guard_at h he
      exact ⟨i, i.isLt, by simp only [hi, Event.slot, Event.actor, ite_true]; omega⟩
    · obtain ⟨rfl, s, v, he⟩ := eq_choose hm
      obtain ⟨-, ⟨i, hi⟩, -⟩ := guard_at h he
      exact ⟨i, i.isLt, by omega⟩
    · obtain ⟨⟨i, hi⟩, hroute⟩ := ready_of_slot h hm
      by_cases hc : p = coord n m
      · obtain ⟨a, ha⟩ := hroute hc p
        obtain ⟨b, hb, s, v, he, -⟩ := choose_of_route h ha
        exact ⟨b, by omega, by simp only [he, Event.slot, Event.actor, ← hc, ite_true]; omega⟩
      · refine ⟨i, i.isLt, ?_⟩
        rcases eq_or_ne r m with rfl | hrm
        · simp only [hc, false_and, or_false] at hk
          omega
        · omega
    · obtain ⟨rfl, out, he⟩ := eq_finish hm
      obtain ⟨⟨i, hi⟩, -⟩ := guard_at h he
      exact ⟨i, i.isLt, by omega⟩

private theorem enabled_of {p : Proc n} (hp : p ∈ F.correct) {e : Event n V}
    (hact : e.actor = some p) {k t : ℕ} (hle : ∀ i < t, (ev i).slot p ≤ k)
    (hk : e.slot p = 0 ∨ k < e.slot p) (hg : Guard ev H t e) : Enabled ev F H t e := by
  refine ⟨fun q hq => ?_, fun q hq i => ?_, hg⟩
  · obtain rfl := Option.some.inj (hact.symm.trans hq)
    exact hp t
  · obtain rfl : p = q := by
      by_contra hne
      simp [Event.slot, hact, hne] at hq
    exact (hle i i.isLt).trans_lt (hk.resolve_left hq)

/-! ### Progress of one process -/

-- An action class is enabled on the log at tick `t` if one of its events is enabled on the stream.
theorem actionClassEnabled_iff {logs : ℕ → List (Event n V)} (init : logs 0 = [])
    (execution : (lts F H).OmegaExecution ⟨logs⟩ ⟨ev⟩) (actions : Set (Event n V)) (t : ℕ) :
    (lts F H).ActionClassEnabled actions (logs t) ↔ ∃ e ∈ actions, Enabled ev F H t e := by
  have hist (t : ℕ) : (logs t).length = t ∧ ∀ i < t, (logs t)[i]? = some (ev i) := by
    induction t with
    | zero => simp [init]
    | succ k ih =>
      have hs : logs (k + 1) = logs k ++ [ev k] := (execution k).2
      refine ⟨by simp [hs, ih.1], fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [hs, List.getElem?_append_left (by omega), ih.2 i hi]
      · simp [hs, ih.1]
  have key (e : Event n V) : Enabled (fun i => (logs t)[i]?.getD .idle) F H (logs t).length e ↔
      Enabled ev F H t e := by
    rw [(hist t).1]
    exact enabled_congr e fun i hi => by simp [(hist t).2 i hi]
  exact ⟨fun ⟨e, he, _, h, _⟩ => ⟨e, he, (key e).mp h⟩,
    fun ⟨e, he, h⟩ => ⟨e, he, _, (key e).mpr h, rfl⟩⟩

private theorem FairRun.enabled (a : FairRun ev F D H) (t : ℕ) : Enabled ev F H t (ev t) :=
  (a.legalPrefix (t + 1)).1 ⟨t, t.lt_succ_self⟩

-- A correct process executes instruction number `k + 1` if, until it does, some instruction of its
-- is enabled from some tick on: it executes each instruction once, and only finitely many of them
-- come before that one.
private theorem FairRun.exists_slot (a : FairRun ev F D H) {p : Proc n} (hp : p ∈ F.correct)
    {k : ℕ} (hk : Mandatory p (k + 1)) (hen : ∀ᶠ t in atTop, (∀ i < t, (ev i).slot p ≤ k) →
      ∃ e ∈ Event.instructions p, Enabled ev F H t e) : ∃ t, (ev t).slot p = k + 1 := by
  by_contra hno
  have hle (t : ℕ) : (ev t).slot p ≤ k :=
    Nat.le_of_not_lt fun hlt => hno (exists_slot_eq a.enabled hk hlt)
  obtain ⟨logs, execution, init, hfair⟩ := a.progress
  obtain ⟨T, hT⟩ := eventually_atTop.mp hen
  have hinf : {t | ev t ∈ Event.instructions p}.Infinite :=
    Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨t, ht, he⟩ := hfair p hp ⟨T, fun t ht =>
        (actionClassEnabled_iff init execution _ t).mpr (hT t ht fun i _ => hle i)⟩ (N + 1)
      exact ⟨t, he, ht⟩
  have hfin : (Set.Iic k ×ˢ insert none (some '' (Set.univ ×ˢ Set.Iic k)) :
      Set (ℕ × Option (Proc n × ℕ))).Finite :=
    (Set.finite_Iic k).prod (((Set.finite_univ.prod (Set.finite_Iic k)).image some).insert none)
  obtain ⟨i, -, j, hj, hij, heq⟩ := hinf.exists_lt_map_eq_of_mapsTo
    (f := fun t => ((ev t).slot p, (ev t).route)) (fun t ht => by
      refine ⟨hle t, ?_⟩
      change (ev t).route ∈ _
      cases hr : (ev t).route with
      | none => exact Set.mem_insert _ _
      | some x =>
        obtain ⟨c, -, s, v, hc, hs⟩ := choose_of_route a.enabled hr
        have hp : coord n x.2 = p := by
          have : ev t ∈ Event.instructions p := ht
          rwa [hs] at this
        have := hle c
        simp only [hc, Event.slot, Event.actor, hp, ite_true] at this
        exact .inr ⟨x, ⟨trivial, show x.2 ≤ k by omega⟩, rfl⟩) hfin
  simp only [Prod.mk.injEq] at heq
  by_cases hs : (ev j).slot p = 0
  · obtain ⟨q, r, hr⟩ := route_of_slot_eq_zero hj hs
    obtain ⟨c, -, s, v, hc, hv⟩ := choose_of_route a.enabled hr
    obtain ⟨d, -, u, w, hd, hw⟩ := choose_of_route a.enabled (heq.2.trans hr)
    obtain rfl := choose_unique (T := max c d + 1) (fun t => a.enabled t) (by omega) (by omega)
      hc hd
    exact (guard_at a.enabled hv).2.1 ⟨⟨i, hij⟩, hw⟩
  · exact ((a.enabled j).2.1 p hs ⟨i, hij⟩).ne heq.1

/-! ### One round -/

omit [DecidableEq V] in
private theorem mem_crashed {p : Proc n} (hp : p ∉ F.correct) : p ∈ F.crashed := by
  simpa [FailureDetector.FailurePattern.correct, FailureDetector.FailurePattern.crashed] using hp

private theorem FairRun.isQuorum (a : FairRun ev F D H) {S : Finset (Proc n)}
    (h : ∀ q ∈ F.correct, q ∈ S) : (Paxos.QuorumSystem.majority (Proc n)).IsQuorum S := by
  obtain ⟨Q, hQ, hc⟩ := a.majority
  exact lt_of_lt_of_le hQ (Nat.mul_le_mul_left 2 (Finset.card_le_card fun q hq => h q (hc q hq)))

omit [DecidableEq V] in
private theorem eventually_forall_correct {P : Proc n → ℕ → Prop}
    (h : ∀ q ∈ F.correct, ∃ j, ∀ t > j, P q t) : ∀ᶠ t in atTop, ∀ q ∈ F.correct, P q t := by
  refine eventually_all.2 fun q => ?_
  by_cases hq : q ∈ F.correct
  · obtain ⟨j, hj⟩ := h q hq
    filter_upwards [eventually_gt_atTop j] with t ht _ using hj t ht
  · exact .of_forall fun t h => absurd h hq

-- A suggestion sent to a correct process stays in its inbox from some tick on.
private theorem eventually_suggested (a : FairRun ev F D H) {p : Proc n} (hp : p ∈ F.correct)
    {i r : ℕ} (hi : (ev i).route = some (p, r)) :
    ∀ᶠ t in atTop, (latest ev (Event.suggested p r) t).isSome := by
  obtain ⟨-, -, -, v, -, hv⟩ := choose_of_route a.enabled hi
  obtain ⟨j, -, hj⟩ := a.channels i (.suggest p r v) (by rw [hv]; rfl) _ rfl hp
  filter_upwards [eventually_gt_atTop j] with t ht
  exact isSome_latest ht (by simp [hj, Event.suggested])

section Round

variable (a : FairRun ev F D H) {r : ℕ} (hr : 0 < r)

include a hr

-- A correct process that starts the round sends its estimate.
private theorem exists_report {p : Proc n} (hp : p ∈ F.correct) (hs : ∃ t, ev t = .advance p r) :
    ∃ t s v, ev t = .report p r s v := by
  obtain ⟨t₀, h₀⟩ := hs
  obtain ⟨t, ht⟩ := a.exists_slot hp (k := 5 * r + 1) ⟨r, hr, .inr (.inl rfl)⟩ (by
    filter_upwards [eventually_gt_atTop t₀] with t ht hle
    obtain ⟨-, ⟨⟨i, hi⟩, -⟩, -⟩ := guard_at a.enabled h₀
    have hv : (latest ev (Event.writeAt p) t).isSome := by
      refine isSome_latest (i.isLt.trans ht) ?_
      cases hc : ev i <;> simp_all [Event.invoker, Event.writeAt]
    obtain ⟨⟨b, v⟩, hv⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨.report p r (stamp ev p t) v, rfl, enabled_of hp rfl hle
      (by simp [Event.slot, Event.actor]) ⟨hr, ⟨⟨t₀, ht⟩, h₀⟩, by simp [hv], rfl⟩⟩)
  exact ⟨t, eq_report ht⟩

variable (hrep : ∀ p ∈ F.correct, ∃ t s v, ev t = .report p r s v)

include hrep

-- A correct coordinator receives a majority of estimates and selects a value.
private theorem exists_choose (hc : coord n r ∈ F.correct) : ∃ t s v, ev t = .choose r s v := by
  obtain ⟨t₀, s₀, v₀, h₀⟩ := hrep _ hc
  have hall : ∀ᶠ t in atTop, ∀ q ∈ F.correct, (latest ev (Event.incoming r q) t).isSome :=
    eventually_forall_correct fun q hq => by
      obtain ⟨i, s, v, hi⟩ := hrep q hq
      obtain ⟨j, -, hj⟩ := a.channels i (.report q r s v) (by rw [hi]; rfl) _ rfl hc
      exact ⟨j, fun t ht => isSome_latest ht (by simp [hj, Event.incoming])⟩
  have hk : Mandatory (coord n r) (5 * r + 3) := ⟨r, hr, .inr (.inr (.inr ⟨rfl, .inl rfl⟩))⟩
  obtain ⟨t, ht⟩ := a.exists_slot hc hk (by
    filter_upwards [eventually_gt_atTop t₀, hall] with t ht hall hle
    have hmem {q : Proc n} (hq : (latest ev (Event.incoming r q) t).isSome) :
        q ∈ reporters ev t r := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
    obtain ⟨q, hq, hmax⟩ := (reporters ev t r).exists_max_image
      (fun q => ((latest ev (Event.incoming r q) t).map Prod.fst).getD 0) ⟨_, hmem (hall _ hc)⟩
    obtain ⟨⟨s, v⟩, hsv⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hq).2
    refine ⟨.choose r s v, rfl, enabled_of hc rfl hle (by simp [Event.slot, Event.actor])
      ⟨hr, ⟨⟨t₀, ht⟩, by simp [h₀, Event.slot, Event.actor]⟩,
        a.isQuorum fun q hq => hmem (hall q hq), ⟨q, hsv⟩, fun q' => ?_⟩⟩
    cases hq' : latest ev (Event.incoming r q') t with
    | none => exact Nat.zero_le s
    | some x => simpa [hsv, hq'] using hmax q' (hmem (by simp [hq'])))
  exact ⟨t, (eq_choose ht).2⟩

-- A correct coordinator sends its value to every process and replies to itself.
private theorem exists_reply_coord (hc : coord n r ∈ F.correct) :
    ∃ t, (ev t).slot (coord n r) = 5 * r + 4 := by
  obtain ⟨t₀, s, v, h₀⟩ := exists_choose a hr hrep hc
  have hself : ∀ᶠ t in atTop, (Seen ev t fun e => e.route = some (coord n r, r)) →
      (latest ev (Event.suggested (coord n r) r) t).isSome := by
    by_cases h : ∃ i, (ev i).route = some (coord n r, r)
    · filter_upwards [eventually_suggested a hc h.choose_spec] with t ht _ using ht
    · exact .of_forall fun t ⟨i, hi⟩ => (h ⟨i, hi⟩).elim
  refine a.exists_slot hc (k := 5 * r + 3) ⟨r, hr, .inr (.inr (.inl rfl))⟩ ?_
  filter_upwards [eventually_gt_atTop t₀, hself] with t ht hself hle
  by_cases hall : ∀ q, Seen ev t fun e => e.route = some (q, r)
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hself (hall _))
    obtain ⟨-, ⟨i, hi⟩, -⟩ := guard_at a.enabled h₀
    exact ⟨.ack (coord n r) r w, rfl, enabled_of hc rfl hle (by simp [Event.slot, Event.actor])
      ⟨⟨⟨⟨i, i.isLt.trans ht⟩, hi⟩, fun _ => hall⟩, hw⟩⟩
  · obtain ⟨q, hq⟩ := not_forall.mp hall
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (isSome_selection ht h₀)
    exact ⟨.send q r w, rfl, enabled_of hc rfl hle (by simp [Event.slot])
      ⟨hw, fun ⟨i, hi⟩ => hq ⟨i, by simp [hi, Event.route]⟩,
        fun i => Nat.lt_succ_of_le (hle i i.isLt)⟩⟩

-- Every correct process replies: it receives the value of a correct coordinator, and it suspects a
-- crashed one from some tick on.
private theorem exists_reply {p : Proc n} (hp : p ∈ F.correct) :
    ∃ t, (ev t).slot p = 5 * r + 4 := by
  by_cases hpc : p = coord n r
  · subst hpc
    exact exists_reply_coord a hr hrep hp
  obtain ⟨t₀, s, v, h₀⟩ := hrep p hp
  have hwait : ∀ᶠ t in atTop,
      (latest ev (Event.suggested p r) t).isSome ∨ coord n r ∈ H p t := by
    by_cases hc : coord n r ∈ F.correct
    · obtain ⟨t₁, h₁⟩ := exists_reply_coord a hr hrep hc
      obtain ⟨i, hi⟩ := (ready_of_slot a.enabled h₁).2 rfl p
      filter_upwards [eventually_suggested a hp hi] with t ht using .inl ht
    · obtain ⟨T, hT⟩ := a.detector.1 F H a.history
      filter_upwards [eventually_ge_atTop T] with t ht
      exact .inr (hT _ (mem_crashed hc) p hp t ht)
  refine a.exists_slot hp (k := 5 * r + 3) ⟨r, hr, .inr (.inr (.inl rfl))⟩ ?_
  filter_upwards [eventually_gt_atTop t₀, hwait] with t ht hwait hle
  have hready : ReadyToReply ev t p r :=
    ⟨⟨⟨t₀, ht⟩, by simp [h₀, Event.slot, Event.actor]⟩, fun h => absurd h hpc⟩
  cases hl : latest ev (Event.suggested p r) t with
  | some w =>
    exact ⟨.ack p r w, rfl, enabled_of hp rfl hle (by simp [Event.slot, Event.actor])
      ⟨hready, hl⟩⟩
  | none =>
    exact ⟨.nack p r, rfl, enabled_of hp rfl hle (by simp [Event.slot, Event.actor])
      ⟨hready, hl, by simpa [hl] using hwait⟩⟩

-- A correct coordinator receives a majority of replies and ends the round.
private theorem exists_finish (hc : coord n r ∈ F.correct) : ∃ t out, ev t = .finish r out := by
  obtain ⟨t₀, h₀⟩ := exists_reply a hr hrep hc
  obtain ⟨i, hi⟩ := (ready_of_slot a.enabled h₀).2 rfl (coord n r)
  obtain ⟨j, hj, s, v, hv, -⟩ := choose_of_route a.enabled hi
  have hall : ∀ᶠ t in atTop, ∀ q ∈ F.correct, q ∈ replies ev t r false :=
    eventually_forall_correct fun q hq => by
      obtain ⟨i, hi⟩ := exists_reply a hr hrep hq
      obtain ⟨b, hb⟩ : ∃ b, (ev i).sent = some (.reply q r b) := by
        rcases eq_reply hi with ⟨w, he⟩ | he
        · exact ⟨true, by rw [he]; rfl⟩
        · exact ⟨false, by rw [he]; rfl⟩
      obtain ⟨j, -, hj⟩ := a.channels i _ hb _ rfl hc
      refine ⟨j, fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨j, ht⟩, ?_⟩⟩
      cases b
      · exact .inr ⟨rfl, hj⟩
      · exact .inl hj
  have hk : Mandatory (coord n r) (5 * r + 5) := ⟨r, hr, .inr (.inr (.inr ⟨rfl, .inr rfl⟩))⟩
  obtain ⟨t, ht⟩ := a.exists_slot hc hk (by
    filter_upwards [eventually_gt_atTop t₀, hall] with t ht hall hle
    obtain ⟨w, hw⟩ :=
      Option.isSome_iff_exists.mp (isSome_selection (hj.trans (i.isLt.trans ht)) hv)
    refine ⟨.finish r (if (replies ev t r true).card * 2 > n + 1 then some w else none), rfl,
      enabled_of hc rfl hle (by simp [Event.slot, Event.actor])
        ⟨⟨⟨t₀, ht⟩, h₀⟩, a.isQuorum hall, ?_⟩⟩
    split_ifs with hm
    · exact ⟨rfl, hw⟩
    · rfl)
  exact ⟨t, (eq_finish ht).2⟩

end Round

/-! ### All rounds -/

-- As long as no correct process R-delivers a request, every correct process starts every round.
private theorem exists_advance (a : FairRun ev F D H)
    (hno : ∀ p ∈ F.correct, ∀ t r v, ev t ≠ .deliver p r v) {r : ℕ} (hr : 0 < r) :
    ∀ p ∈ F.correct, ∃ t, ev t = .advance p r := by
  have hopen {p : Proc n} (hp : p ∈ F.correct) : ∀ᶠ t in atTop, OpenGuard ev p t := by
    obtain ⟨t₀, v, h₀⟩ := a.proposes p hp
    filter_upwards [eventually_gt_atTop t₀] with t ht
    refine ⟨⟨⟨t₀, ht⟩, by simp [h₀, Event.invoker]⟩, fun i hi => ?_⟩
    obtain ⟨r, v, he⟩ := eq_deliver_of_upcall hi
    exact absurd he (hno p hp i r v)
  -- It is enough that the previous round is over from some tick on.
  have hnext {r : ℕ} (hr : 0 < r) {p : Proc n} (hp : p ∈ F.correct)
      (hdone : ∀ᶠ t in atTop, r = 1 ∨ Done ev t p (r - 1)) : ∃ t, ev t = .advance p r := by
    obtain ⟨t, ht⟩ := a.exists_slot hp (k := 5 * r) ⟨r, hr, .inl rfl⟩ (by
      filter_upwards [hopen hp, hdone] with t ho hd hle
      exact ⟨.advance p r, rfl, enabled_of hp rfl hle (by simp [Event.slot, Event.actor])
        ⟨hr, ho, hd⟩⟩)
    exact ⟨t, eq_advance hr ht⟩
  induction r, hr using Nat.le_induction with
  | base => exact fun p hp => hnext one_pos hp (.of_forall fun _ => .inl rfl)
  | succ r hr ih =>
    have hrep (p : Proc n) (hp : p ∈ F.correct) := exists_report a hr hp (ih p hp)
    intro p hp
    obtain ⟨t₀, h₀⟩ : ∃ t, (ev t).slot p = if p = coord n r then 5 * r + 5 else 5 * r + 4 := by
      split_ifs with hpc
      · subst hpc
        obtain ⟨t, out, ht⟩ := exists_finish a hr hrep hp
        exact ⟨t, by simp [ht, Event.slot, Event.actor]⟩
      · exact exists_reply a hr hrep hp
    refine hnext r.succ_pos hp ?_
    filter_upwards [eventually_gt_atTop t₀] with t ht using .inr ⟨⟨t₀, ht⟩, h₀⟩

private theorem FairRun.exists_deliver (a : FairRun ev F D H) :
    ∃ p ∈ F.correct, ∃ t r v, ev t = .deliver p r v := by
  by_contra! hno
  obtain ⟨T, q, hq, hT⟩ := a.detector.2 F H a.history
  -- From some tick on only correct processes act, and none of them suspects `q`.
  obtain ⟨T', hT'⟩ : ∃ T', ∀ t ≥ T', ∀ p, p ∉ F.crashedBy t → q ∉ H p t := by
    have (p : Proc n) : ∀ᶠ t in atTop, p ∉ F.crashedBy t → p ∈ F.correct := by
      by_cases hp : p ∈ F.correct
      · exact .of_forall fun _ _ => hp
      · obtain ⟨t₀, h₀⟩ := mem_crashed hp
        filter_upwards [eventually_ge_atTop t₀] with t ht hnot using absurd (F.mono ht h₀) hnot
    obtain ⟨T', hT'⟩ := eventually_atTop.mp ((eventually_all.2 this).and (eventually_ge_atTop T))
    exact ⟨T', fun t ht p hp => hT t (hT' t ht).2 p ((hT' t ht).1 p hp)⟩
  -- Some round coordinated by `q` starts only after that tick.
  obtain ⟨r, hr, rfl, hlate⟩ : ∃ r, 0 < r ∧ coord n r = q ∧
      ∀ i < T', ∀ p, (ev i).slot p < 5 * r := by
    let B := (Finset.range T').sup fun i => Finset.univ.sup fun p => (ev i).slot p
    have hB : B + 1 ≤ (B + 1) * (n + 1) := Nat.le_mul_of_pos_right _ n.succ_pos
    refine ⟨(B + 1) * (n + 1) + q, by omega, Fin.ext ?_, fun i hi p => ?_⟩
    · simp [coord, Nat.mod_eq_of_lt q.isLt]
    · have : (ev i).slot p ≤ B :=
        (Finset.le_sup (f := fun p => (ev i).slot p) (Finset.mem_univ p)).trans
          (Finset.le_sup (f := fun i => Finset.univ.sup fun p => (ev i).slot p)
            (Finset.mem_range.mpr hi))
      omega
  obtain ⟨t, out, ht⟩ := exists_finish a hr
    (fun p hp => exists_report a hr hp (exists_advance a hno hr p hp)) hq
  obtain ⟨-, hQ, hout⟩ := guard_at a.enabled ht
  -- Every reply that `q` has received in this round is an ACK.
  have hsub : replies ev t r false ⊆ replies ev t r true := by
    intro p hp
    obtain ⟨i, hi | ⟨-, hi⟩⟩ := (Finset.mem_filter.mp hp).2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, i, .inl hi⟩
    · obtain ⟨⟨j, hj⟩, -⟩ := guard_at a.enabled hi
      have hj : ev j = .nack p r := by cases he : ev j <;> simp_all [Event.sent]
      have hjT : T' ≤ j := by
        by_contra! hlt
        have := hlate j hlt p
        simp [hj, Event.slot, Event.actor] at this
      exact absurd (guard_at a.enabled hj).2.2 (hT' j hjT p ((a.enabled j).1 p (by rw [hj]; rfl)))
  have hacks : (replies ev t r true).card * 2 > n + 1 := by
    have h₁ := Finset.card_le_card hsub
    have h₂ : Fintype.card (Proc n) < 2 * (replies ev t r false).card := hQ
    rw [Fintype.card_fin] at h₂
    omega
  rw [ite_eq_left hacks] at hout
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.mp hout.1
  obtain ⟨t', -, h'⟩ := a.broadcast.validity _ hq (r, v) t (by rw [ht]; rfl)
  exact hno _ hq t' r v (eq_deliver_of_rb h')

/-- **Termination of rotating-coordinator consensus with an eventually strong detector.** Let
`n + 1` asynchronous processes run one instance of Chandra and Toueg's rotating-coordinator
consensus algorithm, in which process `r mod (n + 1)` coordinates round `r ≥ 1` and the values are
of any type with decidable equality. The events of a run occur one at a time, at the ticks
`0, 1, 2, …` of a clock that no process reads. A process that has crashed takes no step, and a
process is correct if it never crashes. Take an infinite run with failure pattern `F` such that:

* the failure detector `D` is of class ◇S (strong completeness and eventual weak accuracy), and the
  suspicions of the processes follow a history `H` that `D` permits for `F`;
* more than half of the processes are correct;
* every correct process proposes a value;
* channels are reliable: a message is received at most once and only after it is sent, and every
  message sent to a correct process is eventually received;
* decision requests are R-broadcast by the coordinators and R-delivered to the processes, with the
  validity, agreement and uniform integrity of reliable broadcast
  (`ReliableBroadcast.IsReliableBroadcast`);
* every correct process takes steps at arbitrarily late ticks, and makes progress: if from some tick
  on it always has an enabled instruction, then it executes instructions at arbitrarily late ticks;
* every correct process R-delivers decision requests only after its own proposal.

Then every correct process eventually decides, that is, it R-delivers a first decision request after
its own proposal.

The instructions of a process are the steps of the algorithm's loop, and one is enabled when the
process can execute it at once. A process that has proposed and has not decided starts the next
round. It sends the coordinator of the round its estimate, initially its proposal, with a timestamp,
the last round in which it sent an ACK, or `0` if there is none. Then it replies to the coordinator:
if it has received the coordinator's value, it takes this value as its estimate and sends an ACK,
and if it has not and suspects the coordinator, it sends a NACK. The coordinator also selects an
estimate with the greatest timestamp, once it has received estimates from a majority, takes it as
its own, and sends it to every process, one at a time, before its own reply. After that reply, it
ends the round once it has received replies from a majority, with a decision request for the
selected value if it has received ACKs from a majority.

Source: T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*,
Journal of the ACM 43(2):225–267, 1996,
Section 6.2, Figure 6, Lemma 6.2.2 and Theorem 6.2.3 (not read; unverified). The conditions on
progress and on R-deliveries before the proposal are introduced here. -/
theorem FairRun.terminates (a : FairRun ev F D H) {p : Proc n} (hp : p ∈ F.correct) :
    ∃ t v, Decides ev p t v := by
  classical
  obtain ⟨q, hq, t, r, v, ht⟩ := a.exists_deliver
  have hdel : ∃ t, (Event.upcall p (ev t)).isSome := by
    obtain ⟨t', h'⟩ := a.broadcast.agreement q hq (r, v) t (by rw [ht]; rfl) p hp
    exact ⟨t', by simp [eq_deliver_of_rb h', Event.upcall]⟩
  obtain ⟨r, v, hf⟩ := eq_deliver_of_upcall (Nat.find_spec hdel)
  exact ⟨Nat.find hdel, v, ⟨r, hf⟩, a.handler p hp _ r v hf,
    fun i hi => absurd hi (Nat.find_min hdel i.isLt)⟩

end Cslib.Distributed.RotatingCoordinator
