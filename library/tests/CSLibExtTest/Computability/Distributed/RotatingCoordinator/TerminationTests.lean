/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.RotatingCoordinator.Termination

/-!
# Fair and unfair runs of rotating-coordinator consensus

Three processes execute a finite script, and then every process that has not crashed polls forever.

* `crash`: process 1, the coordinator of round 1, has crashed. The other two suspect it and decide
  in round 2. This is a `FairRun`, so its clauses can hold together.
* `polls`: the processes propose and then only poll. All the clauses of a `FairRun` hold except
  `progress`, and process 0 is correct and never decides.
* `lost`: process 2 R-delivers the only decision request before it proposes, joins round 1 late and
  waits in round 2 for processes that have decided and stopped. All the clauses of a `FairRun` hold
  except `handler`, and process 2 is correct and never decides.
-/

namespace Cslib.Distributed.RotatingCoordinator.TerminationTests

private abbrev E := Event 2 Bool

-- The coordinator of round 1, process 1, sends the suggestions. Polls are not instructions.
example : (.send 0 1 true : E) ∈ Event.instructions 1 := rfl
example : (.send 0 1 true : E) ∉ Event.instructions 0 := by change coord 2 1 ≠ 0; decide
example : (.ack 0 1 true : E) ∈ Event.instructions 0 := rfl
example : (.wait 0 : E) ∉ Event.instructions 0 := id

/-! ### Scripted runs -/

-- Process 1 has crashed from the start if `b`, and no other process ever crashes.
private def dead (b : Bool) (p : Proc 2) : Bool := b && p == 1

private def failures (b : Bool) : FailureDetector.FailurePattern (Proc 2) where
  crashedBy _ := {p | dead b p = true}
  mono := monotone_const
  exists_correct := ⟨0, fun _ h => by cases b <;> exact absurd h (by decide)⟩

-- Every process always suspects exactly the processes that ever crash.
private def suspects (b : Bool) : FailureDetector.History (Proc 2) :=
  fun _ _ => {p | dead b p = true}

private def detector : FailureDetector.Detector (Proc 2) := fun F => {fun _ _ => F.crashed}

private def poll (b : Bool) (t : ℕ) : Proc 2 := if dead b (coord 2 t) then 0 else coord 2 t

private def run (b : Bool) (script : Array E) (t : ℕ) : E := script[t]?.getD (.wait (poll b t))

private instance instDecidableEnabled (b : Bool) (ev : ℕ → E) (t : ℕ) (e : E) :
    Decidable (Enabled ev (failures b) (suspects b) t e) := by
  refine @instDecidableAnd _ _ (inferInstanceAs <| Decidable <|
    ∀ p, e.actor = some p → ¬ dead b p = true) (@instDecidableAnd _ _ inferInstance ?_)
  cases e <;> simp only [Guard, suspects, Set.mem_ofPred_eq, Paxos.QuorumSystem.majority] <;>
    infer_instance

private theorem correct_iff {b : Bool} {p : Proc 2} :
    p ∈ (failures b).correct ↔ dead b p = false := by
  change (∀ _, ¬ dead b p = true) ↔ _
  simp

private def crash : Array E := #[
  .propose 0 false, .propose 2 true,
  .advance 0 1, .report 0 1 0 false, .nack 0 1, .advance 2 1, .report 2 1 0 true, .nack 2 1,
  .advance 0 2, .report 0 2 0 false, .advance 2 2, .report 2 2 0 true,
  .receive (.report 0 2 0 false), .receive (.report 2 2 0 true), .choose 2 0 false,
  .send 0 2 false, .send 1 2 false, .send 2 2 false,
  .receive (.suggest 0 2 false), .ack 0 2 false, .receive (.suggest 2 2 false), .ack 2 2 false,
  .receive (.reply 0 2 true), .receive (.reply 2 2 true), .finish 2 (some false),
  .deliver 0 2 false, .deliver 2 2 false]

private def polls : Array E := #[.propose 0 false, .propose 1 true, .propose 2 false]

private def lost : Array E := #[
  .propose 0 true, .propose 1 true,
  .advance 0 1, .report 0 1 0 true, .advance 1 1, .report 1 1 0 true,
  .receive (.report 0 1 0 true), .receive (.report 1 1 0 true), .choose 1 0 true,
  .send 0 1 true, .send 1 1 true, .send 2 1 true,
  .receive (.suggest 0 1 true), .ack 0 1 true, .receive (.suggest 1 1 true), .ack 1 1 true,
  .receive (.reply 0 1 true), .receive (.reply 1 1 true), .finish 1 (some true),
  .deliver 2 1 true, .deliver 0 1 true, .deliver 1 1 true,
  .propose 2 false, .advance 2 1, .report 2 1 0 false, .receive (.suggest 2 1 true), .ack 2 1 true,
  .receive (.report 2 1 0 false), .receive (.reply 2 1 true),
  .advance 2 2, .report 2 2 1 true, .receive (.report 2 2 1 true)]

private theorem run_tail {b : Bool} {script : Array E} {t : ℕ} (ht : script.size ≤ t) :
    run b script t = .wait (poll b t) := by
  simp [run, Array.getElem?_eq_none ht]

private theorem lt_of_deliver {b : Bool} {script : Array E} {t r : ℕ} {p : Proc 2} {v : Bool}
    (h : run b script t = .deliver p r v) : t < script.size :=
  Nat.lt_of_not_le fun ht => by simp [run_tail ht] at h

private theorem poll_alive (b : Bool) (t : ℕ) : dead b (poll b t) = false := by
  unfold poll
  split_ifs with h
  · cases b <;> rfl
  · simpa using h

/-! ### The clauses of `ArticleRun` -/

-- The obligations of the channels and of reliable broadcast that a scripted event creates.
private def Served (b : Bool) (script : Array E) (i : Fin script.size) : Prop :=
  (match (run b script i).sent with
    | none => True
    | some m => ∀ p, (Event.receive m).actor = some p → dead b p = false →
      ∃ j : Fin script.size, i < j ∧ run b script j = .receive m) ∧
  match run b script i with
    | .finish r (some v) => dead b (coord 2 r) = false →
      ∃ j : Fin script.size, i ≤ j ∧ run b script j = .deliver (coord 2 r) r v
    | .deliver p r v =>
      (dead b p = false → ∀ q, dead b q = false →
        ∃ j : Fin script.size, run b script j = .deliver q r v) ∧
      (∀ j : Fin script.size, run b script j = .deliver p r v → j = i) ∧
      ∃ j : Fin script.size, j < i ∧ run b script j = .finish r (some v)
    | _ => True

private instance instDecidableServed (b : Bool) (script : Array E) (i : Fin script.size) :
    Decidable (Served b script i) :=
  @instDecidableAnd _ _ (by split <;> infer_instance) (by split <;> infer_instance)

private theorem rb_deliver {e : E} {p : Proc 2} {m : ℕ × Bool} (h : e.rb = some (.deliver p m)) :
    e = .deliver p m.1 m.2 := by
  cases e with
  | finish k out => cases out <;> simp [Event.rb] at h
  | _ => simp_all [Event.rb, Prod.ext_iff]

private theorem rb_broadcast {e : E} {p : Proc 2} {m : ℕ × Bool}
    (h : e.rb = some (.broadcast p m)) : p = coord 2 m.1 ∧ e = .finish m.1 (some m.2) := by
  cases e with
  | finish k out =>
    cases out <;> simp only [Event.rb, Option.some.injEq, reduceCtorEq,
      ReliableBroadcast.Event.broadcast.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | _ => simp [Event.rb] at h

private theorem article {b : Bool} {script : Array E}
    (steps : ProgramPrefix (run b script) (failures b) (suspects b) script.size)
    (inputs : ∀ p, dead b p = false → ∃ i : Fin script.size, ∃ v, run b script i = .propose p v)
    (served : ∀ i, Served b script i) :
    ArticleRun (run b script) (failures b) detector (suspects b) := by
  -- Only scripted events send a message or concern reliable broadcast.
  have early {t : ℕ} (h : (run b script t).sent ≠ none ∨ (run b script t).rb ≠ none) :
      t < script.size := by
    by_contra! ht
    rw [run_tail ht] at h
    exact h.elim (absurd rfl) (absurd rfl)
  exact {
    execution := execution_of_programPrefixes fun T t => by
      by_cases ht : t.val < script.size
      · exact steps ⟨t, ht⟩
      rw [run_tail (by omega)]
      refine ⟨fun p hp => ?_, fun p hp => absurd (by simp [Event.slot]) hp, trivial⟩
      obtain rfl : poll b t = p := Option.some.inj hp
      exact correct_iff.mpr (poll_alive b t) t
    detector := by
      refine ⟨fun F h hh => ⟨0, fun p hp q _ t _ => ?_⟩, fun F h hh => ?_⟩
      · obtain rfl := hh
        exact hp
      · obtain rfl := hh
        obtain ⟨p, hp⟩ := F.exists_correct
        exact ⟨0, p, hp, fun t _ q _ ⟨i, hi⟩ => hp i hi⟩
    history := by
      refine funext fun p => funext fun t => Set.ext fun q => ?_
      exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
    majority := by
      refine ⟨Finset.univ.filter fun p => dead b p = false, ?_, fun p hp => ?_⟩
      · change 3 < 2 * (Finset.univ.filter fun p => dead b p = false).card
        cases b <;> decide
      · exact correct_iff.mpr (Finset.mem_filter.mp hp).2
    proposes := fun p hp => by
      obtain ⟨i, v, h⟩ := inputs p (correct_iff.mp hp)
      exact ⟨i, v, h⟩
    scheduling := fun p hp t => by
      refine ⟨3 * (t + script.size) + p, by omega, ?_⟩
      have hc : coord 2 (3 * (t + script.size) + p) = p := by
        refine Fin.ext ?_
        have := p.isLt
        simp only [coord]
        omega
      rw [run_tail (by omega)]
      simp [Event.actor, poll, hc, correct_iff.mp hp]
    channels := fun t m hm p hp hc => by
      have h := (served ⟨t, early (.inl (by simp [hm]))⟩).1
      simp only [hm] at h
      obtain ⟨j, hj, he⟩ := h p hp (correct_iff.mp hc)
      exact ⟨j, hj, he⟩
    broadcast := by
      constructor
      · intro p hp m t h
        have hs := (served ⟨t, early (.inr (by simp [h]))⟩).2
        obtain ⟨rfl, he⟩ := rb_broadcast h
        simp only [he] at hs
        obtain ⟨j, hj, he⟩ := hs (correct_iff.mp hp)
        exact ⟨j, hj, by rw [he]; rfl⟩
      · intro p hp m t h q hq
        have hs := (served ⟨t, early (.inr (by simp [h]))⟩).2
        simp only [rb_deliver h] at hs
        obtain ⟨j, he⟩ := hs.1 (correct_iff.mp hp) q (correct_iff.mp hq)
        exact ⟨j, by rw [he]; rfl⟩
      · intro p m t h
        have hs := (served ⟨t, early (.inr (by simp [h]))⟩).2
        simp only [rb_deliver h] at hs
        obtain ⟨-, hu, j, hj, he⟩ := hs
        exact ⟨fun i hi => congrArg Fin.val
          (hu ⟨i, early (.inr (by simp [hi]))⟩ (rb_deliver hi)), j, hj, by rw [he]; rfl⟩ }

/-! ### Processes with nothing left to execute -/

-- Where a process can stand when an instruction of its is enabled, by the number `M` of the last
-- instruction that it has executed.
private def Ready (ev : ℕ → E) (p : Proc 2) (t M : ℕ) : Prop :=
  OpenGuard ev p t ∧ (M < 6 ∨ ∃ r, M = 5 * r + 4 ∨ M = 5 * r + 5) ∨ (∃ r, M = 5 * r + 1) ∨
    (∃ r, M = 5 * r + 2 ∧ (p = coord 2 r → 3 < 2 * (reporters ev t r).card ∨
      ∀ q, Seen ev t fun e => e.route = some (q, r))) ∨
    (∃ r, M = 5 * r + 3) ∨ ∃ r, M = 5 * r + 4 ∧ p = coord 2 r

private theorem ready_of_enabled {ev : ℕ → E} {F : FailureDetector.FailurePattern (Proc 2)}
    {H : FailureDetector.History (Proc 2)} {p : Proc 2} {t M : ℕ} {e : E}
    (he : e ∈ Event.instructions p) (h : Enabled ev F H t e)
    (hle : ∀ i < t, (ev i).slot p ≤ M) (hat : ∃ i < t, (ev i).slot p = M) : Ready ev p t M := by
  obtain ⟨j, hj, hM⟩ := hat
  obtain ⟨-, hslot, hg⟩ := h
  replace hslot (k : ℕ) (hk : e.slot p = k + 1) : M ≤ k := by
    have := hslot p (by omega) ⟨j, hj⟩
    simp only at this
    omega
  cases e with
  | advance q r =>
    obtain rfl : q = p := he
    have hlt := hslot (5 * r) (by simp [Event.slot, Event.actor])
    obtain ⟨hr, ho, rfl | ⟨i, hi⟩⟩ := hg
    · exact .inl ⟨ho, .inl (by omega)⟩
    · have := hle i i.isLt
      refine .inl ⟨ho, .inr ⟨r - 1, ?_⟩⟩
      split_ifs at hi <;> omega
  | report q r s v =>
    obtain rfl : q = p := he
    have hlt := hslot (5 * r + 1) (by simp [Event.slot, Event.actor])
    obtain ⟨-, ⟨i, hi⟩, -⟩ := hg
    have := hle i i.isLt
    simp only [hi, Event.slot, Event.actor, ite_true] at this
    exact .inr (.inl ⟨r, by omega⟩)
  | choose r s v =>
    obtain rfl : coord 2 r = p := he
    have hlt := hslot (5 * r + 2) (by simp [Event.slot, Event.actor])
    obtain ⟨-, ⟨i, hi⟩, hQ, -⟩ := hg
    have := hle i i.isLt
    exact .inr (.inr (.inl ⟨r, by omega, fun _ => .inl hQ⟩))
  | send q r v =>
    obtain rfl : coord 2 r = p := he
    obtain ⟨i, hi, s, hs⟩ := select_at hg.1
    have h₁ := hle i hi
    have h₂ := hg.2.2 ⟨j, hj⟩
    simp only [hs, Event.slot, Event.actor, ite_true] at h₁
    exact .inr (.inr (.inr (.inl ⟨r, by simp only at h₂; omega⟩)))
  | finish r out =>
    obtain rfl : coord 2 r = p := he
    have hlt := hslot (5 * r + 4) (by simp [Event.slot, Event.actor])
    obtain ⟨⟨i, hi⟩, -⟩ := hg
    have := hle i i.isLt
    exact .inr (.inr (.inr (.inr ⟨r, by omega, rfl⟩)))
  | ack q r _ | nack q r =>
    obtain rfl : q = p := he
    have hlt := hslot (5 * r + 3) (by simp [Event.slot, Event.actor])
    obtain ⟨⟨⟨i, hi⟩, hall⟩, -⟩ := hg
    have := hle i i.isLt
    by_cases h₂ : M = 5 * r + 2
    · exact .inr (.inr (.inl ⟨r, h₂, fun hp => .inr (hall hp)⟩))
    · exact .inr (.inr (.inr (.inl ⟨r, by omega⟩)))
  | _ => exact he.elim

private theorem ready_run {b : Bool} {script : Array E} {p : Proc 2} {t : ℕ} {e : E} (M : ℕ)
    (ht : script.size ≤ t) (he : e ∈ Event.instructions p)
    (h : Enabled (run b script) (failures b) (suspects b) t e)
    (hM : (∀ i : Fin script.size, (run b script i).slot p ≤ M) ∧
      ∃ i : Fin script.size, (run b script i).slot p = M) : Ready (run b script) p t M := by
  obtain ⟨hle, i, hi⟩ := hM
  refine ready_of_enabled he h (fun i _ => ?_) ⟨i, by omega, hi⟩
  by_cases hi : i < script.size
  · exact hle ⟨i, hi⟩
  · rw [run_tail (by omega)]
    simp [Event.slot]

-- A process that has decided and has completed its last round has no enabled instruction.
private theorem quiet {b : Bool} {script : Array E} {p : Proc 2} {t : ℕ} {e : E} (M : ℕ)
    (ht : script.size ≤ t) (he : e ∈ Event.instructions p)
    (hM : (∀ i : Fin script.size, (run b script i).slot p ≤ M) ∧
      ∃ i : Fin script.size, (run b script i).slot p = M)
    (hend : M % 5 = 0 ∨ M % 5 = 4 ∧ p ≠ coord 2 (M / 5))
    (hdecided : ∃ i : Fin script.size, (Event.upcall p (run b script i)).isSome ∧
      Seen (run b script) i fun e => e.invoker = some p) :
    ¬ Enabled (run b script) (failures b) (suspects b) t e := fun h => by
  rcases ready_run M ht he h hM with ⟨ho, -⟩ | ⟨r, h⟩ | ⟨r, h, -⟩ | ⟨r, h⟩ | ⟨r, h, hr⟩
  · obtain ⟨i, hi, hs⟩ := hdecided
    exact ho.2 ⟨i, by omega⟩ hi hs
  · omega
  · omega
  · omega
  · obtain rfl : r = M / 5 := by omega
    exact (hend.resolve_left (by omega)).2 hr

-- A run is weakly fair if after its script no correct process has an enabled instruction.
private theorem fair {b : Bool} {script : Array E}
    (a : ArticleRun (run b script) (failures b) detector (suspects b))
    (quiet : ∀ p, dead b p = false → ∀ t ≥ script.size, ∀ e ∈ Event.instructions p,
      ¬ Enabled (run b script) (failures b) (suspects b) t e) :
    ∃ (logs : ℕ → List E)
      (execution : (lts (failures b) (suspects b)).OmegaExecution ⟨logs⟩ ⟨run b script⟩),
      logs 0 = [] ∧ ∀ p ∈ (failures b).correct, execution.WeaklyFair (Event.instructions p) := by
  obtain ⟨logs, init, execution⟩ := a.execution
  refine ⟨logs, execution, init, fun p hp ⟨start, h⟩ => ?_⟩
  obtain ⟨e, he, hen⟩ := (actionClassEnabled_iff init execution _ _).mp
    (h (max start script.size) (le_max_left _ _))
  exact (quiet p (correct_iff.mp hp) _ (le_max_right _ _) e he hen).elim

/-! ### The three runs -/

set_option maxRecDepth 12000 in
private theorem crash_article :
    ArticleRun (run true crash) (failures true) detector (suspects true) :=
  article (by unfold ProgramPrefix; decide) (by decide) (by decide)

set_option maxRecDepth 12000 in
private theorem lost_article :
    ArticleRun (run false lost) (failures false) detector (suspects false) :=
  article (by unfold ProgramPrefix; decide) (by decide) (by decide)

private theorem polls_article :
    ArticleRun (run false polls) (failures false) detector (suspects false) :=
  article (by unfold ProgramPrefix; decide) (by decide) (by decide)

set_option maxRecDepth 12000 in
private theorem crash_fair : FairRun (run true crash) (failures true) detector (suspects true) where
  toArticleRun := crash_article
  progress := fair crash_article fun p hp t ht e he => by
    match p with
    | 0 => exact quiet 14 ht he (by decide) (by decide) (by decide)
    | 1 => exact absurd hp (by decide)
    | 2 => exact quiet 15 ht he (by decide) (by decide) (by decide)
  handler p _ t r v h := by
    have := (by decide : ∀ i : Fin crash.size, ∀ p, (Event.upcall p (run true crash i)).isSome →
      Seen (run true crash) i fun e => e.invoker = some p) ⟨t, lt_of_deliver h⟩ p
    exact this (by simp [h, Event.upcall])

example : ∃ t v, Decides (run true crash) 0 t v :=
  crash_fair.terminates (correct_iff.mpr (by decide))

-- The clause `progress` is needed: every other clause holds, and process 0 never decides.
example : ArticleRun (run false polls) (failures false) detector (suspects false) ∧
    (∀ p ∈ (failures false).correct, ∀ t r v, run false polls t = .deliver p r v →
      Seen (run false polls) t fun e => e.invoker = some p) ∧
    0 ∈ (failures false).correct ∧ ∀ t v, ¬ Decides (run false polls) 0 t v := by
  have silent (t : ℕ) (p : Proc 2) (r : ℕ) (v : Bool) : run false polls t ≠ .deliver p r v :=
    fun h => by
      have := (by decide : ∀ i : Fin polls.size, ∀ p, ¬ (Event.upcall p (run false polls i)).isSome)
        ⟨t, lt_of_deliver h⟩ p
      exact this (by simp [h, Event.upcall])
  exact ⟨polls_article, fun p _ t r v h => absurd h (silent t p r v), correct_iff.mpr (by decide),
    fun t v ⟨⟨r, h⟩, _⟩ => silent t 0 r v h⟩

private theorem seen_of_latest {A : Type} {ev : ℕ → E} {f : E → Option A} {t : ℕ}
    (h : (latest ev f t).isSome) : Seen ev t fun e => (f e).isSome := by
  induction t with
  | zero => cases h
  | succ k ih =>
    cases hk : f (ev k) with
    | some a => exact ⟨⟨k, k.lt_succ_self⟩, by simp [hk]⟩
    | none =>
      obtain ⟨i, hi⟩ := ih (by simpa [latest, hk] using h)
      exact ⟨⟨i, by omega⟩, hi⟩

-- Process 2 coordinates round 2, and its own estimate is the only one that ever arrives.
set_option maxRecDepth 12000 in
private theorem lost_blocked (t : ℕ) : ¬ Ready (run false lost) 2 t 12 := by
  have early {f : E → Prop} (hw : ∀ q, ¬ f (.wait q)) (h : Seen (run false lost) t f) :
      ∃ i : Fin lost.size, f (run false lost i) := by
    obtain ⟨i, hi⟩ := h
    by_cases h : i < lost.size
    · exact ⟨⟨i, h⟩, hi⟩
    · rw [run_tail (by omega)] at hi
      exact absurd hi (hw _)
  rintro (⟨-, h⟩ | ⟨r, h⟩ | ⟨r, h, hr⟩ | ⟨r, h⟩ | ⟨r, h, -⟩)
  · omega
  · omega
  · obtain rfl : r = 2 := by omega
    rcases hr (by decide) with hQ | hall
    · have hsub : reporters (run false lost) t 2 ⊆ {2} := fun q hq => by
        have := early (by simp [Event.incoming]) (seen_of_latest (Finset.mem_filter.mp hq).2)
        clear hq
        revert q
        decide
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    · have := early (by simp [Event.route]) (hall 0)
      revert this
      decide
  · omega
  · omega

-- The clause `handler` is needed: every other clause holds, and process 2 never decides.
set_option maxRecDepth 12000 in
example : ArticleRun (run false lost) (failures false) detector (suspects false) ∧
    (∃ (logs : ℕ → List E)
      (execution : (lts (failures false) (suspects false)).OmegaExecution ⟨logs⟩ ⟨run false lost⟩),
      logs 0 = [] ∧ ∀ p ∈ (failures false).correct, execution.WeaklyFair (Event.instructions p)) ∧
    2 ∈ (failures false).correct ∧ ∀ t v, ¬ Decides (run false lost) 2 t v := by
  refine ⟨lost_article, fair lost_article fun p _ t ht e he => ?_, correct_iff.mpr (by decide),
    fun t v ⟨⟨r, h⟩, ho⟩ => ?_⟩
  · match p with
    | 0 => exact quiet 9 ht he (by decide) (by decide) (by decide)
    | 1 => exact quiet 10 ht he (by decide) (by decide) (by decide)
    | 2 => exact fun h => lost_blocked t (ready_run 12 ht he h (by decide))
  · have := (by decide : ∀ i : Fin lost.size, (Event.upcall 2 (run false lost i)).isSome →
      ¬ OpenGuard (run false lost) 2 i) ⟨t, lt_of_deliver h⟩
    exact this (by simp [h, Event.upcall]) ho

end Cslib.Distributed.RotatingCoordinator.TerminationTests
