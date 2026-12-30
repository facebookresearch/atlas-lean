/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.CSPStableFailures

/-! Tests for the CSP stable failures model. -/

namespace Cslib.LTS

variable {Event State : Type*} (P : CSPStableFailures Event)

/- The representation takes the raw traces and failures, and its traces agree with the
traces model. -/
example (lts : LTS State (Option (Option Event))) (p : State) :
    (lts.cspStableFailures p).traces = (lts.cspObservations p).1.1 ∧
    (lts.cspStableFailures p).failures = (lts.cspObservations p).1.2 ∧
    (lts.cspStableFailures p).traces = (OrderDual.ofDual (lts.cspTracesModel p)).val :=
  ⟨rfl, rfl, rfl⟩

/- Refining stable failures refines traces. -/
example (lts : LTS State (Option (Option Event))) (p q : State)
    (h : lts.cspStableFailures p ≤ lts.cspStableFailures q) :
    lts.cspTracesModel p ≤ lts.cspTracesModel q :=
  (CSPStableFailures.le_iff.mp h).1

/- Nothing is recorded after termination, in traces or in failures. -/
example (a : Event) (X : Set (Option Event)) : ([none, some a], X) ∉ P.failures := by
  intro h
  obtain ⟨u, hu | hu⟩ := P.admissible (P.t2 h) <;> cases u <;> simp at hu

/- Every event that cannot come next can be refused, all of them at once. -/
example {s : List (Option Event)} {X : Set (Option Event)} (h : (s, X) ∈ P.failures) :
    (s, X ∪ {a | s ++ [a] ∉ P.traces}) ∈ P.failures :=
  P.f3 h fun _ ha => ha

/- Termination permits the joint refusal of all ordinary events, even on an infinite alphabet. -/
example {s : List (Option Event)} (X : Set (Option Event)) (hx : none ∉ X)
    (h : s ++ [none] ∈ P.traces) : (s, X) ∈ P.failures := by
  apply P.f2 (P.f4 h)
  rintro (_ | a) ha
  · exact (hx ha).elim
  · exact ⟨a, rfl⟩

/- Deadlock has no transition and `spin` only a silent loop; `skip` can only terminate. -/
private def deadlock : LTS Unit (Option (Option Bool)) where
  Tr _ _ _ := False

private def spin : LTS Unit (Option (Option Bool)) where
  Tr _ a _ := a = none

private def skip : LTS Bool (Option (Option Bool)) where
  Tr p a q := p = false ∧ a = some none ∧ q = true

/- An immediately divergent process has the empty trace but no failure at all, so traces cannot
be recovered from failures in this model. -/
private theorem spin_failures : (spin.cspStableFailures ()).failures = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ⟨s, X⟩ h => ?_
  obtain ⟨⟨u, hs⟩, _, hr, hq⟩ := mem_csp_failures_iff.mp h
  have hs : s = [] := by
    cases s with
    | nil => rfl
    | cons a s =>
      obtain _ | ⟨_ | ⟨_, hstep, _⟩, _⟩ := hr
      simp [spin] at hstep
  subst hs
  rcases hq with hlast | ⟨hstable, _⟩ | ⟨⟨_, htick⟩, _⟩
  · cases hlast
  · exact hstable ⟨(), rfl⟩
  · simp [spin] at htick

example : [] ∈ (spin.cspStableFailures ()).traces :=
  mem_csp_traces_iff.mpr ⟨⟨[], .inl rfl⟩, (), SMTr.refl _ _⟩

private theorem deadlock_refuses : ([], Set.univ) ∈ (deadlock.cspStableFailures ()).failures :=
  mem_csp_failures_iff.mpr ⟨⟨[], .inl rfl⟩, (), SMTr.refl _ _,
    .inr (.inl ⟨fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h, fun _ _ ⟨_, h⟩ => h⟩)⟩

/- Divergence strictly refines deadlock: this model does not penalise divergence. -/
example : deadlock.cspStableFailures () < spin.cspStableFailures () := by
  refine lt_of_le_not_ge (CSPStableFailures.le_iff.mpr ⟨?_, ?_⟩) fun h => ?_
  · intro s h
    obtain ⟨hs, _, hr⟩ := mem_csp_traces_iff.mp h
    cases s with
    | nil => exact (deadlock.cspStableFailures ()).t2 deadlock_refuses
    | cons a s =>
      obtain _ | ⟨_ | ⟨_, hstep, _⟩, _⟩ := hr
      simp [spin] at hstep
  · rw [spin_failures]
    exact Set.empty_subset _
  · have := (CSPStableFailures.le_iff.mp h).2 deadlock_refuses
    rw [spin_failures] at this
    exact this

private theorem skip_terminates : [] ++ [none] ∈ (skip.cspStableFailures false).traces :=
  mem_csp_traces_iff.mpr ⟨⟨[], .inr rfl⟩, true, .fromMTr (.single _ ⟨rfl, rfl, rfl⟩)⟩

/- Successful termination is refusable only after it has happened. -/
example : ([none], Set.univ) ∈ (skip.cspStableFailures false).failures :=
  (skip.cspStableFailures false).t3 skip_terminates

example : ([], {some true, some false}) ∈ (skip.cspStableFailures false).failures :=
  (skip.cspStableFailures false).f2 ((skip.cspStableFailures false).f4 skip_terminates)
    (by simp [Set.insert_subset_iff])

example : ([], {none}) ∉ (skip.cspStableFailures false).failures := by
  intro h
  obtain ⟨_, q, hr, hlast | ⟨_, htick, _⟩ | ⟨_, hX⟩⟩ := mem_csp_failures_iff.mp h
  · cases hlast
  · have hq : q = false := by
      induction sMTr_τSTr_iff.mpr hr with
      | refl => rfl
      | tail _ hstep _ =>
        have := hstep.2.1
        cases this
    exact htick ⟨true, hq, rfl, rfl⟩
  · exact hX rfl

end Cslib.LTS
