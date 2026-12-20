/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.Equivalence
import CSLibExt.Security.InformationFlow.AttackerKnowledge

/-! Regression tests for low-event runs and the knowledge sets computed from them. -/

namespace Cslib.Security.InformationFlow.Tests

open ObservationConfig

private def policy (x : Nat) : Bool := x != 0

private def store (low high : Nat) : Nat → Nat := fun x => if x = 0 then low else high

private def publicValue (value : Nat) : {x : Nat // policy x = false} → Nat := fun _ => value

private theorem lowProjection_eq (s : Nat → Nat) :
    (fun x : {x : Nat // policy x = false} => s x.val) = publicValue (s 0) := by
  funext x
  have hx : x.val = 0 := by simpa [policy] using x.property
  simp [publicValue, hx]

private theorem lowEquiv_store (s t : Nat → Nat) : LowEquiv policy false s t ↔ s 0 = t 0 := by
  change LowEquiv policy (⊥ : Bool) s t ↔ _
  rw [lowEquiv_bot_iff]
  constructor
  · exact fun h => h 0 (by decide)
  · intro h x hx
    have hx' : x = 0 := by simpa [policy] using hx
    simpa [hx'] using h

private theorem step_terminate (s : Nat → Nat) :
    (observationLTS policy).Tr (.running .skip s) (some .terminate) (.terminated s) :=
  tr_terminated_iff.mpr ⟨rfl, rfl, rfl⟩

/-! ### Single steps and traces -/

-- A marked high write really changes the high store, but has no visible event.
private theorem high_write_step (s : Nat → Nat) : (observationLTS policy).Tr
    (.running (c := .assign 1 (.const 7)) (.assign true) s) none
    (.running .skip (Function.update s 1 7)) := by
  simpa only [IMP.AExp.eval_const, show policy 1 = true by decide, Bool.true_eq_false, ite_false]
    using tr_assign policy s 1 (.const 7) true

-- Check the complete trace directly rather than deriving existence from the singleton theorem.
private theorem high_write_complete (s : Nat → Nat) :
    Emits policy (.running (.assign (x := 1) (e := .const 7) true) s) [.terminate]
      (.terminated (Function.update s 1 7)) := by
  refine emits_iff.mpr ⟨[none, some .terminate], ?_, rfl⟩
  exact LTS.MTr.stepL (high_write_step _) (LTS.MTr.single _ (step_terminate _))

example : [.terminate] ∈ traceLanguage policy (.assign (x := 1) (e := .const 7) true) (store 4 0) :=
  mem_traceLanguage_iff.mpr ⟨store 4 9, _, (lowEquiv_store _ _).mpr rfl, high_write_complete _⟩

-- Invert an arbitrary complete run: the first step must be the silent write, and the
-- remaining run starts at `skip`, so its only event is termination.
example (trace : List (LowEvent policy))
    (h : trace ∈ traceLanguage policy (.assign (x := 1) (e := .const 7) true) (store 4 0)) :
    trace = [.terminate] := by
  obtain ⟨_, _, _, hcomplete⟩ := mem_traceLanguage_iff.mp h
  obtain ⟨_, hrun, rfl⟩ := emits_iff.mp hcomplete
  cases hrun with
  | stepL hstep hrest =>
    rename_i event q rest
    cases q with
    | terminated _ => cases (tr_terminated_iff.mp hstep).1
    | running _ _ =>
      obtain ⟨_, hmarked⟩ := tr_running_iff.mp hstep
      cases hmarked
      have htail := (emits_skip_terminated_iff.mp (emits_iff.mpr ⟨rest, hrest, rfl⟩)).1
      rw [ite_eq_right (show policy 1 ≠ false by decide)]
      exact htail

example : store 4 9 ∈ initialKnowledge policy (.assign (x := 1) (e := .const 7) true) (store 4 0) :=
  mem_initialKnowledge_iff.mpr ⟨(lowEquiv_store _ _).mpr rfl, _, _, high_write_complete _⟩

-- Check both directions using membership and the explicit two-step run, not the theorem
-- for initial knowledge of a high assignment.
example (s : Nat → Nat) :
    s ∈ initialKnowledge policy (.assign (x := 1) (e := .const 7) true) (store 4 0) ↔
      LowEquiv policy false s (store 4 0) := by
  rw [mem_initialKnowledge_iff]
  exact ⟨And.left, fun hlow => ⟨hlow, _, [.terminate], high_write_complete s⟩⟩

example : store 5 9 ∉ initialKnowledge policy (.assign (x := 1) (e := .const 7) true) (store 4 0) := by
  intro h
  exact (by decide : (5 : Nat) ≠ 4) ((lowEquiv_store _ _).mp (mem_initialKnowledge_iff.mp h).1)

-- Client checks of the characterization lemmas.
example : traceLanguage policy (.assign (x := 1) (e := .const 7) true) (store 4 0) =
    {([.terminate] : List (LowEvent policy))} :=
  traceLanguage_assign_high policy (by decide : policy 1 = true) (.const 7) true (store 4 0)

example (s : Nat → Nat) :
    s ∈ initialKnowledge policy (.assign (x := 1) (e := .const 7) true) (store 4 0) ↔ s 0 = 4 :=
  (mem_initialKnowledge_assign_high_iff policy (by decide : policy 1 = true) (.const 7) true
    (store 4 0) s).trans (lowEquiv_store s (store 4 0))

-- The low assignment writes the existing value and still emits the low projection.
private theorem same_write_step (s : Nat → Nat) : (observationLTS policy).Tr
    (.running (c := .assign 0 (.var 0)) (.assign false) s) (some (.write (publicValue (s 0))))
    (.running .skip (Function.update s 0 (s 0))) := by
  have hevent : (fun x : {x : Nat // policy x = false} =>
      Function.update s 0 (s 0) x.val) = publicValue (s 0) := by
    rw [lowProjection_eq]
    simp
  simpa only [IMP.AExp.eval_var, show policy 0 = false by decide, ite_true, Bool.false_eq_true,
    ite_false, hevent] using tr_assign policy s 0 (.var 0) false

example : Emits policy (.running (c := .assign 0 (.var 0)) (.assign false) (store 4 7))
    [.write (publicValue 4)] (.running .skip (Function.update (store 4 7) 0 4)) :=
  emits_iff.mpr ⟨[some (.write (publicValue 4))], LTS.MTr.single _ (same_write_step _), rfl⟩

-- Writing just location 0 emits a snapshot with both the new value 6 and the unchanged value 9.
private def twoPublic (x : Nat) : Bool := decide (2 ≤ x)
private def twoStore (x : Nat) : Nat := if x = 0 then 4 else 9

example : ∃ snapshot : {x : Nat // twoPublic x = false} → Nat,
    (observationLTS twoPublic).Tr (.running (c := .assign 0 (.const 6)) (.assign false) twoStore)
      (some (.write snapshot)) (.running .skip (Function.update twoStore 0 6)) ∧
    snapshot ⟨0, by decide⟩ = 6 ∧ snapshot ⟨1, by decide⟩ = 9 := by
  let expected (x : {x : Nat // twoPublic x = false}) : Nat := if x.val = 0 then 6 else 9
  refine ⟨expected, ?_, rfl, rfl⟩
  have hevent : (fun x : {x : Nat // twoPublic x = false} =>
      Function.update twoStore 0 6 x.val) = expected := by
    funext x
    by_cases hx : x.val = 0
    · simp [hx, expected]
    · simp [hx, expected, twoStore]
  simpa only [IMP.AExp.eval_const, show twoPublic 0 = false by decide, ite_true,
    Bool.false_eq_true, ite_false, hevent] using tr_assign twoPublic twoStore 0 (.const 6) false

-- The write uses the new low value, and the mark produces `.release` rather than `.write`.
example : (observationLTS policy).Tr
    (.running (c := .assign 0 (.var 1)) (.assign true) (store 4 7))
    (some (.release (publicValue 7))) (.running .skip (Function.update (store 4 7) 0 7)) := by
  simpa only [IMP.AExp.eval_var, show store 4 7 1 = 7 by decide,
    show policy 0 = false by decide, ite_true, lowProjection_eq, Function.update_self]
    using tr_assign policy (store 4 7) 0 (.var 1) true

-- `skip; skip` first steps silently and emits termination only on the next step.
example (s : Nat → Nat) :
    Emits policy (.running (.seq .skip .skip) s) [.terminate] (.terminated s) := by
  refine emits_iff.mpr ⟨[none, some .terminate], ?_, rfl⟩
  refine LTS.MTr.stepL (s2 := .running .skip s) ?_ ?_
  · exact tr_running_iff.mpr ⟨.seqSkip _ _, .seqSkip _ _⟩
  · exact LTS.MTr.single _ (step_terminate s)

example (s t : Nat → Nat) (label : Option (LowEvent policy)) :
    ¬ (observationLTS policy).Tr (.running (.seq .skip .skip) s) label (.terminated t) := by
  intro h
  cases (tr_terminated_iff.mp h).1

example (s : Nat → Nat) (q : ObservationConfig) (event : LowEvent policy)
    (more : List (LowEvent policy)) : ¬ Emits policy (.terminated s) (event :: more) q := by
  intro h
  obtain ⟨_, hrun, htrace⟩ := emits_iff.mp h
  cases hrun with
  | refl => cases htrace
  | stepL hstep _ => exact terminated_isTerminal policy s _ _ hstep

-- The empty observation is a prefix, but not itself a complete trace of `skip`.
example (s : Nat → Nat) : ([] : List (LowEvent policy)) ∉ traceLanguage policy .skip s := by
  intro h
  obtain ⟨_, _, _, hrun⟩ := mem_traceLanguage_iff.mp h
  cases (emits_skip_terminated_iff.mp hrun).1

example (s : Nat → Nat) : ¬ AdmissibleObservation policy .skip s [.write (publicValue 0)] := by
  intro h
  obtain ⟨_, hcomplete, ⟨_, hp⟩⟩ := admissibleObservation_iff.mp h
  obtain ⟨_, _, _, hrun⟩ := mem_traceLanguage_iff.mp hcomplete
  rw [(emits_skip_terminated_iff.mp hrun).1] at hp
  cases hp

/-! ### Attacker knowledge with a silent divergent branch -/

-- Both cases make the same low write. Only a zero secret selects the terminating branch.
private def loop : IMP.Cmd := .while (.truth true) .skip
private def branch : IMP.Cmd := .ite (.eq (.var 1) (.const 0)) .skip loop
private def branchMarks : CommandMarks branch := .ite .skip (.while .skip)
private def program : IMP.Cmd := .seq (.assign 0 (.var 0)) branch
private def programMarks : CommandMarks program := .seq (.assign false) branchMarks

private def updated (s : Nat → Nat) : Nat → Nat := Function.update s 0 (s 0)

-- The loop really can cycle silently; it is not a stuck configuration.
example (s : Nat → Nat) : (observationLTS policy).MTr
    (.running (c := loop) (.while .skip) s) [none, none, none]
    (.running (c := loop) (.while .skip) s) := by
  refine LTS.MTr.stepL (s2 :=
    .running (c := .ite (.truth true) (.seq .skip loop) .skip)
      (.ite (.seq .skip (.while .skip)) .skip) s) ?_ ?_
  · exact tr_running_iff.mpr ⟨.whileStep _ _ _, .whileStep _ _ _⟩
  · refine LTS.MTr.stepL (s2 := .running (.seq .skip (.while (b := .truth true) .skip)) s) ?_ ?_
    · have hb := IMP.BExp.eval_truth true s
      exact tr_running_iff.mpr ⟨.iteTrue hb, .iteTrue hb _ _⟩
    · exact LTS.MTr.single _ (tr_running_iff.mpr ⟨.seqSkip _ _, .seqSkip _ _⟩)

private theorem write_prefix (s : Nat → Nat) : (observationLTS policy).MTr
    (.running programMarks s) [some (.write (publicValue (s 0))), none]
    (.running branchMarks (updated s)) := by
  obtain ⟨h, hm⟩ := tr_running_iff.mp (same_write_step s)
  refine LTS.MTr.stepL (s2 := .running (.seq .skip branchMarks) (updated s)) ?_ ?_
  · exact tr_running_iff.mpr ⟨.seqStep h, .seqStep hm branchMarks⟩
  · exact LTS.MTr.single _ (tr_running_iff.mpr ⟨.seqSkip _ _, .seqSkip _ _⟩)

private theorem finishes (s : Nat → Nat) (hs : s 1 = 0) :
    Emits policy (.running programMarks s) [.write (publicValue (s 0)), .terminate]
      (.terminated (updated s)) := by
  have hb : (IMP.BExp.eq (.var 1) (.const 0)).eval (updated s) = true := by
    simpa only [IMP.BExp.eval_eq_eq_true, IMP.AExp.eval_var, IMP.AExp.eval_const, updated,
      Function.update_of_ne (by decide : (1 : Nat) ≠ 0)] using hs
  refine emits_iff.mpr ⟨[some (.write (publicValue (s 0))), none, none, some .terminate], ?_, rfl⟩
  refine (write_prefix s).comp _ ?_
  refine LTS.MTr.stepL (s2 := .running .skip (updated s)) ?_ ?_
  · exact tr_running_iff.mpr ⟨.iteTrue hb, .iteTrue hb .skip (.while .skip)⟩
  · exact LTS.MTr.single _ (step_terminate (updated s))

-- Forget the release marks to check nontermination against the unlabelled IMP semantics.
private def erase : ObservationConfig → IMP.Cmd × (Nat → Nat)
  | .running (c := c) _ s => (c, s)
  | .terminated s => (.skip, s)

private theorem bigStep_of_tr {q q' : ObservationConfig} {label : Option (LowEvent policy)}
    (h : (observationLTS policy).Tr q label q') {t : Nat → Nat}
    (ht : IMP.BigStep (erase q').1 (erase q').2 t) : IMP.BigStep (erase q).1 (erase q).2 t := by
  cases q with
  | terminated s => exact (terminated_isTerminal policy s _ _ h).elim
  | running m s =>
    cases q' with
    | running n u =>
      obtain ⟨hs, _⟩ := tr_running_iff.mp h
      exact IMP.BigStep.of_step hs ht
    | terminated u =>
      obtain ⟨hc, _, rfl⟩ := tr_terminated_iff.mp h
      simpa only [erase, hc] using ht

private theorem bigStep_of_mTr {q q' : ObservationConfig} {labels : List (Option (LowEvent policy))}
    (h : (observationLTS policy).MTr q labels q') {t : Nat → Nat}
    (ht : IMP.BigStep (erase q').1 (erase q').2 t) : IMP.BigStep (erase q).1 (erase q).2 t := by
  induction h with
  | refl => exact ht
  | stepL hstep _ ih => exact bigStep_of_tr hstep (ih ht)

private theorem loop_not_bigStep {c : IMP.Cmd} {s t : Nat → Nat} (h : IMP.BigStep c s t)
    (hc : c = loop) : False := by
  induction h with
  | whileFalse hb => cases hc; simp only [IMP.BExp.eval_truth, Bool.true_eq_false] at hb
  | whileTrue _ _ _ _ ih => exact ih hc
  | skip | assign | seq | iteTrue | iteFalse => cases hc

private theorem does_not_finish (s : Nat → Nat) (hs : s 1 ≠ 0) (trace : List (LowEvent policy))
    (t : Nat → Nat) : ¬ Emits policy (.running programMarks s) trace (.terminated t) := by
  intro h
  obtain ⟨_, hrun, _⟩ := emits_iff.mp h
  have hbig : IMP.BigStep program s t := bigStep_of_mTr hrun (.skip _)
  obtain ⟨m, hm, hbranch⟩ := IMP.BigStep.seq_iff.mp hbig
  have hupdate : m = updated s := by
    simpa only [updated, IMP.AExp.eval_var] using IMP.BigStep.assign_iff.mp hm
  subst m
  rcases IMP.BigStep.ite_iff.mp hbranch with ⟨hg, _⟩ | ⟨_, hloop⟩
  · exact hs (by
      simpa only [IMP.BExp.eval_eq_eq_true, IMP.AExp.eval_var, IMP.AExp.eval_const, updated,
        Function.update_of_ne (by decide : (1 : Nat) ≠ 0)] using hg)
  · exact loop_not_bigStep hloop rfl

-- The complete trace belongs to the language, and its proper and full prefixes are admissible.
private def low₀ := store 0 0

private theorem complete_trace : [.write (publicValue 0), .terminate] ∈
    traceLanguage policy programMarks low₀ :=
  mem_traceLanguage_iff.mpr ⟨low₀, updated low₀, LowEquiv.refl _ _ _, finishes low₀ rfl⟩

example : [.write (publicValue 0), .terminate] ∈ traceLanguage policy programMarks low₀ :=
  complete_trace

example : AdmissibleObservation policy programMarks low₀ [] ∧
    AdmissibleObservation policy programMarks low₀ [.write (publicValue 0)] ∧
    AdmissibleObservation policy programMarks low₀ [.write (publicValue 0), .terminate] :=
  ⟨admissibleObservation_iff.mpr ⟨_, complete_trace, ⟨_, rfl⟩⟩,
    admissibleObservation_iff.mpr ⟨_, complete_trace, ⟨[.terminate], rfl⟩⟩,
    admissibleObservation_iff.mpr ⟨_, complete_trace, ⟨[], rfl⟩⟩⟩

-- At the empty observation, every input with public value zero is a raw candidate.
example (s : Nat → Nat) : s ∈ attackerKnowledge policy programMarks low₀ [] ↔ s 0 = 0 := by
  rw [mem_attackerKnowledge_iff]
  constructor
  · exact fun h => (lowEquiv_store s low₀).mp h.1
  · intro hs
    exact ⟨(lowEquiv_store s low₀).mpr hs, _, emits_iff.mpr ⟨[], .refl, rfl⟩⟩

-- Independently check exact initial knowledge: the public value and the secret must both be zero.
private theorem initial_membership (s : Nat → Nat) :
    s ∈ initialKnowledge policy programMarks low₀ ↔ s 0 = 0 ∧ s 1 = 0 := by
  rw [mem_initialKnowledge_iff]
  constructor
  · rintro ⟨hLow, t, trace, h⟩
    exact ⟨(lowEquiv_store s low₀).mp hLow, by_contra fun hs => does_not_finish s hs trace t h⟩
  · rintro ⟨hLow, hs⟩
    exact ⟨(lowEquiv_store s low₀).mpr hLow, _, _, finishes s hs⟩

example (s : Nat → Nat) : s ∈ terminationInsensitiveKnowledge policy programMarks low₀ [] ↔
    s 0 = 0 ∧ s 1 = 0 := by
  rw [mem_terminationInsensitiveKnowledge_iff]
  constructor
  · exact fun h => (initial_membership s).mp h.2
  · intro hs
    exact ⟨mem_attackerKnowledge_iff.mpr
      ⟨(lowEquiv_store s low₀).mpr hs.1, _, emits_iff.mpr ⟨[], .refl, rfl⟩⟩,
      (initial_membership s).mpr hs⟩

-- A divergent input can generate a nonempty admissible observation and still be excluded
-- by termination-insensitive knowledge, at both the empty and nonempty observations.
example : store 0 1 ∈ attackerKnowledge policy programMarks low₀ [.write (publicValue 0)] ∧
    store 0 1 ∉ terminationInsensitiveKnowledge policy programMarks low₀ [] ∧
    store 0 1 ∉ terminationInsensitiveKnowledge policy programMarks low₀ [.write (publicValue 0)] := by
  refine ⟨mem_attackerKnowledge_iff.mpr
    ⟨(lowEquiv_store _ _).mpr rfl, _, emits_iff.mpr ⟨_, write_prefix (store 0 1), rfl⟩⟩, ?_, ?_⟩
  all_goals
    rw [mem_terminationInsensitiveKnowledge_iff, initial_membership]
    exact fun h => (by decide : (1 : Nat) ≠ 0) h.2.2

-- A client simplifies the knowledge set before using it in another set expression.
example : terminationInsensitiveKnowledge policy programMarks low₀ [] ∪ {store 0 1} =
    initialKnowledge policy programMarks low₀ ∪ {store 0 1} := by
  rw [terminationInsensitiveKnowledge_nil]

end Cslib.Security.InformationFlow.Tests
