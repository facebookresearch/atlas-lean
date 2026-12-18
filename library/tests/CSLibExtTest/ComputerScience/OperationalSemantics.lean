/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.OperationalSemantics

/-!
# Tests for the deterministic behaviour trichotomy

A four-configuration operational semantics exercises all three behaviours distinguished by
`Cslib.LTS.deterministic_behavior_trichotomy`: `run` reduces in one step to the final
configuration `done`, `halt` is stuck (terminal but not final), and `loop` diverges along a
self-loop. Each example applies the trichotomy to one start configuration and rules out the
other two cases.
-/

namespace CSLibExtTest.ComputerScience.OperationalSemantics

open Cslib.Languages.OperationalSemantics

/-- Four configurations: one that evaluates, one final, one stuck, one diverging. -/
private inductive TinyConfig where
  | run : TinyConfig
  | done : TinyConfig
  | halt : TinyConfig
  | loop : TinyConfig
  deriving DecidableEq

/-- Transitions: `run` steps to `done`, and `loop` steps to itself. -/
private def tinyTr (x : TinyConfig) (_ : Unit) (y : TinyConfig) : Prop :=
  (x = .run ∧ y = .done) ∨ (x = .loop ∧ y = .loop)

/-- Only `done` is final. -/
private def tinyFinal (c : TinyConfig) : Prop := c = .done

/-- Final configurations have no outgoing transitions. -/
private theorem tiny_final_no_tr {c : TinyConfig} (hc : tinyFinal c) (μ : Unit)
    (s' : TinyConfig) : ¬ tinyTr c μ s' := by
  simp only [tinyFinal] at hc
  subst hc
  simp only [tinyTr]
  rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> simp at h1

/-- The tiny operational semantics over `TinyConfig` with unit labels. -/
private def tinyOpSem : OpSem TinyConfig Unit where
  lts := { Tr := tinyTr }
  Final := tinyFinal
  final_terminal := by
    intro c hc μ s' h
    exact tiny_final_no_tr hc μ s' h

/-- Unfolded form of the tiny transition relation. -/
private theorem tinyTr_iff {x : TinyConfig} {u : Unit} {y : TinyConfig} :
    tinyOpSem.lts.Tr x u y ↔ (x = .run ∧ y = .done) ∨ (x = .loop ∧ y = .loop) := by
  change tinyTr x u y ↔ _
  simp only [tinyTr]

/-- Unfolded form of tiny finality. -/
private theorem tinyFinal_iff {c : TinyConfig} : tinyOpSem.Final c ↔ c = .done := by
  change tinyFinal c ↔ _
  simp only [tinyFinal]

/-- Unfolded form of tiny unlabelled steps. -/
private theorem tinyStep_iff {x y : TinyConfig} :
    tinyOpSem.Step x y ↔ (x = .run ∧ y = .done) ∨ (x = .loop ∧ y = .loop) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h
    exact tinyTr_iff.mp hu
  · intro h
    exact ⟨(), tinyTr_iff.mpr h⟩

/-- The tiny semantics is deterministic. -/
private theorem tiny_deterministic : tinyOpSem.Deterministic := by
  intro x y z hy hz
  rw [tinyStep_iff] at hy hz
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hz with ⟨-, rfl⟩ | ⟨hx, -⟩
    · rfl
    · simp at hx
  · rcases hz with ⟨hx, -⟩ | ⟨-, rfl⟩
    · simp at hx
    · rfl

/-- `done` is final. -/
private theorem tiny_final_done : tinyOpSem.Final .done := tinyFinal_iff.mpr rfl

/-- `halt` is not final. -/
private theorem tiny_not_final_halt : ¬ tinyOpSem.Final .halt := by
  intro h
  rw [tinyFinal_iff] at h
  simp at h

/-- Nothing is reachable from `halt` except itself. -/
private theorem tiny_steps_halt {r : TinyConfig} (h : tinyOpSem.Steps .halt r) :
    r = .halt := by
  rw [tinyOpSem.steps_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    rw [tinyStep_iff] at hstep
    rcases hstep with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1

/-- Nothing is reachable from `loop` except itself. -/
private theorem tiny_steps_loop {r : TinyConfig} (h : tinyOpSem.Steps .loop r) :
    r = .loop := by
  rw [tinyOpSem.steps_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    rw [tinyStep_iff] at hstep
    rcases hstep with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp at h1
    · exact h2

/-- From `run`, only `run` and `done` are reachable. -/
private theorem tiny_steps_run {r : TinyConfig} (h : tinyOpSem.Steps .run r) :
    r = .run ∨ r = .done := by
  rw [tinyOpSem.steps_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | rfl
    · rw [tinyStep_iff] at hstep
      rcases hstep with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Or.inr h2
      · simp at h1
    · rw [tinyStep_iff] at hstep
      rcases hstep with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1

/-- `run` evaluates to the final configuration `done`. -/
example : ∃! r, tinyOpSem.Steps .run r ∧ tinyOpSem.Final r := by
  obtain ⟨h123, -, -, -⟩ :=
    Cslib.LTS.deterministic_behavior_trichotomy tinyOpSem tiny_deterministic .run
  rcases h123 with heval | hstuck | hdiv
  · exact heval
  · exfalso
    obtain ⟨r, hr, hstuckr⟩ := hstuck
    rcases tiny_steps_run hr with rfl | rfl
    · exact (tinyOpSem.stuck_iff.mp hstuckr).2 () .done
        (tinyTr_iff.mpr (Or.inl ⟨rfl, rfl⟩))
    · exact (tinyOpSem.stuck_iff.mp hstuckr).1 tiny_final_done
  · exfalso
    obtain ⟨f, h0, hs⟩ := tinyOpSem.diverges_iff.mp hdiv
    have hs0 : tinyOpSem.Step .run (f 1) := by
      rw [← h0]
      exact hs 0
    rw [tinyStep_iff] at hs0
    rcases hs0 with ⟨-, h1⟩ | ⟨hx, -⟩
    · have hs1 : tinyOpSem.Step .done (f 2) := by
        rw [← h1]
        exact hs 1
      rw [tinyStep_iff] at hs1
      rcases hs1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> simp at h2
    · simp at hx

/-- `halt` reaches the stuck configuration `halt`. -/
example : ∃ r, tinyOpSem.Steps .halt r ∧ tinyOpSem.Stuck r := by
  obtain ⟨h123, -, -, -⟩ :=
    Cslib.LTS.deterministic_behavior_trichotomy tinyOpSem tiny_deterministic .halt
  rcases h123 with heval | hstuck | hdiv
  · exfalso
    obtain ⟨r, hr, -⟩ := heval
    have hr' : r = .halt := tiny_steps_halt hr.1
    subst hr'
    exact tiny_not_final_halt hr.2
  · exact hstuck
  · exfalso
    obtain ⟨f, h0, hs⟩ := tinyOpSem.diverges_iff.mp hdiv
    have hs0 : tinyOpSem.Step .halt (f 1) := by
      rw [← h0]
      exact hs 0
    rw [tinyStep_iff] at hs0
    rcases hs0 with ⟨hx, -⟩ | ⟨hx, -⟩ <;> simp at hx

/-- `loop` diverges along its self-loop. -/
example : tinyOpSem.Diverges .loop := by
  obtain ⟨h123, -, -, -⟩ :=
    Cslib.LTS.deterministic_behavior_trichotomy tinyOpSem tiny_deterministic .loop
  rcases h123 with heval | hstuck | hdiv
  · exfalso
    obtain ⟨r, hr, -⟩ := heval
    have hr' : r = .loop := tiny_steps_loop hr.1
    subst hr'
    have hfin := hr.2
    rw [tinyFinal_iff] at hfin
    simp at hfin
  · exfalso
    obtain ⟨r, hr, hstuckr⟩ := hstuck
    have hr' : r = .loop := tiny_steps_loop hr
    subst hr'
    exact (tinyOpSem.stuck_iff.mp hstuckr).2 () .loop
      (tinyTr_iff.mpr (Or.inr ⟨rfl, rfl⟩))
  · exact hdiv

end CSLibExtTest.ComputerScience.OperationalSemantics
