/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.UntimedAutomaton

/-! # Regression tests for untimed automata and trace inclusion -/

set_option autoImplicit false

namespace CSLibExtTest.Foundations.Semantics.LTS.UntimedAutomaton

open Cslib Cslib.LTS Cslib.LTS.UntimedAutomaton

-- A silent step between distinct states violates determinism, even with a unique start.
private def silent : UntimedAutomaton Bool Bool where
  Tr _ label _ := label = none
  start := {false}
  start_nonempty := ⟨false, rfl⟩

example : silent.Move true [] false :=
  .τ (.single rfl)

example : ¬silent.Deterministic := by
  intro h
  have hstay : silent.Move false [] false := .τ .refl
  have hleave : silent.Move false [] true := .τ (.single rfl)
  exact Bool.false_ne_true (h.2 false [] hstay hleave)

example : silent.FiniteInvisibleNondeterminism :=
  ⟨Set.toFinite _, fun _ _ => Set.toFinite _⟩

-- A singleton start set alone does not give finite invisible nondeterminism: all natural
-- numbers can be reached from 0 by a single silent step.
private def silentFan : UntimedAutomaton ℕ Bool where
  Tr _ label _ := label = none
  start := {0}
  start_nonempty := ⟨0, rfl⟩

example : ¬silentFan.FiniteInvisibleNondeterminism := by
  intro h
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  apply hinf
  apply (h.2 0 []).subset
  intro n _
  exact .τ (.single rfl)

-- Distinct intermediate states distinguish executions, even when their start, end, full
-- label list, and hence visible trace agree.
example : ¬silent.IsForest := by
  intro h
  obtain ⟨_, _, huniq⟩ := h false
  let e₁ : Bool × List (Option Bool) × List Bool := (false, [none, none], [false, false, false])
  let e₂ : Bool × List (Option Bool) × List Bool := (false, [none, none], [false, true, false])
  have he₁ := huniq e₁ ⟨rfl, .stepL rfl (.stepL rfl (.refl _))⟩
  have he₂ := huniq e₂ ⟨rfl, .stepL rfl (.stepL rfl (.refl _))⟩
  have hne : e₁ ≠ e₂ := by decide
  exact hne (he₁.trans he₂.symm)

private def stopped : UntimedAutomaton Unit Bool where
  Tr _ _ _ := False
  start := {()}
  start_nonempty := ⟨(), rfl⟩

example : stopped.Deterministic :=
  ⟨Set.subsingleton_singleton, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩

example : stopped.IsForest := by
  rintro ⟨⟩
  refine ⟨((), [], [()]), ⟨rfl, .refl _⟩, ?_⟩
  rintro ⟨⟨⟩, labels, states⟩ ⟨_, hexec⟩
  change stopped.toLTS.Execution () labels () states at hexec
  cases hexec with
  | refl => rfl
  | stepL hstep _ => exact hstep.elim

example : [] ∈ stopped.finiteTraces :=
  stopped.mem_finiteTraces_iff.mpr ⟨(), rfl, (), [], rfl, .refl⟩

-- A finite execution with a silent step between two actions keeps their order.
private def path : UntimedAutomaton ℕ Bool where
  Tr s label t := (s = 0 ∧ label = some false ∧ t = 1) ∨
    (s = 1 ∧ label = none ∧ t = 2) ∨ (s = 2 ∧ label = some true ∧ t = 3)
  start := {0}
  start_nonempty := ⟨0, rfl⟩

private theorem path_steps : path.toLTS.MTr 0 [some false, none, some true] 3 :=
  .stepL (Or.inl ⟨rfl, rfl, rfl⟩) (.stepL (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (.stepL (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) .refl))

example : [false, true] ∈ path.finiteTraces :=
  path.mem_finiteTraces_iff.mpr ⟨0, rfl, 3, [some false, none, some true], rfl, path_steps⟩

example : path.Move 0 [false, true] 3 :=
  path.move_iff_exists_mTr.mpr ⟨[some false, none, some true], rfl, path_steps⟩

private def quiet : ωSequence (Option Bool) := ⟨fun _ => none⟩

example : OmegaTrace quiet (.inl []) := ⟨0, fun _ _ => rfl, rfl⟩

example (β : ωSequence Bool) : ¬OmegaTrace quiet (.inr β) := by
  rintro ⟨index, _, hlabel, _⟩
  have h := hlabel 0
  cases h

private def eventuallyQuiet : ωSequence (Option Bool) :=
  ⟨fun i => if i = 0 then some false else if i = 2 then some true else none⟩

private theorem eventuallyQuiet_trace : OmegaTrace eventuallyQuiet (.inl [false, true]) := by
  refine ⟨3, ?_, rfl⟩
  intro i hi
  change (if i = 0 then some false else if i = 2 then some true else none) = none
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

-- The infinite projection must also erase silent steps between successive visible ones.
private def alternating : ωSequence (Option ℕ) :=
  ⟨fun i => if i % 2 = 0 then none else some (i / 2)⟩

example : OmegaTrace alternating (.inr ⟨id⟩) := by
  refine ⟨fun i => 2 * i + 1, ?_, ?_, ?_⟩
  · intro i j hij
    change 2 * i + 1 < 2 * j + 1
    omega
  · intro i
    change (if (2 * i + 1) % 2 = 0 then none else some ((2 * i + 1) / 2)) = some i
    rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
  · intro j hj
    have hj' : j % 2 ≠ 0 := by
      intro h
      exact hj (ite_eq_left h)
    refine ⟨j / 2, ?_⟩
    change 2 * (j / 2) + 1 = j
    omega

-- In particular the enumeration cannot skip the external action at index 1.
example : ¬OmegaTrace alternating (.inr ⟨fun i => i + 1⟩) := by
  rintro ⟨index, _, hlabel, hcover⟩
  obtain ⟨i, hi⟩ := hcover 1 (by decide)
  have h := hlabel i
  rw [hi] at h
  change some 0 = some (i + 1) at h
  have := Option.some.inj h
  omega

example : ¬OmegaTrace alternating (.inl []) := by
  rintro ⟨n, htail, _⟩
  have h := htail (2 * n + 1) (by omega)
  change (if (2 * n + 1) % 2 = 0 then none else some ((2 * n + 1) / 2)) = none at h
  rw [ite_eq_right (by omega)] at h
  cases h

-- A client uses the public trace lemma with an infinite execution having only two
-- external actions. Its trace is finite, not an infinite word padded with silent labels.
private def allLabels : UntimedAutomaton Unit Bool where
  Tr _ _ _ := True
  start := {()}
  start_nonempty := ⟨(), rfl⟩

example : Sum.inl [false, true] ∈ allLabels.traces :=
  allLabels.omegaTrace_mem_traces (ss := ⟨fun _ => ()⟩) ⟨rfl, fun _ => trivial⟩
    eventuallyQuiet_trace

private def visibleLoop : UntimedAutomaton Unit Bool where
  Tr _ label _ := label = some true
  start := {()}
  start_nonempty := ⟨(), rfl⟩

private def countdown : UntimedAutomaton ℕ Bool where
  Tr s label t := s = t + 1 ∧ label = some true
  start := Set.univ
  start_nonempty := ⟨0, trivial⟩

private theorem countdown_steps {s t : Unit} {labels : List (Option Bool)}
    (h : visibleLoop.toLTS.MTr s labels t) : countdown.toLTS.MTr labels.length labels 0 := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL ⟨rfl, hstep⟩ ih

-- These automata have the indicated finite-trace inclusion, but only the loop has an
-- infinite visible trace: each countdown execution consumes one unit of a finite budget.
example : visibleLoop.FiniteTraceLE countdown := by
  intro β h
  obtain ⟨s, _, t, labels, hβ, hpath⟩ := visibleLoop.mem_finiteTraces_iff.mp h
  exact countdown.mem_finiteTraces_iff.mpr
    ⟨labels.length, trivial, 0, labels, hβ, countdown_steps hpath⟩

example : ¬visibleLoop.TraceLE countdown := by
  intro h
  have hloop : Sum.inr (⟨fun _ => true⟩ : ωSequence Bool) ∈ visibleLoop.traces := by
    refine ⟨⟨fun _ => ()⟩, ⟨fun _ => some true⟩, ⟨⟨rfl, fun _ => rfl⟩⟩, ?_⟩
    exact ⟨id, strictMono_id, fun _ => rfl, fun j _ => ⟨j, rfl⟩⟩
  obtain ⟨ss, labels, ⟨run⟩, _⟩ := h hloop
  have hbudget (i : ℕ) : ss i + i = ss 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
        have hstep : ss i = ss (i + 1) + 1 := (run.trans i).1
        omega
  have := hbudget (ss 0 + 1)
  omega

end CSLibExtTest.Foundations.Semantics.LTS.UntimedAutomaton
