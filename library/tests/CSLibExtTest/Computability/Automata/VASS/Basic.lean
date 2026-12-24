/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.VASS.Basic

/-! # Tests for vector addition systems with states -/

open Cslib Cslib.Automata Cslib.Automata.VASS

namespace CSLibExtTest.Computability.Automata.VASS.Basic

/-- The letters `a` and `b`. -/
inductive Letter
  | a
  | b
  deriving DecidableEq

instance instFiniteLetter : Finite Letter :=
  Finite.of_injective (fun x => match x with | .a => (0 : Fin 2) | .b => 1)
    (by intro x y h; cases x <;> cases y <;> simp_all)

open Letter

/-- In state `0`, `a` adds one to the counter. -/
def tA : Transition Letter (Fin 2) 1 := ⟨0, some a, ![1], 0⟩

/-- In state `0`, `b` subtracts one from the counter and moves to state `1`. -/
def tB : Transition Letter (Fin 2) 1 := ⟨0, some b, ![-1], 1⟩

/-- In state `1`, `b` subtracts one from the counter. -/
def tB' : Transition Letter (Fin 2) 1 := ⟨1, some b, ![-1], 1⟩

/-- A deterministic `1`-VASS whose runs from `(0, 0)` read `aⁿbᵐ` with `m ≤ n`; both states are
final. -/
def counter : VASS Letter (Fin 2) 1 where
  one_le_dim := le_rfl
  transitions := {tA, tB, tB'}
  init := 0
  final := Set.univ

theorem counter_init : counter.initConfig = (0, ![0]) := by
  ext i
  · rfl
  · fin_cases i; rfl

-- A step adds the effect to the counter.
example : counter.toLTS.Tr (0, ![0]) tA (0, ![1]) := by
  refine ⟨by simp [counter], rfl, rfl, fun i => ?_⟩
  fin_cases i
  simp [tA]

example : counter.toLTS.Tr (0, ![1]) tB (1, ![0]) := by
  refine ⟨by simp [counter], rfl, rfl, fun i => ?_⟩
  fin_cases i
  simp [tB]

-- A step cannot make a counter negative.
example (c : Config (Fin 2) 1) : ¬counter.toLTS.Tr (0, ![0]) tB c := by
  rintro ⟨-, -, -, h⟩
  have := h 0
  simp [tB] at this

-- A step needs a transition of the table with the right source.
example (c : Config (Fin 2) 1) : ¬counter.toLTS.Tr (1, ![5]) tA c := by
  rintro ⟨-, h, -, -⟩
  simp [tA] at h

-- Final configurations in the two semantics.
example : counter.IsFinal .coverability (1, ![3]) := Set.mem_univ _
example : ¬counter.IsFinal .reachability (1, ![3]) := by
  rintro ⟨-, h⟩
  have := congrFun h 0
  simp at this
example : counter.IsFinal .reachability (1, 0) := ⟨Set.mem_univ _, rfl⟩

/-- The run `(0, 0) → (0, 1) → (0, 2) → (1, 1)` on `aab`. -/
theorem counter_run_aab :
    counter.toLTS.MTr counter.initConfig [tA, tA, tB] (1, ![1]) := by
  rw [counter_init]
  refine .stepL (s2 := (0, ![1])) ⟨by simp [counter], rfl, rfl, fun i => ?_⟩ <|
    .stepL (s2 := (0, ![2])) ⟨by simp [counter], rfl, rfl, fun i => ?_⟩ <|
    .stepL ⟨by simp [counter], rfl, rfl, fun i => ?_⟩ .refl <;>
  · fin_cases i
    simp [tA, tB]

-- `aab` is accepted in the coverability semantics, ending with counter `1`.
example : [a, a, b] ∈ counter.language .coverability :=
  mem_language_iff.mpr ⟨_, _, counter_run_aab, Set.mem_univ _, rfl⟩

-- `ab` is accepted in the reachability semantics, ending with counter `0`.
example : [a, b] ∈ counter.language .reachability := by
  refine mem_language_iff.mpr ⟨[tA, tB], (1, ![0]), ?_, ⟨Set.mem_univ _, ?_⟩, rfl⟩
  · rw [counter_init]
    refine .stepL (s2 := (0, ![1])) ⟨by simp [counter], rfl, rfl, fun i => ?_⟩ <|
      .stepL ⟨by simp [counter], rfl, rfl, fun i => ?_⟩ .refl <;>
    · fin_cases i
      simp [tA, tB]
  · ext i
    fin_cases i
    rfl

-- No run reads `b` from `(0, 0)`: the counter would become negative.
example : [b] ∉ counter.language .coverability := by
  intro h
  obtain ⟨ts, c, hts, -, hw⟩ := mem_language_iff.mp h
  rw [counter_init] at hts
  cases ts with
  | nil => simp at hw
  | cons t ts =>
    obtain ⟨c₁, ⟨hmem, hsrc, -, heff⟩, -⟩ := LTS.MTr.cons_iff.mp hts
    simp only [counter, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · simp [tA] at hw
    · have := heff 0
      simp [tB] at this
    · simp [tB'] at hsrc

-- `counter` is deterministic.
example : counter.IsDeterministic := by
  refine ⟨fun t ht => ?_, fun q x t₁ h₁ t₂ h₂ => ?_⟩
  · simp only [counter, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [tA, tB, tB']
  · obtain ⟨h₁, rfl, hl₁⟩ := h₁
    obtain ⟨h₂, hs₂, hl₂⟩ := h₂
    have hl := hl₁.trans hl₂.symm
    clear hl₁ hl₂
    simp only [counter, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      simp_all [tA, tB, tB']

/-- In state `0`, `a` may also move to state `1` without changing the counter. -/
def tA' : Transition Letter (Fin 2) 1 := ⟨0, some a, ![0], 1⟩

/-- `counter` with the extra transition `tA'`. -/
def counter' : VASS Letter (Fin 2) 1 :=
  { counter with transitions := {tA, tA', tB, tB'} }

-- Two transitions read `a` from state `0`, so `counter'` is not deterministic.
example : ¬counter'.IsDeterministic := by
  rintro ⟨-, h⟩
  have hA : tA ∈ {t | t ∈ counter'.transitions ∧ t.source = 0 ∧ t.label = some a} :=
    ⟨by simp [counter'], rfl, rfl⟩
  have hA' : tA' ∈ {t | t ∈ counter'.transitions ∧ t.source = 0 ∧ t.label = some a} :=
    ⟨by simp [counter'], rfl, rfl⟩
  have := h 0 a hA hA'
  simp [tA, tA'] at this

/-- From state `0`, an `ε`-transition adds one to the counter and moves to state `1`. -/
def tε : Transition Letter (Fin 2) 1 := ⟨0, none, ![1], 1⟩

/-- A `1`-VASS whose only final state `1` is reached by an `ε`-transition. -/
def withε : VASS Letter (Fin 2) 1 where
  one_le_dim := le_rfl
  transitions := {tε, tB'}
  init := 0
  final := {1}

example : ¬withε.IsEpsilonFree := fun h => h tε (by simp [withε]) rfl

example : ¬withε.IsDeterministic := fun h => h.1 tε (by simp [withε]) rfl

-- The empty word is read by the run that takes the `ε`-transition only.
example : [] ∈ withε.language .coverability := by
  refine mem_language_iff.mpr ⟨[tε], (1, ![1]), .stepL ⟨by simp [withε], rfl, rfl, fun i => ?_⟩
    .refl, rfl, rfl⟩
  fin_cases i
  simp [withε, initConfig, tε]

-- `b` is read by `ε` then `b`, which brings the counter back to `0`.
example : [b] ∈ withε.language .reachability := by
  refine mem_language_iff.mpr ⟨[tε, tB'], (1, ![0]),
    .stepL (s2 := (1, ![1])) ⟨by simp [withε], rfl, rfl, fun i => ?_⟩ <|
      .stepL ⟨by simp [withε], rfl, rfl, fun i => ?_⟩ .refl, ⟨rfl, ?_⟩, rfl⟩
  · fin_cases i
    simp [withε, initConfig, tε]
  · fin_cases i
    simp [tB']
  · ext i
    fin_cases i
    rfl

end CSLibExtTest.Computability.Automata.VASS.Basic
