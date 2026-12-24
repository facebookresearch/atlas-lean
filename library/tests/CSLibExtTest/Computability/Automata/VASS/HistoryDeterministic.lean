/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.VASS.HistoryDeterministic

/-! # Tests for history-deterministic vector addition systems -/

open Cslib Cslib.Automata Cslib.Automata.VASS

namespace CSLibExtTest.Computability.Automata.VASS.HistoryDeterministic

variable {Symbol State : Type*} [Finite Symbol] [Finite State] {k : ℕ}

/-- A resolver as a total function, the way the source states it: on every finite run and next
letter it returns a transition labelled by that letter that can be taken from the last
configuration. -/
structure TotalResolver (A : VASS Symbol State k) where
  /-- The transition returned on the run with first configuration `c₀` and transitions `ts`, for
  the next letter `a`. -/
  next : Config State k → List (Transition Symbol State k) → Symbol → Transition Symbol State k
  /-- The returned transition is labelled `a` and can be taken from the last configuration. -/
  next_spec : ∀ {c₀ : Config State k} {ts : List (Transition Symbol State k)}
    {c : Config State k} {a : Symbol}, A.toLTS.MTr c₀ ts c →
      (next c₀ ts a).label = some a ∧ A.toLTS.HasOutLabel c (next c₀ ts a)

/-- The run that a resolver determines on a word of two letters. -/
theorem run_two {A : VASS Symbol State k} (r : A.Resolver) (c₀ : Config State k) (x y : Symbol) :
    r.run c₀ [x, y] = (r.next c₀ [] x).bind fun t => (r.next c₀ [t] y).map fun t' => [t, t'] := by
  rw [show [x, y] = ([] ++ [x]) ++ [y] from rfl, Resolver.run_append_singleton,
    Resolver.run_append_singleton, Resolver.run_nil, Option.bind_some]
  cases r.next c₀ [] x <;> simp

/-! ### A deterministic VASS without transitions -/

/-- The `1`-VASS over a one-letter alphabet with one state, which is final, and no transition. -/
def empty : VASS Unit Unit 1 where
  one_le_dim := le_rfl
  transitions := ∅
  init := ()
  final := Set.univ

theorem empty_isDeterministic : empty.IsDeterministic :=
  ⟨fun t ht => absurd ht (Finset.notMem_empty t),
    fun _ _ t ht => absurd ht.1 (Finset.notMem_empty t)⟩

-- The empty word is in its language.
example : [] ∈ empty.language .coverability :=
  mem_language_iff.mpr ⟨[], _, .refl, Set.mem_univ _, rfl⟩

-- It has no total resolver: nothing can be returned on the empty run and the letter.
example : IsEmpty (TotalResolver empty) :=
  ⟨fun r => by
    obtain ⟨-, c, hmem, -⟩ := r.next_spec (c₀ := empty.initConfig) (a := ()) LTS.MTr.refl
    exact Finset.notMem_empty _ hmem⟩

-- With resolvers that may return `none`, it is history-deterministic in both semantics.
example (sem : Semantics) : empty.IsHistoryDeterministic sem :=
  empty_isDeterministic.isHistoryDeterministic sem

-- Every resolver is left without a transition on the letter.
example (r : empty.Resolver) : r.run empty.initConfig [()] = none :=
  Resolver.run_eq_none_iff.mpr ⟨[], [], (), [], _, rfl, rfl, .refl,
    fun t _ ⟨_, hmem, _⟩ => Finset.notMem_empty t hmem⟩

/-! ### A deterministic counter -/

/-- `true` adds one to the counter. -/
def tInc : Transition Bool Unit 1 := ⟨(), some true, ![1], ()⟩

/-- `false` subtracts one from the counter. -/
def tDec : Transition Bool Unit 1 := ⟨(), some false, ![-1], ()⟩

/-- The deterministic `1`-VASS with one state, which is final: `true` adds one to the counter and
`false` subtracts one. -/
def counter : VASS Bool Unit 1 where
  one_le_dim := le_rfl
  transitions := {tInc, tDec}
  init := ()
  final := Set.univ

theorem counter_isDeterministic : counter.IsDeterministic := by
  refine ⟨fun t ht => ?_, fun q x t₁ h₁ t₂ h₂ => ?_⟩
  · simp only [counter, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [tInc, tDec]
  · obtain ⟨h₁, -, hl₁⟩ := h₁
    obtain ⟨h₂, -, hl₂⟩ := h₂
    have hl := hl₁.trans hl₂.symm
    clear hl₁ hl₂
    simp only [counter, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all [tInc, tDec]

/-- The run `((), 0) → ((), 1) → ((), 0)`. -/
theorem counter_run :
    counter.toLTS.MTr counter.initConfig [tInc, tDec] ((), ![0]) := by
  refine .stepL (s2 := ((), ![1])) ⟨by simp [counter], rfl, rfl, fun i => ?_⟩ <|
    .stepL ⟨by simp [counter], rfl, rfl, fun i => ?_⟩ .refl <;>
  · fin_cases i
    simp [counter, initConfig, tInc, tDec]

-- `[true, false]` is in its language, in both semantics.
example (sem : Semantics) : [true, false] ∈ counter.language sem := by
  refine mem_language_iff.mpr ⟨_, _, counter_run, ?_, rfl⟩
  cases sem
  · exact Set.mem_univ _
  · refine ⟨Set.mem_univ _, ?_⟩
    ext i
    fin_cases i
    rfl

-- Every resolver follows the run on `[true, false]`.
example (r : counter.Resolver) :
    r.run counter.initConfig [true, false] = some [tInc, tDec] :=
  counter_isDeterministic.run_filterMap_label r counter_run

/-- No transition labelled `false` can be taken at counter `0`. -/
theorem counter_stuck (t : Transition Bool Unit 1) (hl : t.label = some false) :
    ¬counter.toLTS.HasOutLabel counter.initConfig t := by
  rintro ⟨c, hmem, -, -, heff⟩
  simp only [counter, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · simp [tInc] at hl
  · have := heff 0
    simp [counter, initConfig, tDec] at this

-- Every resolver is left without a transition on `false` at counter `0`.
example (r : counter.Resolver) : r.run counter.initConfig [false] = none :=
  Resolver.run_eq_none_iff.mpr ⟨[], [], false, [], _, rfl, rfl, .refl, counter_stuck⟩

-- So it has no total resolver either, though it is history-deterministic.
example : IsEmpty (TotalResolver counter) :=
  ⟨fun r => counter_stuck _
    (r.next_spec (c₀ := counter.initConfig) (a := false) LTS.MTr.refl).1
    (r.next_spec (c₀ := counter.initConfig) (a := false) LTS.MTr.refl).2⟩

example (sem : Semantics) : counter.IsHistoryDeterministic sem :=
  counter_isDeterministic.isHistoryDeterministic sem

/-! ### A nondeterministic history-deterministic VASS -/

open Classical in
/-- The resolver that returns `t₀` when `t₀` is labelled by the next letter and can be taken from
the last configuration, and otherwise some transition that can, if there is one. -/
noncomputable def prefer (A : VASS Symbol State k) (t₀ : Transition Symbol State k) :
    A.Resolver where
  next c₀ ts a :=
    if ∃ c, A.toLTS.MTr c₀ ts c ∧ t₀.label = some a ∧ A.toLTS.HasOutLabel c t₀ then some t₀
    else if h : ∃ (t : Transition Symbol State k) (c : Config State k),
        A.toLTS.MTr c₀ ts c ∧ t.label = some a ∧ A.toLTS.HasOutLabel c t then some h.choose
    else none
  next_spec := by
    intro c₀ ts c a t hrun hnext
    split_ifs at hnext with h₀ h
    · obtain rfl := Option.some_inj.mp hnext
      obtain ⟨c', hrun', hl, hout⟩ := h₀
      rw [LTS.Deterministic.eq_of_mTr hrun hrun']
      exact ⟨hl, hout⟩
    · obtain rfl := Option.some_inj.mp hnext
      obtain ⟨c', hrun', hl, hout⟩ := h.choose_spec
      rw [LTS.Deterministic.eq_of_mTr hrun hrun']
      exact ⟨hl, hout⟩
  next_ne_none := by
    intro c₀ ts c a hrun ⟨t, hl, hout⟩
    split_ifs with h₀ h
    · exact Option.some_ne_none _
    · exact Option.some_ne_none _
    · exact absurd ⟨t, c, hrun, hl, hout⟩ h

/-- In state `0`, the letter loops without changing the counter. -/
def tLoop : Transition Unit (Fin 2) 1 := ⟨0, some (), ![0], 0⟩

/-- In state `0`, the letter moves to state `1`, which has no transition. -/
def tExit : Transition Unit (Fin 2) 1 := ⟨0, some (), ![0], 1⟩

/-- A nondeterministic `1`-VASS whose only final state is `0`. -/
def choice : VASS Unit (Fin 2) 1 where
  one_le_dim := le_rfl
  transitions := {tLoop, tExit}
  init := 0
  final := {0}

example : ¬choice.IsDeterministic := by
  rintro ⟨-, h⟩
  have hLoop : tLoop ∈ {t | t ∈ choice.transitions ∧ t.source = 0 ∧ t.label = some ()} :=
    ⟨by simp [choice], rfl, rfl⟩
  have hExit : tExit ∈ {t | t ∈ choice.transitions ∧ t.source = 0 ∧ t.label = some ()} :=
    ⟨by simp [choice], rfl, rfl⟩
  have := h 0 () hLoop hExit
  simp [tLoop, tExit] at this

theorem choice_tr_loop : choice.toLTS.Tr choice.initConfig tLoop choice.initConfig :=
  ⟨by simp [choice], rfl, rfl, fun i => by simp [tLoop]⟩

theorem choice_mTr_loop (n : ℕ) :
    choice.toLTS.MTr choice.initConfig (List.replicate n tLoop) choice.initConfig := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .stepL choice_tr_loop ih

theorem choice_run_loop (n : ℕ) :
    (prefer choice tLoop).run choice.initConfig (List.replicate n ()) =
      some (List.replicate n tLoop) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.replicate_succ', Resolver.run_append_singleton, ih,
      Option.bind_some]
    have hnext : (prefer choice tLoop).next choice.initConfig (List.replicate n tLoop) () =
        some tLoop :=
      ite_eq_left ⟨_, choice_mTr_loop n, rfl, _, choice_tr_loop⟩
    rw [hnext, Option.map_some]

theorem choice_isFinal (sem : Semantics) : choice.IsFinal sem choice.initConfig := by
  cases sem
  exacts [rfl, ⟨rfl, rfl⟩]

theorem choice_language (sem : Semantics) : choice.language sem = Set.univ := by
  refine Set.eq_univ_of_forall fun w => mem_language_iff.mpr ?_
  refine ⟨List.replicate w.length tLoop, _, choice_mTr_loop _, choice_isFinal sem, ?_⟩
  rw [List.filterMap_replicate]
  exact (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩).symm

-- Preferring the loop resolves the nondeterminism, in both semantics.
theorem choice_isHistoryDeterministic (sem : Semantics) : choice.IsHistoryDeterministic sem := by
  refine ⟨prefer choice tLoop, fun w _ => ⟨_, _, ?_, choice_mTr_loop w.length, choice_isFinal sem⟩⟩
  rw [← choice_run_loop, ← List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩]

-- Preferring the exit is left without a transition on the second letter, though `[(), ()]` is in
-- the language.
example : (prefer choice tExit).run choice.initConfig [(), ()] = none := by
  have htr : choice.toLTS.Tr choice.initConfig tExit (1, ![0]) :=
    ⟨by simp [choice], rfl, rfl, fun i => by fin_cases i; simp [choice, initConfig, tExit]⟩
  have h₁ : (prefer choice tExit).run choice.initConfig [()] = some [tExit] := by
    rw [show [()] = [] ++ [()] from rfl, Resolver.run_append_singleton, Resolver.run_nil,
      Option.bind_some]
    have : (prefer choice tExit).next choice.initConfig [] () = some tExit :=
      ite_eq_left ⟨_, .refl, rfl, _, htr⟩
    rw [this, Option.map_some, List.nil_append]
  refine Resolver.run_eq_none_iff.mpr ⟨[()], [], (), [tExit], _, rfl, h₁, .stepL htr .refl,
    fun t _ ⟨c, hmem, hsrc, _⟩ => ?_⟩
  simp only [choice, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl <;> simp [tLoop, tExit] at hsrc

-- All words over a one-letter alphabet form an HD-VASS recognizable language.
example (sem : Semantics) : IsHDRecognizable sem (Set.univ : Language Unit) :=
  ⟨Fin 2, inferInstance, 1, choice, choice_isHistoryDeterministic sem, choice_language sem⟩

/-! ### VASS that are not history-deterministic -/

/-- In state `0`, `true` moves to state `1`. -/
def b1 : Transition Bool (Fin 4) 1 := ⟨0, some true, ![0], 1⟩

/-- In state `0`, `true` moves to state `2`. -/
def b2 : Transition Bool (Fin 4) 1 := ⟨0, some true, ![0], 2⟩

/-- In state `1`, `true` moves to the final state `3`. -/
def b3 : Transition Bool (Fin 4) 1 := ⟨1, some true, ![0], 3⟩

/-- In state `2`, `false` moves to the final state `3`. -/
def b4 : Transition Bool (Fin 4) 1 := ⟨2, some false, ![0], 3⟩

/-- A `1`-VASS with the language `{[true, true], [true, false]}`: on the first letter it must
already choose the second one. -/
def branch : VASS Bool (Fin 4) 1 where
  one_le_dim := le_rfl
  transitions := {b1, b2, b3, b4}
  init := 0
  final := {3}

theorem branch_mem_tt : [true, true] ∈ branch.language .coverability := by
  refine mem_language_iff.mpr ⟨[b1, b3], (3, 0), ?_, rfl, rfl⟩
  refine .stepL (s2 := (1, 0)) ⟨by simp [branch], rfl, rfl, fun i => ?_⟩ <|
    .stepL ⟨by simp [branch], rfl, rfl, fun i => ?_⟩ .refl <;>
  · fin_cases i
    simp [branch, initConfig, b1, b3]

theorem branch_mem_tf : [true, false] ∈ branch.language .coverability := by
  refine mem_language_iff.mpr ⟨[b2, b4], (3, 0), ?_, rfl, rfl⟩
  refine .stepL (s2 := (2, 0)) ⟨by simp [branch], rfl, rfl, fun i => ?_⟩ <|
    .stepL ⟨by simp [branch], rfl, rfl, fun i => ?_⟩ .refl <;>
  · fin_cases i
    simp [branch, initConfig, b2, b4]

-- No resolver accepts both words: whichever transition it takes on the first letter, one of
-- the two words leads it to a configuration it cannot leave on the second letter.
example : ¬branch.IsHistoryDeterministic .coverability := by
  rintro ⟨r, hr⟩
  obtain ⟨ts₁, -, hrun₁, -, -⟩ := hr [true, true] branch_mem_tt
  obtain ⟨ts₂, -, hrun₂, -, -⟩ := hr [true, false] branch_mem_tf
  rw [run_two] at hrun₁ hrun₂
  cases h0 : r.next branch.initConfig [] true with
  | none => simp [h0] at hrun₁
  | some t =>
    obtain ⟨hl, c, htr⟩ := r.next_spec LTS.MTr.refl h0
    have hmem := htr.1
    simp only [branch, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rw [h0, Option.bind_some] at hrun₂
      cases h1 : r.next branch.initConfig [b1] false with
      | none => simp [h1] at hrun₂
      | some t' =>
        obtain ⟨hl', c', htr'⟩ := r.next_spec (LTS.MTr.stepL htr LTS.MTr.refl) h1
        have hmem' := htr'.1
        simp only [branch, Finset.mem_insert, Finset.mem_singleton] at hmem'
        rcases hmem' with rfl | rfl | rfl | rfl
        · simp [b1] at hl'
        · simp [b2] at hl'
        · simp [b3] at hl'
        · have e : b1.target = b4.source := htr.2.2.1.symm.trans htr'.2.1
          exact absurd e (by decide)
    · rw [h0, Option.bind_some] at hrun₁
      cases h1 : r.next branch.initConfig [b2] true with
      | none => simp [h1] at hrun₁
      | some t' =>
        obtain ⟨hl', c', htr'⟩ := r.next_spec (LTS.MTr.stepL htr LTS.MTr.refl) h1
        have hmem' := htr'.1
        simp only [branch, Finset.mem_insert, Finset.mem_singleton] at hmem'
        have e : b2.target = t'.source := htr.2.2.1.symm.trans htr'.2.1
        rcases hmem' with rfl | rfl | rfl | rfl
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · simp [b4] at hl'
    · exact absurd htr.2.1 (by decide)
    · simp [b4] at hl

/-- From state `0`, an `ε`-transition moves to state `1`. -/
def tSilent : Transition Unit (Fin 2) 1 := ⟨0, none, ![0], 1⟩

/-- A `1`-VASS whose only final state `1` is reached by an `ε`-transition. -/
def silent : VASS Unit (Fin 2) 1 where
  one_le_dim := le_rfl
  transitions := {tSilent}
  init := 0
  final := {1}

-- The empty word is in its language, but only through the `ε`-transition, which no resolver
-- takes: it is not history-deterministic.
example : ¬silent.IsHistoryDeterministic .coverability := by
  have hmem : [] ∈ silent.language .coverability := by
    refine mem_language_iff.mpr ⟨[tSilent], (1, ![0]),
      .stepL ⟨by simp [silent], rfl, rfl, fun i => ?_⟩ .refl, rfl, rfl⟩
    fin_cases i
    simp [silent, initConfig, tSilent]
  rintro ⟨r, hr⟩
  obtain ⟨ts, c, hrun, hmtr, hfin⟩ := hr [] hmem
  obtain rfl : ts = [] := (Option.some_inj.mp (Resolver.run_nil r _ ▸ hrun)).symm
  obtain rfl := LTS.MTr.nil_eq _ hmtr
  exact absurd hfin (by simp [IsFinal, silent, initConfig])

end CSLibExtTest.Computability.Automata.VASS.HistoryDeterministic
