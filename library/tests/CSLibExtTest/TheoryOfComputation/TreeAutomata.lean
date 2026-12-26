/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.TreeAutomata
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Tests for Muller, Rabin and Streett tree automata

These examples use `Cslib.TreeAutomataWanted.muller_rabin_streett_tree_wanted` on the
language of Boolean trees whose root is false and whose every path sees both labels
infinitely often. A five-state parity chain tests both accepting even cells, both rejecting
odd cells, and rejection outside its last set.
The reverse language implications use concrete Rabin and Streett witnesses, and depth
alternation tests the least recurring cell across two cells.

W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und
Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg
and A. Salomaa (eds.), Handbook of Formal Languages, vol. 3, Springer, 1997; numbering of
the preprint): Section 2.1 (infinite trees), Definition 6.1 (Muller tree automata),
Definition 6.4 (Rabin chain or parity tree automata) and the remarks after Definition 6.1.
-/

namespace CSLibExtTest.TheoryOfComputation.TreeAutomata

open Cslib.Logic.S2S Cslib.Logic.TreeAutomata Cslib.TreeAutomataWanted

private def bothLabels : MullerTreeAutomaton Bool Bool where
  initial := false
  trans := {p | p.1 = p.2.1}
  accept := {Set.univ}

private def bothLabelsLanguage : Set (Tree Bool) :=
  {t | t [] = false ∧ ∀ π : Cslib.ωSequence Bool, infOnPath t π = Set.univ}

private theorem bothLabels_language : bothLabels.language = bothLabelsLanguage := by
  ext t
  constructor
  · rintro ⟨ρ, hr, hs⟩
    have hρ : ρ = t := funext fun w => hr.2 w
    subst ρ
    refine ⟨hr.1, ?_⟩
    intro π
    simpa only [bothLabels, Set.mem_singleton_iff] using hs π
  · rintro ⟨ht, hs⟩
    refine ⟨t, ⟨ht, fun _ => rfl⟩, ?_⟩
    intro π
    exact hs π

private def alternatingTree : Tree Bool := fun w => decide (w.length % 2 = 1)

example : alternatingTree ∈ bothLabelsLanguage := by
  refine ⟨rfl, ?_⟩
  intro π
  ext q
  simp only [Set.mem_univ, iff_true]
  change ∃ᶠ n in Filter.atTop, alternatingTree (π.take n) = q
  cases q
  · apply Filter.frequently_atTop.mpr
    intro N
    refine ⟨2 * N, by omega, ?_⟩
    simp [alternatingTree, Cslib.ωSequence.length_take]
  · apply Filter.frequently_atTop.mpr
    intro N
    refine ⟨2 * N + 1, by omega, ?_⟩
    simp [alternatingTree, Cslib.ωSequence.length_take, Nat.add_mod]

example : (fun _ => false : Tree Bool) ∉ bothLabelsLanguage := by
  rintro ⟨_, h⟩
  have ht := Set.ext_iff.mp (h (Cslib.ωSequence.const false)) true
  change (∃ᶠ n in Filter.atTop, false = true) ↔ True at ht
  simp at ht

example : ∃ (Q : Type) (_ : Finite Q) (R : RabinTreeAutomaton Q Bool),
    R.language = bothLabelsLanguage := by
  apply ((muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.1
    Bool bothLabelsLanguage).1).mp
  exact ⟨Bool, inferInstance, bothLabels, bothLabels_language⟩

example : ∃ (Q : Type) (_ : Finite Q) (S : StreettTreeAutomaton Q Bool),
    S.language = bothLabelsLanguage := by
  apply ((muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.1
    Bool bothLabelsLanguage).2).mp
  exact ⟨Bool, inferInstance, bothLabels, bothLabels_language⟩

private def infinitelyTrueLanguage : Set (Tree Bool) :=
  {t | t [] = false ∧ ∀ π : Cslib.ωSequence Bool, true ∈ infOnPath t π}

private def infinitelyTrueRabin : RabinTreeAutomaton Bool Bool where
  initial := false
  trans := {p | p.1 = p.2.1}
  accept := {({true}, ∅)}

private theorem infinitelyTrueRabin_language :
    infinitelyTrueRabin.language = infinitelyTrueLanguage := by
  ext t
  constructor
  · rintro ⟨ρ, hr, hs⟩
    have hρ : ρ = t := funext fun w => hr.2 w
    subst ρ
    refine ⟨hr.1, ?_⟩
    intro π
    obtain ⟨p, hp, he, _⟩ := hs π
    have hp' : p = ({true}, ∅) := hp
    subst p
    simpa using he
  · rintro ⟨ht, hs⟩
    refine ⟨t, ⟨ht, fun _ => rfl⟩, ?_⟩
    intro π
    exact ⟨({true}, ∅), rfl, ⟨true, hs π, rfl⟩, Set.inter_empty _⟩

example : IsRecognizable.{0, 0} infinitelyTrueLanguage := by
  apply (muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.1
    Bool infinitelyTrueLanguage).1.mpr
  exact ⟨Bool, inferInstance, infinitelyTrueRabin, infinitelyTrueRabin_language⟩

example : alternatingTree ∈ infinitelyTrueRabin.language := by
  rw [infinitelyTrueRabin_language]
  refine ⟨rfl, ?_⟩
  intro π
  apply Filter.frequently_atTop.mpr
  intro N
  refine ⟨2 * N + 1, by omega, ?_⟩
  simp [alternatingTree, Cslib.ωSequence.length_take, Nat.add_mod]

example : (fun _ => false : Tree Bool) ∉ infinitelyTrueRabin.language := by
  rw [infinitelyTrueRabin_language]
  rintro ⟨_, hs⟩
  have h := hs (Cslib.ωSequence.const false)
  change (∃ᶠ n in Filter.atTop, false = true) at h
  simp at h

private def bothLabelsStreett : StreettTreeAutomaton Bool Bool where
  initial := false
  trans := {p | p.1 = p.2.1}
  accept := {(Set.univ, {false}), (Set.univ, {true})}

private theorem bothLabelsStreett_language :
    bothLabelsStreett.language = bothLabelsLanguage := by
  ext t
  constructor
  · rintro ⟨ρ, hr, hs⟩
    have hρ : ρ = t := funext fun w => hr.2 w
    subst ρ
    refine ⟨hr.1, ?_⟩
    intro π
    have hne : (infOnPath t π ∩ Set.univ).Nonempty := by
      obtain ⟨q, _, hq⟩ := (Cslib.ωSequence.frequently_in_finite_type
        (xs := (fun n => t (π.take n) : Cslib.ωSequence Bool))
        (s := Set.univ)).mp (Filter.Frequently.of_forall (fun _ => Set.mem_univ _))
      exact ⟨q, hq, Set.mem_univ q⟩
    ext q
    simp only [Set.mem_univ, iff_true]
    cases q
    · have h := hs π (Set.univ, {false}) (by simp [bothLabelsStreett]) hne
      simpa using h
    · have h := hs π (Set.univ, {true}) (by simp [bothLabelsStreett]) hne
      simpa using h
  · rintro ⟨ht, hs⟩
    refine ⟨t, ⟨ht, fun _ => rfl⟩, ?_⟩
    intro π p hp _
    have hp' : p = (Set.univ, {false}) ∨ p = (Set.univ, {true}) := hp
    rcases hp' with rfl | rfl <;> simp [hs π]

example : IsRecognizable.{0, 0} bothLabelsLanguage := by
  apply (muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.1
    Bool bothLabelsLanguage).2.mpr
  exact ⟨Bool, inferInstance, bothLabelsStreett, bothLabelsStreett_language⟩

private def fiveStateParity : ParityTreeAutomaton (Fin 5) Bool where
  initial := 0
  trans := Set.univ
  n := 2
  E := fun i => {q | q.val < 2 * i.val + 1}
  F := fun i => {q | q.val < 2 * i.val + 2}
  chainEF := by
    intro i
    refine ⟨?_, ?_⟩
    · intro q hq
      change q.val < 2 * i.val + 2
      change q.val < 2 * i.val + 1 at hq
      omega
    · intro h
      let q : Fin 5 := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      have hf : q.val < 2 * i.val + 2 := by dsimp [q]; omega
      have he := h hf
      change q.val < 2 * i.val + 1 at he
      dsimp [q] at he
      omega
  chainFE := by
    intro i hi
    refine ⟨?_, ?_⟩
    · intro q hq
      change q.val < 2 * (i + 1) + 1
      change q.val < 2 * i + 2 at hq
      omega
    · intro h
      let q : Fin 5 := ⟨2 * i + 2, by omega⟩
      have he : q.val < 2 * (i + 1) + 1 := by dsimp [q]; omega
      have hf := h he
      change q.val < 2 * i + 2 at hf
      dsimp [q] at hf
      omega

private theorem infOnPath_const (q : Fin 5) (π : Cslib.ωSequence Bool) :
    infOnPath (fun _ => q) π = {q} := by
  ext s
  change (∃ᶠ n in Filter.atTop, q = s) ↔ s = q
  simp [eq_comm]

private theorem constant_success_iff (q : Fin 5) :
    fiveStateParity.IsSuccessful (fun _ => q) ↔ q = 1 ∨ q = 3 := by
  constructor
  · intro h
    obtain ⟨k, he, hf⟩ := h (Cslib.ωSequence.const false)
    fin_cases k <;> fin_cases q <;> simp_all [infOnPath_const, fiveStateParity]
  · rintro (rfl | rfl)
    · intro π
      refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · simp [infOnPath_const, fiveStateParity]
      · exact ⟨1, by simp [infOnPath_const, fiveStateParity]⟩
    · intro π
      refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · simp [infOnPath_const, fiveStateParity]
      · exact ⟨3, by simp [infOnPath_const, fiveStateParity]⟩

example (q : Fin 5) :
    fiveStateParity.IsIndexSuccessful (fun _ => q) ↔ q = 1 ∨ q = 3 :=
  (muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.2
    (Fin 5) Bool fiveStateParity _).symm.trans (constant_success_iff q)

example : fiveStateParity.IsIndexSuccessful (fun _ => 1) :=
  (muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.2
    (Fin 5) Bool fiveStateParity _).mp ((constant_success_iff 1).mpr (Or.inl rfl))

example : fiveStateParity.IsIndexSuccessful (fun _ => 3) :=
  (muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.2
    (Fin 5) Bool fiveStateParity _).mp ((constant_success_iff 3).mpr (Or.inr rfl))

example : ¬ fiveStateParity.IsIndexSuccessful (fun _ => 0) := by
  rw [← muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.2
    (Fin 5) Bool fiveStateParity _, constant_success_iff]
  decide

example : ¬ fiveStateParity.IsIndexSuccessful (fun _ => 2) := by
  rw [← muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.2
    (Fin 5) Bool fiveStateParity _, constant_success_iff]
  decide

example : ¬ fiveStateParity.IsIndexSuccessful (fun _ => 4) := by
  rw [← muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.2
    (Fin 5) Bool fiveStateParity _, constant_success_iff]
  decide

private def alternatingStates (a b : Fin 5) : Node → Fin 5 :=
  fun w => if w.length % 2 = 0 then a else b

private theorem infOnPath_alternating (a b : Fin 5) (π : Cslib.ωSequence Bool) :
    infOnPath (alternatingStates a b) π = {a, b} := by
  ext q
  constructor
  · intro hq
    change (∃ᶠ n in Filter.atTop, alternatingStates a b (π.take n) = q) at hq
    obtain ⟨n, hn⟩ := hq.exists
    dsimp [alternatingStates] at hn
    split_ifs at hn with h
    · exact Or.inl hn.symm
    · exact Or.inr hn.symm
  · rintro (rfl | rfl)
    · apply Filter.frequently_atTop.mpr
      intro N
      refine ⟨2 * N, by omega, ?_⟩
      simp [alternatingStates, Cslib.ωSequence.length_take]
    · apply Filter.frequently_atTop.mpr
      intro N
      refine ⟨2 * N + 1, by omega, ?_⟩
      simp [alternatingStates, Cslib.ωSequence.length_take, Nat.add_mod]

example : fiveStateParity.IsIndexSuccessful (alternatingStates 1 2) := by
  apply (muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.2
    (Fin 5) Bool fiveStateParity _).mp
  intro π
  refine ⟨⟨0, by decide⟩, ?_, ?_⟩
  · simp [infOnPath_alternating, fiveStateParity]
  · exact ⟨1, by simp [infOnPath_alternating, fiveStateParity]⟩

example : ¬ fiveStateParity.IsIndexSuccessful (alternatingStates 2 3) := by
  rw [← muller_rabin_streett_tree_wanted.{0, 0, 0, 0, 0, 0, 0}.2
    (Fin 5) Bool fiveStateParity _]
  intro h
  obtain ⟨k, he, hf⟩ := h (Cslib.ωSequence.const false)
  fin_cases k
  · obtain ⟨q, hq, hqf⟩ := hf
    have hq' : q = 2 ∨ q = 3 := by simpa [infOnPath_alternating] using hq
    rcases hq' with rfl | rfl <;> simp [fiveStateParity] at hqf
  · have hq : (2 : Fin 5) ∈ infOnPath (alternatingStates 2 3)
        (Cslib.ωSequence.const false) ∩ fiveStateParity.E ⟨1, by decide⟩ := by
      simp [infOnPath_alternating, fiveStateParity]
    simp only [he, Set.mem_empty_iff_false] at hq

end CSLibExtTest.TheoryOfComputation.TreeAutomata
