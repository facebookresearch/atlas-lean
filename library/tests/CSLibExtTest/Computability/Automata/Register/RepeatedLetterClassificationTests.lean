/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.RepeatedLetterClassification

namespace Cslib.Automata.Register.RepeatedLetterClassificationTests

open Cslib.Automata.Register Cslib.Language

/-- Example 2 over `Unit × ℕ`. -/
private abbrev L2 : Language (Unit × ℕ) := lastRepeated

private theorem mem_L2_two (a b : ℕ) : [((), a), ((), b)] ∈ L2 ↔ b = a := by
  rw [show [((), a), ((), b)] = [((), a)] ++ [((), b)] from rfl,
    append_singleton_mem_lastRepeated]
  simp

/-! ### The exact Myhill–Nerode equivalence -/

-- `0 1` and `1 0`: same atoms, neither in the language, so equivalent.
example : nerodeRel L2 [((), 0), ((), 1)] [((), 1), ((), 0)] := by
  refine nerodeRel_lastRepeated_iff.mpr ⟨fun a => ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    exact or_comm
  · rw [mem_L2_two, mem_L2_two]
    decide

-- `0 0` and `0`: the same set of letters but not equivalent (the empty continuation separates
-- them). This is the counterexample to the printed phrase.
example : ¬nerodeRel L2 [((), 0), ((), 0)] [((), 0)] := by
  intro h
  have hmem := (nerodeRel_lastRepeated_iff.mp h).2
  rw [mem_L2_two] at hmem
  have h1 := hmem.mp rfl
  rw [show ([((), 0)] : List (Unit × ℕ)) = ([] : List (Unit × ℕ)) ++ [((), 0)] from rfl,
    append_singleton_mem_lastRepeated, List.map_nil] at h1
  exact List.not_mem_nil h1

-- They agree on every nonempty continuation, e.g. `5` and `0`.
example : [((), 0), ((), 0)] ++ [((), 5)] ∉ L2 ∧ [((), 0)] ++ [((), 5)] ∉ L2 := by
  constructor <;> (rw [append_singleton_mem_lastRepeated]; simp)

example : [((), 0), ((), 0)] ++ [((), 0)] ∈ L2 ∧ [((), 0)] ++ [((), 0)] ∈ L2 := by
  constructor <;> (rw [append_singleton_mem_lastRepeated]; simp)

-- `0 0` and `0 0 0`: same atoms, both in the language, so equivalent.
example : nerodeRel L2 [((), 0), ((), 0)] [((), 0), ((), 0), ((), 0)] := by
  refine nerodeRel_lastRepeated_iff.mpr ⟨fun a => by simp, ?_⟩
  rw [mem_L2_two, show [((), 0), ((), 0), ((), 0)] = [((), 0), ((), 0)] ++ [((), (0 : ℕ))] from rfl,
    append_singleton_mem_lastRepeated]
  simp

-- Different atom sets are never equivalent: `0 1` versus `0 2`.
example : ¬nerodeRel L2 [((), 0), ((), 1)] [((), 0), ((), 2)] := by
  intro h
  have := ((nerodeRel_lastRepeated_iff.mp h).1 1).mp (by simp)
  simp at this

-- The printed phrase, read literally, is false.
example : ¬∀ u v : List (Unit × ℕ), nerodeRel L2 u v ↔
    ∀ b, b ∈ u.map Prod.snd ↔ b ∈ v.map Prod.snd :=
  not_nerodeRel_iff_sameAtoms () 0

/-! ### Not orbit-finite, hence not deterministic -/

example (hL : IsEquivariantLang (RelAut (eqStructure ℕ)) L2) :
    ¬Cslib.Nominal.OrbitFinite (RelAut (eqStructure ℕ)) ℕ
      (Set.univ : Set (DataNerodeClass L2 hL)) :=
  not_orbitFinite_nerodeClass_lastRepeated hL

example (hL : IsEquivariantLang (RelAut (orderStructure ℚ)) (lastRepeated : Language (Unit × ℚ))) :
    ¬Cslib.Nominal.OrbitFinite (RelAut (orderStructure ℚ)) ℚ
      (Set.univ : Set (DataNerodeClass (lastRepeated : Language (Unit × ℚ)) hL)) := by
  have : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
  exact not_orbitFinite_nerodeClass_lastRepeated hL

-- Section 5's route through Theorem 3, for equality atoms and for `(ℚ, ≤)`.
example : ¬IsDRARecognizable (eqStructure ℕ) L2 :=
  not_isDRARecognizable_lastRepeated_of_oligomorphic (oligomorphic_eqStructure ℕ)

example : ¬IsDRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ)) := by
  have : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
  exact not_isDRARecognizable_lastRepeated_of_oligomorphic oligomorphic_orderStructure

/-! ### Two registers are necessary over `(ℚ, ≤)` -/

example : ¬IsOneNRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ))ᶜ :=
  not_isOneNRARecognizable_compl_lastRepeated_rat

-- The same conclusion along the route suggested in the paper: Theorem 2 over `(ℚ, ≤)` with
-- syntactic deterministic automata, contradicting the direct proof that Example 2 has no
-- deterministic automaton over `(ℚ, ≤)`.
example : ¬IsOneNRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ))ᶜ :=
  fun h => not_isDRARecognizable_lastRepeated_rat
    (oneNra_and_coOneNra_imp_dra_rat isOneNRARecognizable_lastRepeated h).1

-- With labels: the result holds for any finite nonempty label set.
example : ¬IsOneNRARecognizable (orderStructure ℚ) (lastRepeated : Language (Bool × ℚ))ᶜ :=
  not_isOneNRARecognizable_compl_lastRepeated_rat

-- Two registers suffice and one does not.
example :
    (∃ (Q : Type) (_ : Finite Q) (A : RegisterAutomaton (orderStructure ℚ) Unit Q 2),
      A.language = (lastRepeated : Language (Unit × ℚ))ᶜ) ∧
      ¬IsOneNRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ))ᶜ :=
  compl_lastRepeated_rat_two_registers

-- The two-register automaton on concrete words: `3 1 2` is accepted, `1 2 1` is not.
example : [((), (3 : ℚ)), ((), 1), ((), 2)] ∈ (lastFreshOrderNRA (Atom := ℚ) Unit).language := by
  rw [lastFreshOrderNRA_language]
  refine mem_compl_lastRepeated_iff.mpr (Or.inr ⟨[((), 3), ((), 1)], ((), 2), rfl, ?_⟩)
  norm_num

example : [((), (1 : ℚ)), ((), 2), ((), 1)] ∉ (lastFreshOrderNRA (Atom := ℚ) Unit).language := by
  have hm : [((), (1 : ℚ)), ((), 2), ((), 1)] ∈ (lastRepeated : Language (Unit × ℚ)) := by
    rw [show [((), (1 : ℚ)), ((), 2), ((), 1)] = [((), 1), ((), 2)] ++ [((), (1 : ℚ))] from rfl,
      append_singleton_mem_lastRepeated]
    simp
  rw [lastFreshOrderNRA_language]
  exact fun h => h hm

-- Example 2 itself is one-register recognizable over `(ℚ, ≤)`, so the gap is between the
-- language and its complement.
example : IsOneNRARecognizable (orderStructure ℚ) (lastRepeated : Language (Unit × ℚ)) :=
  isOneNRARecognizable_lastRepeated

end Cslib.Automata.Register.RepeatedLetterClassificationTests
