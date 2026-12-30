/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.NA.BuchiMSODefinability

/-! # Tests for the MSO-definability of languages of Büchi automata -/

namespace Cslib.Automata.EncodedBuchi.Tests

open Logic.MonadicOrder Logic.MSOOverWordsWanted NA ωAcceptor Filter

/-! ### An automaton for the words with infinitely many letters `true` -/

/-- The state is `1` after a letter `true` and `0` otherwise, and `1` is final. The last transition
and the last final state name the number `7`, which is no state. -/
private def manyTrue : EncodedBuchi Bool where
  last := 1
  trans := [((0, false), 0), ((0, true), 1), ((1, false), 0), ((1, true), 1), ((0, true), 7)]
  accept := [1, 7]

private theorem holds_iff (w : ωSequence Bool) :
    manyTrue.runFormula.exSets.holds (omegaWordModel w) .full ↔ w ∈ language manyTrue.toBuchi :=
  (Buchi.language_mso_definable.2.2 manyTrue).2.1 w

example : manyTrue.toBuchi.Tr 0 true 1 := by change ((0, true), 1) ∈ manyTrue.trans; decide

example : ¬ manyTrue.toBuchi.Tr 0 false 1 := by change ((0, false), 1) ∉ manyTrue.trans; decide

-- The sentence holds in `true true true ⋯`.
example : manyTrue.runFormula.exSets.holds (omegaWordModel (.const true)) .full := by
  refine (holds_iff _).2 (Buchi.mem_language_iff.2 ⟨⟨fun | 0 => 0 | _ + 1 => 1⟩,
    ⟨rfl, fun x => ?_⟩, frequently_atTop'.2 fun x => ⟨x + 1, x.lt_succ_self, ?_⟩⟩)
  · cases x
    · change ((0, true), 1) ∈ manyTrue.trans; decide
    · change ((1, true), 1) ∈ manyTrue.trans; decide
  · change 1 ∈ manyTrue.accept; decide

-- It fails in `false false false ⋯`, where every run stays in state `0`.
example : ¬ manyTrue.runFormula.exSets.holds (omegaWordModel (.const false)) .full := by
  rw [holds_iff, Buchi.mem_language_iff]
  rintro ⟨ρ, run, infinite⟩
  obtain ⟨x, hx, hacc⟩ := frequently_atTop'.1 infinite 0
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  have htr : (((ρ x).val, false), (ρ (x + 1)).val) ∈ manyTrue.trans := run.trans x
  have hacc : (ρ (x + 1)).val ∈ manyTrue.accept := hacc
  simp only [manyTrue, List.mem_cons, Prod.mk.injEq] at htr hacc
  grind

-- No finite word satisfies it, whatever its letters.
example (u : List Bool) : ¬ wordHolds manyTrue.runFormula.exSets u .full := by
  have h := (Buchi.language_mso_definable.2.2 manyTrue).2.2
  rw [← MSOOverWordsData.mem_language, h]
  exact Language.notMem_zero u

-- The run formula rejects sets that share a position and sets that leave one out.
example (w : ωSequence Bool) : ¬ manyTrue.runFormula.realize (omegaWordModel w) .full Fin.elim0
    fun _ => Set.univ := fun h =>
  have disjoint := (((Buchi.language_mso_definable.2.2 manyTrue).1 w _).1.1 h).1
  Set.disjoint_left.1 (disjoint (show (0 : Fin 2) ≠ 1 by decide)) (Set.mem_univ (0 : ℕ))
    (Set.mem_univ (0 : ℕ))

example (w : ωSequence Bool) : ¬ manyTrue.runFormula.realize (omegaWordModel w) .full Fin.elim0
    fun _ => ∅ := fun h =>
  have start := (((Buchi.language_mso_definable.2.2 manyTrue).1 w _).1.1 h).2.2.1
  Set.notMem_empty 0 start

/-! ### List entries naming a number above the last state are ignored -/

-- With the only state `0`, the transition to `1` gives no run.
example (w : ωSequence Bool) :
    ¬ (EncodedBuchi.mk 0 [((0, true), 1), ((0, false), 1)] [0]).runFormula.exSets.holds
      (omegaWordModel w) .full := by
  rw [(Buchi.language_mso_definable.2.2 _).2.1 w, Buchi.mem_language_iff]
  rintro ⟨ρ, run, -⟩
  have htr : (((ρ 0).val, w 0), (ρ 1).val) ∈ [((0, true), 1), ((0, false), 1)] := run.trans 0
  have h1 : (ρ 1).val < 0 + 1 := (ρ 1).isLt
  simp only [List.mem_cons, Prod.mk.injEq] at htr
  grind

/-! ### The code of the sentence is computable -/

example : Computable fun N : EncodedBuchi (Fin 3) => codeFormula N.runFormula.exSets :=
  Buchi.language_mso_definable.2.1

/-! ### Automata that are not given by lists -/

example {A : Type*} [Finite A] {k : ℕ} (na : Buchi (Fin (k + 1)) A) (h : na.start = {0}) :
    ∃ φ : Sentence A, ∀ w, φ.holds (omegaWordModel w) .full ↔ w ∈ language na := by
  obtain ⟨trans, accept, rfl⟩ := Buchi.language_mso_definable.1 k na h
  exact ⟨_, (Buchi.language_mso_definable.2.2 _).2.1⟩

/-! ### Infinite word models, set closures and codes -/

example (w : ωSequence Bool) (x : ℕ) :
    (Formula.pred true 0 : Formula Bool 1 0).realize (omegaWordModel w) .full (fun _ => x)
      Fin.elim0 ↔ w x = true :=
  Iff.rfl

example (φ : Formula Bool 1 2) : φ.exSets = φ.exSet.exSet := rfl

-- On sentences without letter predicates the codes are those of `codeSentence`.
example (φ : Sentence Empty) : codeFormula φ = codeSentence φ := codeFormula_eq_codeWS1S φ

example : codeFormula (.ex (.pred true 0) : Sentence Bool) ≠
    codeFormula (.ex (.pred false 0) : Sentence Bool) :=
  codeFormula_injective.ne (by simp [Formula.ex, Formula.neg])

end Cslib.Automata.EncodedBuchi.Tests
