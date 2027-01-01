/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.FiniteTransducerCode
public import CSLibExt.Computability.Automata.Transducers.SingleLetterInput

@[expose] public section

/-!
# Tests for transducers reading at most one letter per transition
-/

set_option autoImplicit false

open Cslib.Automata

namespace CSLibExtTest.Computability.Automata.Transducers.SingleLetterInput

/-- One state with a loop reading `0` and writing `00`, and a loop reading nothing and
writing `1`. -/
def oneLetter : WordTransducer (Fin 1) (Fin 2) (Fin 2) :=
  WordTransducer.ofEdgeList 0 {0}
    [(0, (FreeMonoid.of 0, FreeMonoid.of 0 * FreeMonoid.of 0), 0), (0, (1, FreeMonoid.of 1), 0)]

example : oneLetter.ReadsAtMostOneLetter := by
  intro p l q h
  simp only [oneLetter, WordTransducer.ofEdgeList, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp

/-- One state with a loop reading the word `01`. -/
def twoLetters : WordTransducer (Fin 1) (Fin 2) (Fin 2) :=
  WordTransducer.ofEdgeList 0 {0} [(0, (FreeMonoid.of 0 * FreeMonoid.of 1, 1), 0)]

example : ¬twoLetters.ReadsAtMostOneLetter := fun h => by
  have h2 := h 0 (FreeMonoid.of 0 * FreeMonoid.of 1, 1) 0 (List.mem_singleton_self _)
  simp at h2

end CSLibExtTest.Computability.Automata.Transducers.SingleLetterInput
