/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.SynchronousSubsequential

@[expose] public section

/-!
# Tests for synchronous subsequential relations and self-constructing automata
-/

set_option autoImplicit false

open Cslib.Automata Cslib.Automata.SynchronousSubsequential

namespace CSLibExtTest.Computability.Automata.Transducers.SynchronousSubsequential

/-- `1 0 0 0 ⋯` has finite part `1` for the designated letter `0`. -/
example : IsFinitePart (0 : ℕ) (fun i => if i = 0 then 1 else 0) [1] :=
  ⟨by decide, fun i => by cases i <;> simp⟩

/-- The code of the identity transducer on $\{0, 1\}$: one state, no final state, and one edge
reading and writing each letter. -/
def idCode : WordTransducer.Code := (1, 2, 2, 0, [], [(0, [0], [0], 0), (0, [1], [1], 0)])

/-- The identity transducer that `idCode` describes. -/
def idT : WordTransducer (Fin 1) (Fin 2) (Fin 2) :=
  WordTransducer.ofEdgeList 0 {r | r ∈ ([] : List (Fin 1))}
    [(0, (FreeMonoid.of 0, FreeMonoid.of 0), 0), (0, (FreeMonoid.of 1, FreeMonoid.of 1), 0)]

theorem decode_idCode : WordTransducer.decode idCode = some ⟨1, 2, 2, idT⟩ := rfl

/-- The edges of `idT` read and write the same letter. -/
theorem tr_idT {p q : Fin 1} {l : FreeMonoid (Fin 2) × FreeMonoid (Fin 2)} :
    idT.automaton.Tr p l q ↔ ∃ a : Fin 2, l = (FreeMonoid.of a, FreeMonoid.of a) := by
  obtain rfl : p = 0 := Subsingleton.elim _ _
  obtain rfl : q = 0 := Subsingleton.elim _ _
  change ((0 : Fin 1), l, (0 : Fin 1)) ∈
    [((0 : Fin 1), (FreeMonoid.of (0 : Fin 2), FreeMonoid.of (0 : Fin 2)), (0 : Fin 1)),
      (0, (FreeMonoid.of 1, FreeMonoid.of 1), 0)] ↔ _
  constructor
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, true_and, and_true, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp

/-- The identity transducer is synchronous subsequential: it relates each infinite word to
itself. -/
theorem sys_idT : IsSynchronousSubsequential (0 : Fin 2) idT := by
  refine ⟨fun p l q h => ?_, fun p a => ⟨a, 0, tr_idT.mpr ⟨a, rfl⟩⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := tr_idT.mp h
    exact ⟨a, a, rfl⟩
  · rintro pr ⟨s, -, hs⟩ ⟨u, hu⟩
    have heq : pr.2 = pr.1 := funext fun i => by
      obtain ⟨a, ha⟩ := tr_idT.mp (hs i)
      simp only [Prod.mk.injEq] at ha
      exact (FreeMonoid.of_injective ha.2).trans (FreeMonoid.of_injective ha.1).symm
    exact ⟨u, heq ▸ hu⟩

/-- One identity letter over $\{0, 1\}$ with designated letter `0` is a valid encoding. -/
example : LetterCode.IsValid ((2, 0, [idCode]) : LetterCode) := by
  refine ⟨by decide, fun c hc => ?_⟩
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨by decide, 1, idT, decode_idCode, sys_idT⟩

/-- The relation of the identity code relates `1` to itself. -/
theorem codeRelation_idCode : codeRelation 2 0 idCode [1] [1] := by
  refine ⟨by decide, 1, idT, decode_idCode, [1], [1], rfl, rfl, ?_⟩
  let x : ℕ → Fin 2 := fun i => [(1 : Fin 2)].getD i 0
  exact ⟨(x, x), ⟨fun _ => 0, rfl, fun i => tr_idT.mpr ⟨x i, rfl⟩⟩, ⟨by decide, fun _ => rfl⟩,
    ⟨by decide, fun _ => rfl⟩⟩

/-- With the accepting pair `(1, 1)`, the automaton whose one letter acts as the identity code
accepts the one-letter word. -/
example : (AutomatonCode.toAutomaton (((2, 0, [idCode]), [([1], [1])]) : AutomatonCode)).Accepts
    [0] :=
  ⟨[1], [1], ⟨[1], codeRelation_idCode, rfl⟩, List.mem_singleton_self _⟩

end CSLibExtTest.Computability.Automata.Transducers.SynchronousSubsequential
