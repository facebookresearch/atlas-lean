/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Computability.DFA

/-!
# Positive and negative samples for DFA inference

The sample model and binary decision language are shared by the two complexity obligations.
The binary case specializes the general alphabet size to two; the state count is exact since
unused states may be added.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete

namespace MinimumInferredFiniteStateAutomaton

/-- An instance: alphabet size `m` (letters `Fin m`), the strings `S` to accept, the strings
`T` to reject, and the state count `K`. -/
abbrev MinimumInferredFiniteStateAutomatonInstance :=
  ℕ × List (List ℕ) × List (List ℕ) × ℕ

/-- Well-formedness of an instance: every letter of every string in `S` and `T` is below `m`,
and `K` is positive. -/
def WellFormed (i : MinimumInferredFiniteStateAutomatonInstance) : Prop :=
  (∀ w ∈ i.2.1, ∀ a ∈ w, a < i.1) ∧ (∀ w ∈ i.2.2.1, ∀ a ∈ w, a < i.1) ∧ 0 < i.2.2.2

/-- Some `DFA` with `K` states accepts every string of `S` and rejects every string of `T`. -/
def MinimumInferredFiniteStateAutomatonFeasible
    (i : MinimumInferredFiniteStateAutomatonInstance) : Prop :=
  ∃ A : DFA (Fin i.1) (Fin i.2.2.2),
    (∀ w : List (Fin i.1), w.map Fin.val ∈ i.2.1 → w ∈ A.accepts) ∧
      ∀ w : List (Fin i.1), w.map Fin.val ∈ i.2.2.1 → w ∉ A.accepts

end MinimumInferredFiniteStateAutomaton

namespace ConsistentFiniteAutomatonBinary

open MinimumInferredFiniteStateAutomaton

/-- An instance: the strings `P` to accept and `N` to reject, as lists of letters `0` and `1`,
and the state bound `K`. -/
abbrev ConsistentFiniteAutomatonBinaryInstance := List (List ℕ) × List (List ℕ) × ℕ

/-- The MINIMUM INFERRED FINITE STATE AUTOMATON instance with alphabet `{0, 1}` and the same
`P`, `N` and `K`. -/
abbrev withBinaryAlphabet (i : ConsistentFiniteAutomatonBinaryInstance) :
    MinimumInferredFiniteStateAutomatonInstance :=
  (2, i.1, i.2.1, i.2.2)

open Classical in
/-- CONSISTENT FINITE AUTOMATON over a binary alphabet as a decision problem over bitstrings. -/
noncomputable def consistentFiniteAutomatonBinaryDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConsistentFiniteAutomatonBinaryInstance) x with
  | some i => decide (WellFormed (withBinaryAlphabet i) ∧
      MinimumInferredFiniteStateAutomatonFeasible (withBinaryAlphabet i))
  | none => false

end ConsistentFiniteAutomatonBinary

end MetaMathlibExt.Complexity.NPComplete
