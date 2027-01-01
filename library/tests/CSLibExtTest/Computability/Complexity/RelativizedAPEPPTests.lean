/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.RelativizedAPEPP
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-! Tests for the explicit-construction classes relative to an oracle: decoding of gate-list
descriptions, the output of an oracle circuit, a member of the class for every oracle, and
reductions with an oracle to and from relations with few or no answers. -/

open Cslib.RelativizedAPEPP Cslib.Complexity.Classes Cslib.SearchProblemsWanted

/-- A circuit with two inputs and three outputs: the inputs in the other order, then the oracle on
the input string. -/
private def swapAndAsk : OracleCircuitDescription :=
  (2, [(0, [0]), (0, [1]), (6, [0, 1])], [1, 0, 2])

-- The description is well formed, and its output reads the gates in the listed order.
example : ∃ I, ofOracleDescription swapAndAsk = some I ∧ I.outputs.length = I.n + 1 :=
  ⟨⟨2, [.var 0, .var 1, .queryGate [0, 1]], [1, 0, 2]⟩, rfl, rfl⟩

example : OracleAvoidInstance.eval (fun q => q == [true, false])
    ⟨2, [.var 0, .var 1, .queryGate [0, 1]], [1, 0, 2]⟩ ![true, false] = [false, true, true] := rfl

-- An output position outside the circuit gives the value false.
example : OracleAvoidInstance.eval (fun _ => true) ⟨0, [.const true], [0, 1]⟩ ![] =
    [true, false] := rfl

-- An input gate must name an input, the other gates need the right number of positions, and other
-- operation codes describe no gate.
example : ofOracleDescription (2, [(0, [2])], [0]) = none := rfl

example : ofOracleDescription (2, [(4, [0])], [0]) = none := rfl

example : ofOracleDescription (2, [(1, []), (7, [])], [0]) = none := rfl

-- An oracle gate may have no argument.
example : ofOracleDescription (1, [(6, [])], [0]) = some ⟨1, [.queryGate []], [0]⟩ := rfl

-- The relation whose only answer is `1` belongs to the class for every oracle.
example (O : List Bool → Bool) : (fun _ y => y == [true] : SearchRel) ∈ APEPPWithOracle O :=
  ⟨fun _ => ⟨[true], rfl⟩, fun _ => (0, [(1, [])], [0]), fun _ => [true],
    Cslib.Complexity.isPolyTime_const _, Cslib.Complexity.isPolyTime_const _,
    fun _ => ⟨⟨0, [.const false], [0]⟩, rfl, rfl, fun _ _ _ => rfl⟩⟩

-- A relation without answers belongs to none of the classes, and it reduces to no total relation.
example (i : ℕ) : (fun _ _ => false : SearchRel) ∉ APEPPSigma i := by
  rintro ⟨L, -, h, -⟩
  obtain ⟨y, hy⟩ := h []
  exact Bool.false_ne_true hy

example (O : List Bool → Bool) (R : SearchRel) (hR : ∀ x, ∃ y, R x y = true) :
    ¬SearchRedWithOracle O (fun _ _ => false) R := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_answer hR []
  exact Bool.false_ne_true hy

-- A relation with a fixed answer reduces to every relation.
example (O : List Bool → Bool) (R : SearchRel) :
    SearchRedWithOracle O (fun _ y => y == [true]) R :=
  ⟨fun _ => [], fun _ => [true], isPolyTimeWithOracle_const O _, isPolyTimeWithOracle_const O _,
    fun _ _ _ => rfl⟩
