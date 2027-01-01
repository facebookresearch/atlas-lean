/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.UniformCircuits

/-! Tests for the evaluation of circuits in polynomial time and for the circuits of polynomial-time
maps. -/

open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding

-- Evaluation of a circuit that is given with its input.
example : PolyRaw fun p : List Bool × List (ℕ × ℕ × ℕ) => EvalCircuit p.1 p.2 :=
  UniformCircuits.polyRaw_evalCircuit .fst .snd

-- The bitwise complement has one circuit for each length `|a|` of its input.
example : ∃ circ : List Bool → List (ℕ × ℕ × ℕ), PolyRaw circ ∧ ∀ a x : List Bool,
    x.length = a.length → (x.map fun b => !b) <:+ EvalCircuit x (circ a) := by
  obtain ⟨circ, hc, h⟩ := UniformCircuits.exists_polyRaw_circuit
    (g := fun p : List Bool × List Bool => p.2.map fun b => !b)
    (.listMap (f := fun _ b => !b) .snd (.boolOp (fun b _ => !b) .snd .snd)) .id .id
  exact ⟨circ, hc, fun a x hx => h a x hx (by simpa using hx)⟩

-- The parameter may be of another type than the input, and the output of another length: here the
-- circuit of a natural number `n` appends the bit `n < 2` to two input bits.
example : ∃ circ : ℕ → List (ℕ × ℕ × ℕ), PolyRaw circ ∧ ∀ (n : ℕ) (x : List Bool),
    x.length = 2 → x ++ [decide (n < 2)] <:+ EvalCircuit x (circ n) := by
  obtain ⟨circ, hc, h⟩ := UniformCircuits.exists_polyRaw_circuit
    (g := fun p : ℕ × List Bool => p.2 ++ [decide (p.1 < 2)])
    (.append .snd (.singleton (.comp (.pair .fst (.const 2)) .natLt)))
    (p := fun _ => [false, false]) (r := fun _ => [false, false, false]) (.const _) (.const _)
  exact ⟨circ, hc, fun n x hx => h n x hx (by simp [hx])⟩
