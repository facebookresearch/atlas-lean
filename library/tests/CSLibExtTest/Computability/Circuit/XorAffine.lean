/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.XorAffine
import Mathlib.Data.Fin.VecNotation

/-! Tests for the affine normal form, the input-arity boundary, and simultaneous NAND simulation. -/

namespace Cslib.Circuits.XorCirc

-- The empty dot product leaves either bias bit intact, even with no input wires.
example (b : Bool) : ∃ c : Circuit signature 0 1, c.Computes interpretation (single fun _ => b) :=
  (exists_circuit_iff_isAffine _).2 ⟨b, 0, by simp⟩

-- The middle bit is ignored, and the nonzero bias complements the parity of the outer bits.
example : ∃ c : Circuit signature 3 1,
    c.Computes interpretation (single fun x => !(x 0 ^^ x 2)) := by
  apply (exists_circuit_iff_isAffine _).2
  exact ⟨true, ![true, false, true], by decide +kernel⟩

local notation "Nand" => (Signature.mk Unit (fun _ => 2))

-- With no inputs, even the first binary NAND gate would need a nonexistent wire.
example : ¬ Nonempty (Circuit Nand 0 1) := by
  rintro ⟨c⟩
  have noWire {k : ℕ} (p : Program Nand 0 k) : Wire 0 k → False := by
    induction p with
    | empty => rintro (i | i) <;> exact Fin.elim0 i
    | gate p line ih => exact fun _ => ih (line.wires 0)
  exact noWire c.program (c.outputs 0)

-- All three operations can be exposed as different outputs of a single circuit.
private def threeOutputs : Circuit signature 2 3 :=
  let p : Program signature 2 1 := .gate .empty ⟨some true, Fin.elim0⟩
  let q := p.gate ⟨some false, Fin.elim0⟩
  ⟨q.gate ⟨none, Wire.input⟩, fun j => .gate j⟩

example : ∃ d : Circuit Nand 2 3,
    d.Computes (fun _ x => !(x 0 && x 1)) (fun x => ![true, false, x 0 ^^ x 1]) := by
  obtain ⟨d, hd⟩ := exists_nand_simulation (by decide) threeOutputs
  have h : threeOutputs.Computes interpretation (fun x => ![true, false, x 0 ^^ x 1]) := by
    unfold Circuit.Computes
    decide +kernel
  exact ⟨d, fun x => (hd x).trans (h x)⟩

-- A putative XOR circuit for AND would supply affine coefficients for its truth table.
example : ¬ ∃ c : Circuit signature 2 1, c.Computes interpretation (single fun x => x 0 && x 1) :=
  not_isAffine_nand_and.2 ∘ (exists_circuit_iff_isAffine _).mp

end Cslib.Circuits.XorCirc
