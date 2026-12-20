/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FiniteCircuitFooling
import Mathlib.Tactic.NormNum

/-!
# Fooling depends on the test class

Repeat one seed bit twice. Each coordinate test sees a fair bit, but one gate testing equality
of the coordinates recognizes the entire image. Separately the existence theorem applies with
actual stretch, without identifying a good table.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace FiniteCircuitFoolingTest

open Finset MathlibExt.Complexity.FiniteCircuitFooling

/-- **A single equality gate.** With two input wires and one gate, its truth table compares
the two inputs and the chosen output wire is the appended gate, not either input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The proposition concerns bounded circuits; this two-wire
equality gate is a test of the chosen circuit semantics, not a source example. -/
@[expose] def equalGate : Description 2 :=
  ⟨1, (fun i ↦ (fun z ↦ z.1 == z.2, ⟨0,by omega⟩, ⟨1,by omega⟩)), 2⟩

/-- **A table fooled by projections but caught by equality.** With one fair seed bit and two
identical output bits, each individual bit test has the correct uniform acceptance. The equality
gate accepts every generated word but only half of uniformly random two-bit words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The source requires fooling every bounded test; this
repeated-bit example separates projection tests from an equality gate. -/
theorem repeat_bit : let G := fun (s : Fin 1 → Bool) (_ : Fin 2) ↦ s 0
    (∀ i : Fin 2, acceptance ((fun x ↦ x i) ∘ G) = acceptance (fun x : Fin 2 → Bool ↦ x i)) ∧
      acceptance (evaluate 2 equalGate ∘ G) = 1 ∧ acceptance (evaluate 2 equalGate) = 1/2 := by
  intro G
  have h1 (i : Fin 2) : #{s : Fin 1 → Bool | G s i = true} = 1 := by dsimp [G]; decide +kernel
  have h2 : ∀ i : Fin 2, #{s : Fin 2 → Bool | s i = true} = 2 := by decide +kernel
  have h3 : #{s : Fin 1 → Bool | evaluate 2 equalGate (G s) = true} = 2 := by
    dsimp [G]; decide +kernel
  have h4 : #{s : Fin 2 → Bool | evaluate 2 equalGate s = true} = 2 := by decide +kernel
  constructor
  · intro i; simp only [acceptance, Function.comp_apply, h1, h2]; norm_num
  · simp only [acceptance, Function.comp_apply, h3, h4]; norm_num

-- At 128 output bits and error 1/4 the sufficient seed length is 24, strictly below 128.
example : ∃ G : (Fin 24 → Bool) → Fin 128 → Bool, ∀ c : Description 128,
    |acceptance (evaluate 128 c ∘ G) - acceptance (evaluate 128 c)| ≤ 1/4 := by
  exact exists_table 128 8 2 (by norm_num) (by decide) (by norm_num)

end FiniteCircuitFoolingTest
