/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.ModularCircuitIdentity
import Mathlib.Tactic

open Cslib.Complexity.Algebraic.ModularCircuitIdentity Cslib.Complexity.Algebraic Finset

namespace MathlibExtTest.Complexity.ModularCircuitIdentity

/-- **Both failure mechanisms in one small circuit.** Use three shared-register gates to
compute $x^4-1$ by squaring twice and subtracting one. Choose $x$ from $\{1,2,3\}$ and the
modulus independently from $\{2,3,4,5\}$. All four moduli miss the integer root $x=1$.
The composite modulus four misses the nonzero value at three, but detects the nonzero value
at two. Exactly three of the twelve trials reject the identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.4, p. 41,
asks for modular identity testing; this finite example is supplied here. For x⁴−1, exactly 3/12
trials detect nonidentity, distinguishing an integer root from a composite divisor of a nonzero
value. -/
public theorem mixed_moduli :
    let c : StraightLineProgram ℤ (Fin 1) Unit 0 :=
      .step (.mul (.input 0) (.input 0)) <| .step (.mul (.node 0) (.node 0)) <|
        .step (.sub (.node 1) (.constant 1)) <| .ret fun _ ↦ .node 2
    accepts c (fun _ ↦ 3) 4 = true ∧ accepts c (fun _ ↦ 2) 4 = false ∧
      detection c {1,2,3} {2,3,4,5} = 1 / 4 := by
  intro c
  simp only [detection, accepts_run]
  decide +kernel

end MathlibExtTest.Complexity.ModularCircuitIdentity
