/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.PolyTime

/-!
# Tests: the locality reduction is polynomial-time
-/

@[expose] public section

set_option autoImplicit false

namespace CslibTest.Complexity.Classes.QMA.LocalityReductionPolyTimeTests

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes (RatEnc)
open Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.LocalityReduction
open Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime

/-- Letters are encoded by their bit pairs, and decoding inverts encoding. -/
example : encString [(0, .X), (1, .Y), (2, .Z)] =
    [(0, true, false), (1, true, true), (2, false, true)] := rfl

example : decodeString [(0, true, false), (1, true, true), (2, false, true), (3, false, false)] =
    [(0, .X), (1, .Y), (2, .Z), (3, .Z)] := rfl

/-- The bit-flip parity at qubit $0$ of $X_0 Y_0$ is $0$; the phase-flip parity is $1$. -/
example : letterParity Prod.fst [(0, .X), (0, .Y)] 0 = false ∧
    letterParity Prod.snd [(0, .X), (0, .Y)] 0 = true := by decide

/-- The case form of the emitted qubits agrees with the original on small strings. -/
example : emitSitesAlt [(3, .X)] = (0, 3) ∧ emitSitesAlt [(0, .Y)] = (0, 1) ∧
    emitSitesAlt [(4, .Z), (2, .Y)] = (2, 4) ∧
    emitSitesAlt [(4, .Z), (2, .Y), (1, .X)] = (0, 1) := by decide

/-- Explicit positions of the pair terms of gadget $1$. -/
example : pairsListN 1 = [(1, []), (-1, [(3, .Z), (4, .Z)]), (1, []), (-1, [(3, .Z), (5, .Z)]),
    (1, []), (-1, [(4, .Z), (5, .Z)])] := rfl

example (H : PauliHam) : decodeHam (encHam H) = H := decodeHam_encHam H

example : IsPolyTime (fun p : ℕ × RatEnc × PauliHamEnc => reduceEnc p.1 p.2.1 p.2.2) :=
  isPolyTime_reduceEnc

end CslibTest.Complexity.Classes.QMA.LocalityReductionPolyTimeTests
