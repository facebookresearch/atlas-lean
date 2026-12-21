/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedMemNP

/-!
# Certificate tests for HAMILTONIAN CIRCUIT on locally connected graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected

open MetaMathlibExt BitstringEncoding

private def triangle : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]
private def square : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0)]

-- Check the inputs and witness payloads passed to the two component verifiers, without
-- depending on their private certificate formats.
private def pathFixture (q : List Bool × List Bool) : Bool :=
  q == (bitEncode (3, triangle, 2, 0), bitEncode ([2, 1, 0] : List ℕ)) ||
    q == (bitEncode (4, square, 3, 0), bitEncode ([3, 2, 1, 0] : List ℕ))

private def cliqueFixture (q : List Bool × List Bool) : Bool :=
  q == (bitEncode (3, triangle, 3), [true])

private def check (x w : List Bool) : Bool :=
  verify (fun _ => 100) (fun _ => 100) pathFixture cliqueFixture (x, w)

private def witness (j : ℕ) (path : List ℕ) : List Bool :=
  delimit (bitEncode j) ++ (delimit (bitEncode path) ++ [true])

-- Edge (2, 0) supplies the endpoints for the path verifier on the triangle.
example : check (bitEncode (3, triangle)) (witness 2 [2, 1, 0]) = true := by decide +kernel

-- Edge (0, 1) supplies the wrong endpoints for this path certificate.
example : check (bitEncode (3, triangle)) (witness 0 [2, 1, 0]) = false := by decide +kernel

-- An out-of-range edge index is rejected even if both component checks return true.
example : verify (fun _ => 100) (fun _ => 100) (fun _ => true) (fun _ => true)
    (bitEncode (3, triangle), witness 3 [2, 1, 0]) = false := by decide +kernel

-- The path fixture accepts the square, but the local connectivity fixture rejects it.
example : check (bitEncode (4, square)) (witness 3 [3, 2, 1, 0]) = false := by decide +kernel

example : check [] (witness 2 [2, 1, 0]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected
