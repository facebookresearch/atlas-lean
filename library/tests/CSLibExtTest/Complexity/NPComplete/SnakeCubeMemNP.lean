/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SnakeCubeMemNP

/-!
# SNAKE CUBE verifier tests
-/

namespace CSLibExtTest.Complexity.NPComplete.SnakeCubeMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.SnakeCube

example : snakeCubeDec ∈ Cslib.Complexity.NP := snakeCube_mem_NP

private abbrev Cert := List ((ℕ × ℕ × ℕ) × (ℕ × Bool) × (ℕ × Bool))

-- A straight cube enters and leaves through opposite faces; a turn cube needs two axes.
example : verify (bitEncode ((1, [false]) : SnakeCubeInstance),
    bitEncode ([((0, 0, 0), (0, true), (0, false))] : Cert)) = true := by decide +kernel

example : verify (bitEncode ((1, [true]) : SnakeCubeInstance),
    bitEncode ([((0, 0, 0), (0, true), (0, false))] : Cert)) = false := by decide +kernel

example : verify (bitEncode ((1, [true]) : SnakeCubeInstance),
    bitEncode ([((0, 0, 0), (0, true), (1, true))] : Cert)) = true := by decide +kernel

-- A Hamiltonian path of the `2 × 2 × 2` cube that turns at every cell.
private def tour : Cert :=
  [((0, 0, 0), (1, false), (0, true)), ((1, 0, 0), (0, false), (1, true)),
    ((1, 1, 0), (1, false), (0, false)), ((0, 1, 0), (0, true), (2, true)),
    ((0, 1, 1), (2, false), (0, true)), ((1, 1, 1), (0, false), (1, false)),
    ((1, 0, 1), (1, true), (0, false)), ((0, 0, 1), (0, true), (1, true))]

example : verify (bitEncode ((2, List.replicate 8 true) : SnakeCubeInstance), bitEncode tour) =
    true := by decide +kernel

-- The same folding does not fit a straight second cube.
example : verify (bitEncode ((2, true :: false :: List.replicate 6 true) : SnakeCubeInstance),
    bitEncode tour) = false := by decide +kernel

-- Dropping the last entry leaves a cell of the cube empty.
example : verify (bitEncode ((2, List.replicate 8 true) : SnakeCubeInstance),
    bitEncode (tour.take 7)) = false := by decide +kernel

-- Going around one face twice turns at every step but visits each of its cells twice.
private def twice : Cert :=
  [((0, 0, 0), (1, false), (0, true)), ((1, 0, 0), (0, false), (1, true)),
    ((1, 1, 0), (1, false), (0, false)), ((0, 1, 0), (0, true), (1, false)),
    ((0, 0, 0), (1, true), (0, true)), ((1, 0, 0), (0, false), (1, true)),
    ((1, 1, 0), (1, false), (0, false)), ((0, 1, 0), (0, true), (1, true))]

example : verify (bitEncode ((2, List.replicate 8 true) : SnakeCubeInstance), bitEncode twice) =
    false := by decide +kernel

-- A coordinate outside the cube is rejected.
example : verify (bitEncode ((1, [false]) : SnakeCubeInstance),
    bitEncode ([((0, 1, 0), (0, true), (0, false))] : Cert)) = false := by decide +kernel

-- Malformed instances and truncated certificates are rejected.
example : verify (bitEncode ((0, []) : SnakeCubeInstance), bitEncode ([] : Cert)) = false := by
  decide +kernel

example : verify (bitEncode ((1, [false]) : SnakeCubeInstance), [true]) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.SnakeCubeMemNP
