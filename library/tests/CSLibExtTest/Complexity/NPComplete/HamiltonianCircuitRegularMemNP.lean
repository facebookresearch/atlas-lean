/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularMemNP

/-!
# Tests for the regular Hamiltonian circuit verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitRegularMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance)

example (k : ℕ) (hk : 4 ≤ k) : hamiltonianCircuitRegularDec k ∈ Cslib.Complexity.NP :=
  hamiltonianCircuitRegular_mem_NP k hk

-- The complete graph on five vertices, with each edge listed once.
private abbrev clique : HamiltonianCycleUndirectedInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)])

private theorem accepts_iff (k : ℕ) (i : HamiltonianCycleUndirectedInstance) (U : List ℕ) :
    verify k (bitEncode i, bitEncode U) = true ↔ Passes k i U := by
  simp [verify, checkRaw_iff (bitDecode_bitEncode i) (bitDecode_bitEncode U) k]

example : verify 4 (bitEncode clique, bitEncode ([1, 2, 3, 4] : List ℕ)) = true := by
  rw [accepts_iff]
  unfold Passes
  decide +kernel

-- Same tour, but four neighbours are too few for the prescribed degree five.
example : verify 5 (bitEncode clique, bitEncode ([1, 2, 3, 4] : List ℕ)) ≠ true := by
  rw [Ne, accepts_iff]
  unfold Passes
  decide +kernel

-- Adding a diagonal to a square preserves the tour but violates regularity at its ends.
example : verify 2 (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0), (1, 3)]) :
    HamiltonianCycleUndirectedInstance), bitEncode ([1, 2, 3] : List ℕ)) ≠ true := by
  rw [Ne, accepts_iff]
  unfold Passes
  decide +kernel

-- A permutation of the square's vertices that uses a missing diagonal.
example : verify 2 (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0)]) :
    HamiltonianCycleUndirectedInstance), bitEncode ([1, 3, 2] : List ℕ)) ≠ true := by
  rw [Ne, accepts_iff]
  unfold Passes
  decide +kernel

-- Two different payloads denoting the same vertex must count as a repetition.
example : distinctFrames sameNat (delimit [false] ++ delimit [false, true]) = false := by
  decide +kernel

-- An unterminated frame cannot be an instance or a certificate.
example : verify 4 ([true], []) = false ∧ verify 4 (bitEncode clique, [true]) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitRegularMemNP
