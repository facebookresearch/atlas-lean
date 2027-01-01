/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AchromaticNumberCographsMemNP
import CSLibExt.Complexity.NPComplete.GraphHomomorphismIdentificationMemNP

/-! # Tests of the sparse complete coloring verifier and the cograph restriction -/

namespace CSLibExtTest.Complexity.NPComplete.AchromaticNumberCographsMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open AchromaticNumber (AchromaticNumberInstance)
open AchromaticNumberCographs (verify achromaticNumberCographsDec)

private def check (i : AchromaticNumberInstance) (q : ℕ) (C : List (ℕ × ℕ)) :=
  verify (bitEncode i, bitEncode (q, C))

-- The triangle uses more colors than requested; zero occurs on both sides of a pair.
example : check (3, [(0, 1), (1, 2), (2, 0)], 2) 3 [(0, 1), (1, 2), (2, 0)] = true := by
  decide

-- Isolated vertices need no entries, but at least one vertex must use the sole color.
example : check (1024, [], 1) 1 [] = true := by decide
example : check (0, [], 1) 1 [] = false := by decide
example : check (1, [], 0) 1 [] = false := by decide
example : check (1, [], 2) 1 [] = false := by decide

-- Color 1 is missing, or all three colors occur but the pair {1, 2} is missing.
example : check (2, [(0, 1)], 3) 3 [(0, 2)] = false := by decide
example : check (3, [(0, 1), (0, 2)], 3) 3 [(0, 1), (0, 2)] = false := by decide

-- A shared endpoint has inconsistent colors; a reversed edge is repeated.
example : check (3, [(0, 1), (1, 2)], 2) 2 [(0, 1), (0, 1)] = false := by decide
example : check (2, [(0, 1), (1, 0)], 2) 2 [(0, 1), (1, 0)] = false := by decide

-- Malformed instance or certificate.
example : verify ([], bitEncode (1, ([] : List (ℕ × ℕ)))) = false := by decide
example : verify (bitEncode ((1, [], 1) : AchromaticNumberInstance), []) = false := by decide

-- A path has a complete coloring, but the decision problem rejects the induced path itself.
private def path : AchromaticNumberInstance := (4, [(0, 1), (1, 2), (2, 3)], 2)

example : check path 2 [(0, 1), (1, 0), (0, 1)] = true := by decide

example : achromaticNumberCographsDec (bitEncode path) = false := by
  classical
  simp only [achromaticNumberCographsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h, -⟩, -⟩
  apply h
  refine ⟨⟨Function.Embedding.refl (Fin 4), ?_⟩⟩
  change ∀ {a b : Fin 4}, (Cslib.Complexity.Karp.edgeGraph 4 path.2.1).Adj a b ↔
    (SimpleGraph.pathGraph 4).Adj a b
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

end CSLibExtTest.Complexity.NPComplete.AchromaticNumberCographsMemNP
