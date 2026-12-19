/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.FoldingListTransfer
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory.FoldedReedSolomon MathlibExt.Combinatorics.Coding.ListDecoding
open Finset

private abbrev F := ZMod 2
private def z : Fin 4 → F := 0
private def a : Fin 4 → F := ![1, 1, 0, 0]
private def b : Fin 4 → F := ![1, 0, 1, 0]

-- The two nonzero words both have scalar weight two. When folded into pairs,
-- one lies at block distance one from zero and the other at block distance two.
example : hammingDist z a = 2 ∧ hammingDist z b = 2 ∧
    hammingDist (foldWord (n := 2) (s := 2) z) (foldWord a) = 1 ∧
    hammingDist (foldWord (n := 2) (s := 2) z) (foldWord b) = 2 := by decide +kernel

-- The scalar decoder list can contain a spurious folded candidate, but the actual
-- folded list cannot be larger than the scalar list-size guarantee.
example {L : ℕ} (h : IsListDecodable ({z, a, b} : Finset (Fin 4 → F)) 2 L) :
    IsListDecodable (({z, a, b} : Finset (Fin 4 → F)).image (foldWord (n := 2) (s := 2))) 1 L :=
  isListDecodable_fold (e := 1) (m := 2) h
