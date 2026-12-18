/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SixLetterDistanceThree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace SixLetterDistanceTest
open Cslib.CodingTheory.RestrictedHamming Finset

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private def e : Fin 6 ↪ F :=
  (Fin.castLEEmb (by decide : 6 ≤ 7)).trans (ZMod.finEquiv 7).toEquiv.toEmbedding
private def v : Fin 3 → Fin 2 → F := ![![1,0], ![0,1], ![-1,-1]]
private def C := univ.filter fun x ↦ check e v x = 0

-- This concrete restricted check gives exactly the six length-three constant words. A
-- single changed symbol changes the syndrome; two different constant words differ everywhere.
example : C.card = 6 ∧ (∀ x : Fin 3 → Fin 6, x ∈ C ↔ x 0 = x 1 ∧ x 1 = x 2) ∧
    (![2, 2, 2] : Fin 3 → Fin 6) ∈ C ∧ (![2, 3, 2] : Fin 3 → Fin 6) ∉ C ∧
    hammingDist (fun _ : Fin 3 ↦ (2 : Fin 6)) (fun _ ↦ (5 : Fin 6)) = 3 := by decide +kernel

-- Integral consequences of the two bounds at the first nontrivial full projective length.
example : ∃ C : Finset (Fin 8 → Fin 6), 34278 ≤ C.card ∧ C.card ≤ 40966 ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y := by
  obtain ⟨C, hd, hlo, hup⟩ := six_letters 2
  refine ⟨C, ?_, ?_, hd⟩ <;> norm_num at hlo hup <;> omega

end SixLetterDistanceTest
