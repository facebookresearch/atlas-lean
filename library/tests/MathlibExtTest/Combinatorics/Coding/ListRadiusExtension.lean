/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ListRadiusExtension
import Mathlib.Tactic

namespace ListRadiusExtensionTest

open MathlibExt.Combinatorics.Coding.ListDecoding Finset

private abbrev W := Fin 3 → Bool
private def rep (b : Bool) : W := fun _ ↦ b
private def C : Finset W := {rep false, rep true}
private def D (y : W) := C.filter fun w ↦ hammingDist y w ≤ 1
private def y : W := ![false, false, true]

-- Unique radius-one decoding of 001 gets only 000. Nearby-center decoding also returns 111,
-- which is at distance two. The several centers returning 000 do not duplicate its list entry.
example : D y = {rep false} ∧ (Hamming.ball y 1).biUnion D = C := by decide +kernel

example (z : W) : (Hamming.ball z 1).biUnion D = C.filter fun w ↦ hammingDist z w ≤ 2 :=
  union_nearby_lists C 1 1 D (fun _ _ ↦ mem_filter) z

-- For the full four-bit code and an exact-symbol decoder the one-call-per-center bound
-- is attained: there are 1+4+6 eligible outputs when the new radius is two.
example : IsListDecodable (univ : Finset (Fin 4 → Bool)) 2 11 ∧
    ¬IsListDecodable (univ : Finset (Fin 4 → Bool)) 2 10 := by
  constructor
  · have h : IsListDecodable (univ : Finset (Fin 4 → Bool)) 0 1 := by
      unfold IsListDecodable; decide +kernel
    have hc : (∑ j ∈ range 3, Nat.choose 4 j) = 11 := by decide
    simpa [hc] using h.add_radius 2
  · intro h
    have hh := h (fun _ ↦ false)
    have hc : (univ.filter fun w : Fin 4 → Bool ↦ hammingDist (fun _ ↦ false) w ≤ 2).card = 11 := by
      decide +kernel
    omega

end ListRadiusExtensionTest
