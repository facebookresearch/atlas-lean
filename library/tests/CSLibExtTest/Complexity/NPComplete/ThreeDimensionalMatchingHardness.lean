/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatchingHardness
import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatching.Internal.UnaryEmitter
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for SAT reduction to 3-DIMENSIONAL MATCHING -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Internal

-- Exact statement of the retired `theorem_wanted`.
example :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeDimensionalMatchingDec :=
  satDec_polyManyOneRed_threeDimensionalMatching

-- Corollary: 3-DIMENSIONAL MATCHING is NP-hard via Cook-Levin.
example : Cslib.Complexity.NPHard threeDimensionalMatchingDec := fun L hL => by
  obtain ⟨f, hf, hfeq⟩ := Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL
  obtain ⟨g, hg, hgeq⟩ := satDec_polyManyOneRed_threeDimensionalMatching
  exact ⟨g ∘ f, hf.comp hg, fun x => (hfeq x).trans (hgeq (f x))⟩

-- Unary-to-binary converter agrees with canonical `bitEncode` on concrete instances.
example :
    unaryInstToBin (uInst (2, [(0, 0, 0), (1, 1, 1)])) =
      bitEncode ((2, [(0, 0, 0), (1, 1, 1)]) : ThreeDimensionalMatchingInstance) :=
  unaryInstToBin_uInst _

example :
    bitDecode (α := ThreeDimensionalMatchingInstance)
      (unaryInstToBin (uInst (1, [(0, 0, 0)]))) = some (1, [(0, 0, 0)]) := by
  rw [unaryInstToBin_uInst, bitDecode_bitEncode]

-- Unary multiplication and affine grid emitter agree with their specifications.
example :
    mulUnary (List.replicate 2 true ++ false :: (List.replicate 3 true ++ [false])) =
      List.replicate 6 true :=
  mulUnary_eq 2 3

example :
    gridEmit (K := 0) (by omega) (fun _ => (1, 2, 1))
      (List.replicate 1 true ++ false :: (List.replicate 2 true ++ false ::
        (List.replicate 2 true ++ [false]))) =
      gridOut (K := 0) (fun _ => (1, 2, 1)) 1 2 2 :=
  gridEmit_eq (K := 0) (by omega) (fun _ => (1, 2, 1)) 1 2 2

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching
