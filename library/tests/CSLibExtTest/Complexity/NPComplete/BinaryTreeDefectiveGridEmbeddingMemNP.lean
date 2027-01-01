/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbeddingMemNP
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbedding

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private def clean : I := ((2, [(0, 1)]), [[false, false]], [])
private def direct : Cert := ([(0, 0), (0, 1)], [[(0, 0), (0, 1)]])

-- Both vertices are leaves, and their only edge takes one horizontal step.
example : Check clean direct := by
  unfold Check clean direct
  refine ⟨by unfold Grid; decide, ?_, rfl, rfl, by unfold Fits; decide,
    by unfold Fits; decide, by decide, ?_, by decide, by decide, by decide⟩
  · change Degrees 2 [(0, 1)]
    intro v
    left
    apply Set.ncard_eq_one.mpr
    fin_cases v
    · refine ⟨1, ?_⟩
      ext w
      fin_cases w <;> simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    · refine ⟨0, ?_⟩
      ext w
      fin_cases w <;> simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  · intro j u v he
    fin_cases j
    simp only [List.get, Prod.mk.injEq] at he
    have hu : u = 0 := Fin.ext he.1
    have hv : v = 1 := Fin.ext he.2
    subst u v
    exact List.isChainFromTo_pair_iff.mpr ⟨by unfold Step; decide, rfl, rfl⟩

-- A singleton path cannot justify assigning the same point to both vertices.
example : ¬ Check clean ([(0, 0), (0, 0)], [[(0, 0)]]) := by
  rintro ⟨_, _, _, _, _, _, hd, _⟩
  exact (by decide : ¬ ([(0, 0), (0, 0)] : List Point).Nodup) hd

-- The same route fails if its only segment is faulty.
example : ¬ Check ((2, [(0, 1)]), [[false, false]], [((0, 0), (0, 1))]) direct := by
  unfold direct
  rintro ⟨_, _, _, _, _, _, _, hc, _⟩
  have hs := (List.isChainFromTo_pair_iff.mp (hc 0 0 1 rfl)).1
  exact hs.2.2.2 (.inl (by decide))

-- Accepting callbacks isolate the decoding and budget checks of the outer verifier.
private noncomputable def accepts (t w : Bits) : Bool :=
  verify 1 (fun _ => true) (fun _ => true) (bitEncode clean, delimit t ++ w)

example : accepts [true] (bitEncode direct) = true := by
  simp [accepts, verify, bitDecode_bitEncode]

example : accepts [true, false] (bitEncode direct) = false := by
  simp [accepts, verify, bitDecode_bitEncode]

example : accepts [true] [true] = false := by
  have bad : bitDecode (α := Cert) [true] = none := rfl
  simp [accepts, verify, bitDecode_bitEncode, bad]

end MetaMathlibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbedding
