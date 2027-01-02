/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ZeroForcingNumberHardness
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

namespace MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber

open Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec zeroForcingNumberDec :=
  satDec_polyManyOneRed_zeroForcingNumber

-- The empty graph with parameter zero is a yes-instance, unlike the sentinel parameter one.
example : zeroForcingNumberDec (convertGraph target (encodeKG 0 0 [])) = true := by
  rw [← convert_correct target rfl target_correct (by rfl), vertexCoverDec,
    kgDec_encodeKG_eq_true]
  exact ⟨rfl, ∅, rfl, fun i => Fin.elim0 i⟩

example : zeroForcingNumberDec (convertGraph target noKG) = false := by
  rw [noKG, ← convert_correct target rfl target_correct (by rfl)]
  exact vertexCoverDec_noKG

-- A single edge makes the zero vertex-cover budget insufficient.
example : zeroForcingNumberDec (convertGraph target (encodeKG 0 2 [true])) = false := by
  rw [← convert_correct target rfl target_correct (by rfl), Bool.eq_false_iff, ne_eq,
    vertexCoverDec, kgDec_encodeKG_eq_true]
  rintro ⟨_, C, hc, hC⟩
  have h := hC (v := 0) (w := 1) ⟨by decide, rfl⟩
  simp [Finset.card_eq_zero.mp hc] at h

end MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber
