/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespanHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.NPHard multiprocessorTaskOpenShopTreeReleaseMakespanDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_multiprocessorTaskOpenShopTreeReleaseMakespan

-- A single map must accept the empty conjunction and reject every undecodable SAT word.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multiprocessorTaskOpenShopTreeReleaseMakespanDec (f (encodeCNF [])) = true ∧
    ∀ x, decodeCNF x = none → multiprocessorTaskOpenShopTreeReleaseMakespanDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopTreeReleaseMakespan
  refine ⟨f, hf, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  rw [← h, satDec_encodeCNF]
  exact ⟨fun _ => false, by simp⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespan
