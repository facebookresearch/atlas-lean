/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsMultiprocessorTaskOpenShopThreeJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

-- The new reduction and the existing verifier concern exactly the same language.
example : Cslib.Complexity.NPComplete multiprocessorTaskOpenShopThreeJobsDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskOpenShopThreeJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskOpenShopThreeJobs)

-- The same map handles a unit clause, an empty clause and a truncated formula header.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multiprocessorTaskOpenShopThreeJobsDec (f (encodeCNF [[(0, true)]])) = true ∧
    multiprocessorTaskOpenShopThreeJobsDec (f (encodeCNF [[]])) = false ∧
    multiprocessorTaskOpenShopThreeJobsDec (f [true]) = false := by
  obtain ⟨f, hf, correct⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopThreeJobs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← correct, satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨0, true, by simp, rfl⟩
  · rw [← correct, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, h⟩
    simpa using h [] (by simp)
  · rw [← correct]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs
