/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespanHardness
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespanMultipurposeParallelTwoMachinesMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the SAT reduction to two-machine multipurpose scheduling -/

open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance MPMWellFormed IsMPMJobShopSchedule eligible opLength)
open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The image of [1, 0, 1] admits a schedule with the zero job inside a busy interval:
-- machine 1 runs job 0 from 0 to 2 and also takes job 1 at time 1.
example : multipurposeParallelTwoMachinesMakespanDec
    (bitEncode ((2, [[(2, [1, 2])], [(0, [1, 2])], [(2, [1, 2])]], 2) : MPMJobShopInstance)) =
      true := by
  simp only [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, fun o => if o.1.val = 2 then 2 else 1, fun o => if o.1.val = 1 then 1 else 0,
    ?_, ?_⟩
  · unfold WellFormed MPMWellFormed
    decide
  · unfold IsMPMJobShopSchedule eligible opLength
    decide
  · unfold opLength
    decide

-- The same map preserves satisfiability on all formulas and rejects all decoding failures.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, multipurposeParallelTwoMachinesMakespanDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    ∀ x, decodeCNF x = none → multipurposeParallelTwoMachinesMakespanDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeParallelTwoMachinesMakespan
  refine ⟨f, hf, fun φ => ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encodeCNF]
  · exact (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)

-- The reduction targets precisely the language of the independent membership proof.
example : NPComplete multipurposeParallelTwoMachinesMakespanDec :=
  NPComplete.mk multipurposeParallelTwoMachinesMakespan_mem_NP
    (NPHard.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeParallelTwoMachinesMakespan)
