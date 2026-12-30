/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BkVPGRecognitionBkVPGRecognitionMemNP
import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction from SAT to B_k-VPG recognition

With membership in NP, the reduction makes the problem NP-complete for every `k`. Its map keeps the
answer on a satisfiable formula, on an unsatisfiable one and on a bit string that is no formula.
-/

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

example (k : ℕ) : NPComplete (bkVPGRecognitionDec k) :=
  ⟨bkVPGRecognition_mem_NP k,
    NPHard.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_bkVPGRecognition k)⟩

-- The empty formula goes to a `B_k`-VPG graph; an empty clause and a truncated code do not.
example (k : ℕ) : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    bkVPGRecognitionDec k (f (encodeCNF [])) = true ∧
    bkVPGRecognitionDec k (f (encodeCNF [[]])) = false ∧
    bkVPGRecognitionDec k (f [true, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_bkVPGRecognition k
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, ha⟩
    simpa using ha [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
