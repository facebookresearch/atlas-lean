/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.PerfectPhylogenyPartition
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect

/-! The same polynomial-time map handles repeated entries, zero, an unattainable target
and a string missing the target frame. -/

open Cslib.Complexity.Karp
open Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
open MetaMathlibExt.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    twoStateTwoSampleDec (f (encodeSS [0, 4, 4] 8)) = true ∧
    twoStateTwoSampleDec (f (encodeSS [] 0)) = true ∧
    twoStateTwoSampleDec (f noSS) = false ∧ twoStateTwoSampleDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := subsetSumDec_polyManyOneRed_twoStateTwoSampleDec
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, ← h, subsetSumDec_encodeSS_eq_true, subsetSumDec_encodeSS_eq_true,
    subsetSumDec_noSS]
  refine ⟨⟨[4, 4], (List.Sublist.refl _).cons 0, rfl⟩, ⟨[], .slnil, rfl⟩, rfl, ?_⟩
  classical
  rw [Bool.eq_false_iff, ne_eq, subsetSumDec, decide_eq_true_eq]
  rintro ⟨as, t, he, _⟩
  have := congrArg List.length he
  simp [encodeSS, MetaMathlibExt.BitstringEncoding.length_delimit] at this
