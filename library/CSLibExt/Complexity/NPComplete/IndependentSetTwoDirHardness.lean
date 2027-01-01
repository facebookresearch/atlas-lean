/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetTwoDirDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import
  CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGSatDecPolyManyOneRedIndependentSetBZeroCPG
import CSLibExt.Complexity.NPComplete.TwoDirRecognitionMemNP

/-!
# SAT reduces to independent set on 2-DIR graphs

The reduction to B₀-CPG graphs produces a well-formed instance even for a negative answer,
unless it returns the empty string. On this range, allowing arbitrary intersections of
axis-parallel segments preserves both answers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir

/-- **SAT reduces to INDEPENDENT SET on 2-DIR graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kratochvíl and Nešetřil (1990), Theorem 1; ISGCI
(`gc_864`); Garey and Johnson (1979), [GT20] (parent problem). -/
public theorem satDec_polyManyOneRed_independentSetTwoDir :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetTwoDirDec := by
  obtain ⟨f, hf, h, range⟩ := IndependentSetBZeroCPG.exists_sat_reduction
  refine ⟨f, hf, fun x => ?_⟩
  rw [h x]
  rcases range x with he | ⟨i, hi, he⟩
  · rw [he]
    rfl
  · obtain ⟨P, hp, _, adj⟩ := hi.2.1
    have hw : WellFormed i :=
      ⟨hi.1, TwoDirRecognition.isTwoDir_of_gridSegments P hp adj, hi.2.2⟩
    rw [he, Bool.eq_iff_iff]
    simp only [IndependentSetBZeroCPG.independentSetBZeroCPGDec, independentSetTwoDirDec,
      BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq, hi, hw, true_and]
    rfl

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir
