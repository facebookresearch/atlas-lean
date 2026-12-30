/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetThicknessDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarHardness

/-!
# SAT reduces to INDEPENDENT SET on graphs of bounded thickness

The reduction to cubic planar graphs always produces a well-formed instance, even when SAT
rejects its input. We keep that encoding unchanged: one planar layer suffices, and the
independent set question is identical. On arbitrary graphs the languages can disagree, since
only the first requires cubicity.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetThickness

open MetaMathlibExt.BitstringEncoding

/-- **SAT reduces to INDEPENDENT SET on graphs of thickness at most `k` for every fixed `k ≥ 1`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT20], comment; Garey, Johnson
and Stockmeyer (1976); Johnson (1985), Table 1. -/
public theorem satDec_polyManyOneRed_independentSetThickness (k : ℕ) (_hk : 1 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (independentSetThicknessDec k) := by
  apply IndependentSetCubicPlanar.satDec_polyManyOneRed_of_agree
  intro i hi
  have hw : WellFormed k i :=
    ⟨hi.1, GraphThickness.GraphThicknessFeasible.of_isPlanar _hk hi.2.2.1, hi.2.2.2⟩
  rw [Bool.eq_iff_iff]
  simp only [IndependentSetCubicPlanar.independentSetCubicPlanarDec, independentSetThicknessDec,
    bitDecode_bitEncode, decide_eq_true_eq, hi, hw, true_and]
  exact Iff.rfl

end MetaMathlibExt.Complexity.NPComplete.IndependentSetThickness
