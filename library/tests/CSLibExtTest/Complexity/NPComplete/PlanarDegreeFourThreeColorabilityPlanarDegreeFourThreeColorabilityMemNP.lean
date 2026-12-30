/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorabilityPlanarDegreeFourThreeColorabilityMemNP

/-!
# Certificates for encoded instances

The same polynomial-time verifier characterizes colorability on well-formed graphs and
rejects all bounded witnesses when an edge occurs in both orientations.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PlanarDegreeFourThreeColorabilityPlanarDegreeFourThreeColorabilityMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorability

private def accepts (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (i : PlanarDegreeFourThreeColorabilityInstance) : Prop :=
  ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w) = true

example : ∃ p R, Cslib.Complexity.IsPolyTime R ∧
    (∀ i, WellFormed i → ((Graph i).Colorable 3 ↔ accepts p R i)) ∧
    ¬ accepts p R (3, [(0, 1), (1, 2), (1, 0)]) := by
  obtain ⟨p, R, poly, spec⟩ := planarDegreeFourThreeColorability_mem_NP
  have encoded (i : PlanarDegreeFourThreeColorabilityInstance) :
      WellFormed i ∧ (Graph i).Colorable 3 ↔ accepts p R i := by
    simpa only [planarDegreeFourThreeColorabilityDec, bitDecode_bitEncode, decide_eq_true_eq,
      accepts] using! spec (bitEncode i)
  refine ⟨p, R, poly, fun i hw => ?_, ?_⟩
  · simpa only [hw, true_and] using encoded i
  · intro h
    have hw := ((encoded _).mpr h).1
    exact (hw.1.2 (0, 1) (by simp)).2.2.2 (by simp)

end PlanarDegreeFourThreeColorabilityPlanarDegreeFourThreeColorabilityMemNP
end CSLibExtTest.Complexity.NPComplete
