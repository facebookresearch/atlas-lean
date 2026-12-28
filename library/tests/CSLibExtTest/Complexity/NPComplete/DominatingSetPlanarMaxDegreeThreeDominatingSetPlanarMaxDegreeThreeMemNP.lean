/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import CSLibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThreeDominatingSetPlanarMaxDegreeThreeMemNP

/-!
# Certificate checks for planar subcubic dominating set

A single polynomial-time verifier characterizes feasibility on well-formed inputs and
rejects every bounded witness on undecodable strings.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace DominatingSetPlanarMaxDegreeThreeDominatingSetPlanarMaxDegreeThreeMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open DominatingSet (DominatingSetInstance DominatingSetFeasible)
open DominatingSetPlanarMaxDegreeThree

example :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
      (∀ i : DominatingSetInstance, WellFormed i →
        (DominatingSetFeasible i ↔ ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧
          R (bitEncode i, w) = true)) ∧
      ∀ x : List Bool, bitDecode (α := DominatingSetInstance) x = none →
        ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hp, spec⟩ := dominatingSetPlanarMaxDegreeThree_mem_NP
  refine ⟨p, R, hp, ?_, ?_⟩
  · intro i hi
    simpa [dominatingSetPlanarMaxDegreeThreeDec, bitDecode_bitEncode, hi] using
      spec (bitEncode i)
  · intro x hx w hw
    apply Bool.eq_false_iff.mpr
    intro hr
    have yes := (spec x).mpr ⟨w, hw, hr⟩
    simp [dominatingSetPlanarMaxDegreeThreeDec, hx] at yes

end DominatingSetPlanarMaxDegreeThreeDominatingSetPlanarMaxDegreeThreeMemNP
end CSLibExtTest.Complexity.NPComplete
