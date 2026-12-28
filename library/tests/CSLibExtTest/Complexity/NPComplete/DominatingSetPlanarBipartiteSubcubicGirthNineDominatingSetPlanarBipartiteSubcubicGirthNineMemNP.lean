/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNineDominatingSetPlanarBipartiteSubcubicGirthNineMemNP

namespace CSLibExtTest.Complexity.NPComplete
namespace DominatingSetPlanarBipartiteSubcubicGirthNine

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNine

-- On every well-formed instance, the verifier characterizes feasibility alone.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ i : DominatingSetInstance,
      MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNine.WellFormed
        i → (DominatingSetFeasible i ↔ ∃ w : List Bool,
          w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w) = true) := by
  obtain ⟨p, R, hp, hr⟩ := dominatingSetPlanarBipartiteSubcubicGirthNine_mem_NP
  refine ⟨p, R, hp, fun i hi => ?_⟩
  simpa [dominatingSetPlanarBipartiteSubcubicGirthNineDec, bitDecode_bitEncode, hi] using
    hr (bitEncode i)

end DominatingSetPlanarBipartiteSubcubicGirthNine
end CSLibExtTest.Complexity.NPComplete
