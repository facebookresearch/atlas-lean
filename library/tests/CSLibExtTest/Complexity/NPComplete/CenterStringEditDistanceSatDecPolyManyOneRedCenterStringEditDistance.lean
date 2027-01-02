/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
 CSLibExt.Complexity.NPComplete.CenterStringEditDistanceSatDecPolyManyOneRedCenterStringEditDistance
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete
namespace CenterStringEditDistanceSatDecPolyManyOneRedCenterStringEditDistance

open MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary

-- A single reduction recognizes satisfiable formulas and rejects malformed encodings.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ φ : CNF, centerStringEditDistanceDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    (∀ x, decodeCNF x = none → centerStringEditDistanceDec (f x) = false) := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_centerStringEditDistance
  refine ⟨f, hf, ?_, ?_⟩
  · intro φ
    rw [← h]
    exact satDec_encodeCNF φ
  · intro x hx
    exact (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)

end CenterStringEditDistanceSatDecPolyManyOneRedCenterStringEditDistance
end CSLibExtTest.Complexity.NPComplete
