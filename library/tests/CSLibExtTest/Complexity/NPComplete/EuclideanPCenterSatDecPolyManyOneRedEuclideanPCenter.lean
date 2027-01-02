/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EuclideanPCenterSatDecPolyManyOneRedEuclideanPCenter

import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.EuclideanPCenterSatDecPolyManyOneRedEuclideanPCenter

open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.EuclideanPCenter
  (euclideanPCenterDec satDec_polyManyOneRed_euclideanPCenter)

/-- Test one reduction on satisfiable, contradictory, and truncated SAT inputs. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    euclideanPCenterDec (f (encodeCNF [[(1, true)], [(1, false), (3, true)]])) = true ∧
    euclideanPCenterDec (f (encodeCNF [[(1, true)], [(1, false), (3, true)], [(3, false)]])) =
      false ∧
    euclideanPCenterDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_euclideanPCenter
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    simp
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
    grind
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.EuclideanPCenterSatDecPolyManyOneRedEuclideanPCenter
