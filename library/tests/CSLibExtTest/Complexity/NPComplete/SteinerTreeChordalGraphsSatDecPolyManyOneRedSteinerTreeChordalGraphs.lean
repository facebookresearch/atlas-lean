/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
 CSLibExt.Complexity.NPComplete.SteinerTreeChordalGraphsSatDecPolyManyOneRedSteinerTreeChordalGraphs
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete

namespace SteinerTreeChordalGraphsSatDecPolyManyOneRedSteinerTreeChordalGraphs

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalGraphs

example : ∃ reduce : List Bool → List Bool,
    steinerTreeChordalGraphsDec (reduce (encodeCNF [[(0, true), (1, true)], [(0, false)]])) =
      true ∧
    steinerTreeChordalGraphsDec (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    steinerTreeChordalGraphsDec (reduce [true]) = false := by
  obtain ⟨reduce, _, h⟩ := satDec_polyManyOneRed_steinerTreeChordalGraphs
  refine ⟨reduce, (h _).symm.trans ?_, (h _).symm.trans ?_, (h _).symm.trans ?_⟩
  · rw [satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), ?_⟩
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC
    · exact ⟨1, true, by simp, rfl⟩
    · obtain rfl := List.mem_singleton.mp hC
      exact ⟨0, false, by simp, rfl⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have hp := ha [(0, true)] (by simp)
    have hn := ha [(0, false)] (by simp)
    simp at hp hn
    grind
  · exact satDec_of_decodeCNF_eq_none (by decide)

end SteinerTreeChordalGraphsSatDecPolyManyOneRedSteinerTreeChordalGraphs

end CSLibExtTest.Complexity.NPComplete
