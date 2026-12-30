/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.RootedTreeStorageAssignmentSatDecPolyManyOneRedRootedTreeStorageAssignment

/-! Check the reduction on satisfiable, contradictory and truncated inputs. -/

namespace CSLibExtTest.Complexity.NPComplete
namespace RootedTreeStorageAssignmentSatDecPolyManyOneRedRootedTreeStorageAssignment

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.RootedTreeStorageAssignment

private def positive : CNF := [[(2, true)], [(2, false), (4, true)]]

private def contradictory : CNF := [[(2, true)], [(2, false)]]

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      rootedTreeStorageAssignmentDec (f (encodeCNF positive)) = true ∧
      rootedTreeStorageAssignmentDec (f (encodeCNF contradictory)) = false ∧
      rootedTreeStorageAssignmentDec (f [true]) = false := by
  classical
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_rootedTreeStorageAssignment
  have hp : CNFSat positive := by
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [positive, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨2, true, by simp, rfl⟩
    · exact ⟨4, true, by simp, rfl⟩
  have hno : ¬CNFSat contradictory := by
    rintro ⟨v, hv⟩
    have forces (b : Bool) (hm : [(2, b)] ∈ contradictory) : v 2 = b := by
      obtain ⟨x, p, hx, hp⟩ := hv _ hm
      have he : (x, p) = (2, b) := List.mem_singleton.mp hx
      cases he
      exact hp
    have ha := forces true (by simp [contradictory])
    have hb := forces false (by simp [contradictory])
    simp [ha] at hb
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · exact (h _).symm.trans ((satDec_encodeCNF positive).mpr hp)
  · rw [← h, Bool.eq_false_iff]
    exact fun accepted => hno ((satDec_encodeCNF contradictory).mp accepted)
  · exact (h _).symm.trans (satDec_of_decodeCNF_eq_none rfl)

end RootedTreeStorageAssignmentSatDecPolyManyOneRedRootedTreeStorageAssignment
end CSLibExtTest.Complexity.NPComplete
