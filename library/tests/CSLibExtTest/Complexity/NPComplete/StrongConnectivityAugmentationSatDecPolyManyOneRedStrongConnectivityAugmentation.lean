/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationSatDecPolyManyOneRedStrongConnectivityAugmentation
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Tactic.FinCases

/-!
# Strong connectivity augmentation checks

The reduction implies NP-hardness. Concrete examples check a cyclic augmentation and reject a
malformed weight matrix.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace StrongConnectivityAugmentationSatDecPolyManyOneRedStrongConnectivityAugmentation

open MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation

example : Cslib.Complexity.NPHard strongConnectivityAugmentationDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_strongConnectivityAugmentation

example : StrongConnectivityAugmentationFeasible
    ((3, [], [[2, 1, 2], [2, 2, 1], [1, 2, 2]], 3) :
      StrongConnectivityAugmentationInstance) := by
  refine ⟨[(0, 1), (1, 2), (2, 0)], by decide, by decide, ?_⟩
  have r01 : Relation.ReflTransGen (arcDigraph 3 [(0, 1), (1, 2), (2, 0)]).Adj 0 1 :=
    .single (by change (0, 1) ∈ [(0, 1), (1, 2), (2, 0)]; decide)
  have r12 : Relation.ReflTransGen (arcDigraph 3 [(0, 1), (1, 2), (2, 0)]).Adj 1 2 :=
    .single (by change (1, 2) ∈ [(0, 1), (1, 2), (2, 0)]; decide)
  have r20 : Relation.ReflTransGen (arcDigraph 3 [(0, 1), (1, 2), (2, 0)]).Adj 2 0 :=
    .single (by change (2, 0) ∈ [(0, 1), (1, 2), (2, 0)]; decide)
  intro u v
  fin_cases u <;> fin_cases v
  all_goals first
    | exact .refl
    | exact r01
    | exact r12
    | exact r20
    | exact r01.trans r12
    | exact r12.trans r20
    | exact r20.trans r01

example : WellFormed ((3, [], [[1, 2, 2], [2, 1, 2], [2, 2, 1]], 3) :
    StrongConnectivityAugmentationInstance) := by
  unfold WellFormed weight
  decide

example : ¬ WellFormed ((3, [], [[1, 2], [2, 1, 2], [2, 2, 1]], 3) :
    StrongConnectivityAugmentationInstance) := by
  unfold WellFormed weight
  decide

end StrongConnectivityAugmentationSatDecPolyManyOneRedStrongConnectivityAugmentation
end CSLibExtTest.Complexity.NPComplete
