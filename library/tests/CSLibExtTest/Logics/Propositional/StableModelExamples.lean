/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.StableModelExamples

namespace MetaMathlibExt.Complexity.NPComplete.StableModelExistence

-- The classification includes interpretations with atoms mentioned by neither rule.
example : ¬ IsStableModel [(0, [], [1]), (1, [], [0])] {0, 2} := by
  rw [(stableModels_self_and_mutual_negation 0 1 (by decide)).2]
  decide

-- Both singleton models actually occur.
example : IsStableModel [(0, [], [1]), (1, [], [0])] {0} ∧
    IsStableModel [(0, [], [1]), (1, [], [0])] {1} := by
  simp only [(stableModels_self_and_mutual_negation 0 1 (by decide)).2]
  decide

end MetaMathlibExt.Complexity.NPComplete.StableModelExistence
