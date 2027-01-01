/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxShape

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (e : Link) : ∃ p, Patch e 0 (0, 0) (1, 0) ∅ p := by
  apply Patch.plain (i := 0) e (by simp [Goes])
  intro z hz
  simp [Between, Goes] at hz
  omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
