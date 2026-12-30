/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutFnAutomaticQuestion73

namespace MathlibExtTest.GroupTheory.AutFnAutomaticQuestion73

open MathlibExt.GroupTheory.AutFnAutomaticQuestion73Wanted

example : ∃ n : ℕ, 3 < n ∧ ¬ IsAutomaticGroup (MulAut (FreeGroup (Fin n))) := by
  classical
  by_contra h
  exact conjecture_refuted fun n hn =>
    Classical.byContradiction fun hna => h ⟨n, hn, hna⟩

end MathlibExtTest.GroupTheory.AutFnAutomaticQuestion73
