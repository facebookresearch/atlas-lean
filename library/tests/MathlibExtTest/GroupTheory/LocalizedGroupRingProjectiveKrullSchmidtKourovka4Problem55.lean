/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55

open MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

example : ¬ finitelyGeneratedProjectivesUniquelyDecomposable :=
  finitelyGeneratedProjectivesUniquelyDecomposable_refuted

example (S M : Type) [Ring S] [AddCommGroup M] [Module S M]
    (h : HasUniqueProjectiveDecomposition S M) :
    ∃ (ι : Type) (_ : DecidableEq ι) (N : ι → Submodule S M), IsProjectiveDecomposition N := h.1
