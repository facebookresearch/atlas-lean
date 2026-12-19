/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.ResolutionRefutation

namespace MathlibExt.Logic.ResolutionRefutationTest

open MathlibExt.Logic.ResolutionRefutationWanted

-- Resolving the unit clauses `{x}` and `{¬x}` on `x` gives the empty clause.
example : resolvent 0 ({(0, true)} : Clause ℕ) {(0, false)} = ∅ := by decide

-- Unit clauses are non-tautological.
example : IsNonTautological ({(0, true)} : Clause ℕ) := by
  intro x hx hx'
  simp_all

-- A refutation must contain the empty clause.
example (F : Set (Clause ℕ)) (hF : ∀ C ∈ F, IsNonTautological C) (G : RefutationShape ℕ)
    (h : (resolutionRefutation ℕ F hF).val G) : ∅ ∈ G.verts :=
  (((resolutionRefutation ℕ F hF).property G).mp h).2.2.2.2.1

end MathlibExt.Logic.ResolutionRefutationTest
