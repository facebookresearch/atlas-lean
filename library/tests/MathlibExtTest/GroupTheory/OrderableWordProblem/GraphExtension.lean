/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.OrderableWordProblem.GraphExtension

namespace MathlibExt.GroupTheory.OrderableWordProblem

-- If the first image is the first factor and the second is trivial, the
-- commutation test reads off the vanishing of the second coordinate.
example :
    ∃ (G : Type) (_ : Group G) (f : FreeGroup Bool × FreeGroup Bool →* G) (a z : G),
      ∀ y, Commute a (f y * z * (f y)⁻¹) ↔ y.2 = 1 := by
  obtain ⟨G, g, _, _, f, a, z, h⟩ := graph_test
    (MonoidHom.inl (FreeGroup Bool) (FreeGroup Bool))
    (1 : FreeGroup Unit →* FreeGroup Bool × FreeGroup Bool)
  refine ⟨G, g, f, a, z, fun y => (h y).trans ?_⟩
  constructor
  · rintro ⟨c, e, rfl⟩
    simp
  · intro hy
    exact ⟨y.1, 1, by simp [Prod.ext_iff, hy]⟩

end MathlibExt.GroupTheory.OrderableWordProblem
