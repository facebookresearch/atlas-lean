/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.FrameNormalization
import Mathlib.Tactic

noncomputable section
open StableStiefel ContinuousMap

-- Every independent path of frames normalizes to a continuous path *in the orthonormal subtype*.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (v : C(unitInterval, Fin k → E)) (h : ∀ t, LinearIndependent ℝ (v t)) :
    ∃ w : C(unitInterval, {a : Fin k → E // Orthonormal ℝ a}),
      ∀ t, (w t).val = InnerProductSpace.gramSchmidtNormed ℝ (v t) := by
  exact ⟨⟨fun t ↦ ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal (h t)⟩,
    (continuous_normalize v v.continuous h).subtype_mk _⟩, fun _ ↦ rfl⟩

end
