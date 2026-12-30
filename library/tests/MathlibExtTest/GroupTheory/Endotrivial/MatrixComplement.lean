/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.MatrixComplement

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

-- The all-ones matrix on a singleton cuts out the trivial character.
example {G k : Type} [Group G] [MulAction G Unit] [Field k] (H : Subgroup G) [Finite H] :
    ∃ M : Rep.{0} k G, FiniteDimensional k M ∧ ∃ P : Rep.{0} k H, CategoryTheory.Projective P ∧
      Nonempty (Rep.res H.subtype M ≅ CategoryTheory.Limits.biprod
        (characterRep (1 : H →* kˣ)) P) := by
  refine matrix_complement (S := H) (by simp) 1 (Matrix.of fun _ _ : Unit => 1)
    (fun _ _ _ => rfl) ?_ (fun _ => 1) (fun _ => 1) ?_ ?_
    (fun _ _ => (one_mul _).symm) (fun _ _ => (one_mul _).symm)
    (fun _ _ _ _ _ _ _ => (one_mul _).symm)
  · ext
    simp [Matrix.mul_apply]
  · funext
    simp [Matrix.mulVec, dotProduct]
  · simp [dotProduct]

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
