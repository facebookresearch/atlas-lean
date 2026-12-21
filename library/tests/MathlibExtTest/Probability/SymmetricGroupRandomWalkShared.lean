/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SymmetricGroupRandomWalkShared

namespace SymmetricGroupRandomWalkSharedTest

open MathlibExt.Probability.SymmetricGroupRandomWalkShared

/-- The walk whose step is always the identity stays put: its transition matrix is the identity
matrix. -/
example {G : Type*} [Group G] [DecidableEq G] :
    walkMatrix (fun g : G => if g = 1 then (1 : ℝ) else 0) = 1 := by
  ext x y
  simp [walkMatrix, Matrix.one_apply, inv_mul_eq_one]

/-- On one point every pair gives the identity permutation, which therefore has probability `1`. -/
example (f : Fin 1 × Fin 1 → Equiv.Perm (Fin 1)) : pairStepLaw f 1 = 1 := by
  have hf : ∀ ij, f ij = 1 := fun _ => Subsingleton.elim _ _
  simp [pairStepLaw, hf]

/-- The walk on the trivial group is already uniform. -/
example (μ : Unit → ℝ) (t : ℕ) (hμ : μ () = 1) : walkDistToUniform μ t = 0 := by
  have hP : walkMatrix μ = 1 := by
    ext x y
    simp [walkMatrix, hμ]
  simp [walkDistToUniform, hP, MathlibExt.Probability.MarkovMixing.tvDist]

end SymmetricGroupRandomWalkSharedTest
