/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.SemigroupIdentities.Internal.MirrorWord

/-! # Identities of the Brandt monoid with few letters -/

namespace MathlibExtTest.Algebra.SemigroupIdentities.Internal.MirrorWord

open MathlibExt.Algebra.SemigroupIdentities MathlibExt.Algebra.SemigroupIdentities.Internal

/-- The Brandt monoid satisfies the identity `x y₁ y₂ x z y₂ y₁ z = x y₂ y₁ x z y₁ y₂ z`. -/
example : Sat BrandtMonoid [0, 2, 3, 0, 1, 3, 2, 1] [0, 3, 2, 0, 1, 2, 3, 1] :=
  (brandtEq_mirrorWord 0 1 [2, 3]).sat (by simp [mirrorWord]) (by simp [mirrorWord])

/-- The Brandt monoid is not commutative. -/
example : ¬ BrandtEq [0, 1] [1, 0] := fun h =>
  absurd (h fun i => if i = 0 then 1 else 2) (by decide +kernel)

/-- If `x x = x x x` holds in the Brandt monoid, then replacing the image of `x x` under a
substitution by the image of `x x x` does not change the word `x y₁ y₂ y₃ x z y₃ y₂ y₁ z`. -/
example (X Z : List ℕ) (φ : ℕ → List ℕ) (h : X ++ [0, 0].flatMap φ ++ Z = mirrorWord 0 1 [2, 3, 4])
    (h' : BrandtEq [0, 0] [0, 0, 0]) :
    X ++ [0, 0, 0].flatMap φ ++ Z = mirrorWord 0 1 [2, 3, 4] :=
  mirrorWord_eq_of_brandtEq (by simp) (by simp) (by simp) (by simp) h' (by simp) h

end MathlibExtTest.Algebra.SemigroupIdentities.Internal.MirrorWord
