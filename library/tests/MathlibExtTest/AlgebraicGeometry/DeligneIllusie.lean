/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DeligneIllusie.DerivedAssembly

/-! # The Deligne–Illusie comparison for any differential satisfying the generator formula -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PrimeFieldDeRham

attribute [local instance] HasDerivedCategory.standard

example (p : ℕ) [Fact p.Prime] (X : PrimeFieldScheme p) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (hd : d < p)
    (Y : Over (Spec (CommRingCat.of.{0} (TruncatedWittVector p 2 (ZMod p)))))
    [Smooth Y.hom] (j : X.left ⟶ Y.left)
    (hfibre : IsPullback j X.hom Y.hom (Spec.map (CommRingCat.ofHom (wittReduction p))))
    (D : Differential p X) :
    Nonempty (D.derived ≅ ∐ fun i : Fin (d + 1) =>
      (DerivedCategory.singleFunctor X.left.Modules (i : ℤ)).obj (forms p X i)) := by
  rw [Differential.eq_deRham p X D]
  exact WantedExt.AlgebraicGeometry.DeligneIllusie.deligneIllusie p X d hd Y j hfibre
