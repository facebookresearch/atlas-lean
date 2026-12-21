/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AffinePOTVirtualClassConeAtlasClosed

/-!
# Consequences of the closed cone-atlas theorem

The tests recover the atlas coordinate ring as the kernel quotient, check that
the atlas map has full range, and lift explicit atlas generators.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted

variable {B : Type} [CommRing B] [Algebra ℂ B] [IsNoetherianRing B]
  (P : Algebra.Extension.{0} ℂ B) (F : ConePresentation P)
  (polynomial : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
  (pot : IsObstructionTheory F)

example : Nonempty
    ((SymmetricAlgebra B (Fin F.negativeRank → B) ⧸ RingHom.ker (atlasHom F).toRingHom)
      ≃+* atlasAlgebra F) :=
  ⟨RingHom.quotientKerEquivOfSurjective (cone_atlas_closed P F polynomial pot)⟩

example : (atlasHom F).range = ⊤ :=
  (AlgHom.range_eq_top _).2 (cone_atlas_closed P F polynomial pot)

example (c : P.Cotangent) (y : LinearMap.ker F.zeroMap) :
    ∃ s : SymmetricAlgebra B (Fin F.negativeRank → B),
      atlasHom F s =
        (Algebra.TensorProduct.includeLeft : normalAlgebra P →ₐ[B] atlasAlgebra F)
          (normalCotangent P c) +
        (Algebra.TensorProduct.includeRight : SymmetricAlgebra B (LinearMap.ker F.zeroMap)
          →ₐ[B] atlasAlgebra F) (SymmetricAlgebra.ι B _ y) :=
  cone_atlas_closed P F polynomial pot _
