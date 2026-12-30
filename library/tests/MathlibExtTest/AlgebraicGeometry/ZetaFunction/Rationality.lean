/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ZetaFunction.Rationality

/-!
# Tests for Dwork's rationality theorem
-/

namespace MathlibExtTest.ZetaFunction.Rationality

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.ZetaFunction

universe u

-- The statement in a universe `u`.
example (F : Type u) [Field F] [Finite F] (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] [IsSeparated X.hom] : ∃ P N, IsZetaPair X P N :=
  exists_isZetaPair X

-- Unfolded: the point counts over every finite extension are a difference of power sums.
example (F : Type) [Field F] [Finite F] (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] [IsSeparated X.hom] :
    ∃ P N : Multiset ℂ, (0 : ℂ) ∉ P ∧ (0 : ℂ) ∉ N ∧ Disjoint P N ∧
      ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
        (Nat.card (.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
          (P.map (· ^ Module.finrank F E)).sum - (N.map (· ^ Module.finrank F E)).sum :=
  exists_isZetaPair X

-- The base scheme `Spec F` itself.
example (F : Type) [Field F] [Finite F] :
    ∃ P N, IsZetaPair (Over.mk (𝟙 (Spec (.of F)))) P N :=
  have : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of F)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 _))
  have : CompactSpace (Over.mk (𝟙 (Spec (.of F)))).left := inferInstanceAs (CompactSpace (Spec _))
  have : IsSeparated (Over.mk (𝟙 (Spec (.of F)))).hom := inferInstanceAs (IsSeparated (𝟙 _))
  exists_isZetaPair _

end MathlibExtTest.ZetaFunction.Rationality
