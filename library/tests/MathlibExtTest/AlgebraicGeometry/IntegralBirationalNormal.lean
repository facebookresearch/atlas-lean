/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IntegralBirationalNormal

/-!
# Tests for integral birational morphisms onto normal schemes
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.IntegralBirationalNormal

open CategoryTheory _root_.AlgebraicGeometry

/-- An integral morphism of integral schemes onto a normal scheme whose stalk map at the generic
point is an isomorphism is an isomorphism. -/
example {Y N : Scheme} [IsIntegral Y] [IsIntegral N] (g : Y ⟶ N) [IsIntegralHom g]
    (hN : ∀ U : N.Opens, IsAffineOpen U → (U : Set N).Nonempty → IsIntegrallyClosed Γ(N, U))
    [IsIso (g.stalkMap (genericPoint Y))] :
    IsIso g :=
  isIso_of_isIntegralHom_of_isIso_stalkMap g hN inferInstance

/-- In particular `g` is bijective on points. -/
example {Y N : Scheme} [IsIntegral Y] [IsIntegral N] (g : Y ⟶ N) [IsIntegralHom g]
    (hN : ∀ U : N.Opens, IsAffineOpen U → (U : Set N).Nonempty → IsIntegrallyClosed Γ(N, U))
    [IsIso (g.stalkMap (genericPoint Y))] :
    Function.Bijective g := by
  have := isIso_of_isIntegralHom_of_isIso_stalkMap g hN inferInstance
  exact (asIso g).hom.homeomorph.bijective

/-- The same conclusion with normality stated through the stalks. -/
example {Y N : Scheme} [IsIntegral Y] [IsIntegral N] (g : Y ⟶ N) [IsIntegralHom g]
    (hN : ∀ x : N, IsIntegrallyClosed (N.presheaf.stalk x))
    [IsIso (g.stalkMap (genericPoint Y))] :
    IsIso g :=
  isIso_of_isIntegralHom_of_isIso_stalkMap g
    (fun U _ _ => isIntegrallyClosed_of_isIntegrallyClosed_stalk U fun x _ => hN x) inferInstance

end MathlibExtTest.AlgebraicGeometry.IntegralBirationalNormal
