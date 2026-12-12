/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpace

/-! Tests for `MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpace`. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory IsLocalRing MonObj AlgebraicGeometry

namespace MathlibExtTest.SchemeTangentSpace

universe u

variable {k : Type u} [Field k]

attribute [local instance] Scheme.stalkAlgebra

-- The cotangent map is `Ideal.mapCotangent` of the stalk map, by definition.
example {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (x : X.left) :
    Scheme.Hom.cotangentMap φ x =
      Ideal.mapCotangent (maximalIdeal _) (maximalIdeal _) (Scheme.Hom.stalkAlgHom φ x)
        (Scheme.Hom.maximalIdeal_le_comap_stalkAlgHom φ x) :=
  rfl

-- The differential is `k`-linear, from `T_p X` to `T_{φ ∘ p} Y`.
example {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) (c : k)
    (v w : Scheme.tangentSpace X p) :
    Scheme.Hom.differential φ p (c • v + w) =
      c • Scheme.Hom.differential φ p v + Scheme.Hom.differential φ p w := by
  simp

-- The chain rule, evaluated at a tangent vector.
example {X Y Z : Over (Spec (.of k))} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (p : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (v : Scheme.tangentSpace X p) :
    Scheme.Hom.differential (φ ≫ ψ) p v =
      Scheme.Hom.differential ψ (p ≫ φ) (Scheme.Hom.differential φ p v) :=
  LinearMap.congr_fun (Scheme.Hom.differential_comp φ ψ p) v

-- The differential is the dual of the cotangent map: `dφ_p v ([m]) = v ([φ^♯ m])`.
example {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (p : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (v : Scheme.tangentSpace X p)
    (m : maximalIdeal (Y.left.presheaf.stalk (φ.left (Scheme.pointOfSection p)))) :
    Scheme.Hom.differential φ p v ((maximalIdeal _).toCotangent m) =
      v ((maximalIdeal _).toCotangent
        ⟨Scheme.Hom.stalkAlgHom φ _ m, Scheme.Hom.maximalIdeal_le_comap_stalkAlgHom φ _ m.2⟩) :=
  rfl

-- The Lie algebra of a group scheme is a `k`-vector space.
noncomputable example (G : Over (Spec (.of k))) [GrpObj G] : Module k (GrpObj.lie G) :=
  inferInstance

-- At the identity of a group scheme, the residue field is `k`.
example (G : Over (Spec (.of k))) [GrpObj G] :
    Function.Surjective
      (algebraMap k (ResidueField (G.left.presheaf.stalk (Scheme.pointOfSection η[G])))) :=
  Scheme.surjective_algebraMap_residueField_pointOfSection η[G]

-- A constant morphism to the identity has zero differential.
example (G : Over (Spec (.of k))) [GrpObj G] (X : Over (Spec (.of k)))
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Scheme.Hom.differential (toUnit X ≫ η[G]) p = 0 :=
  Scheme.Hom.differential_eq_zero_of_factors η[G] p

end MathlibExtTest.SchemeTangentSpace
