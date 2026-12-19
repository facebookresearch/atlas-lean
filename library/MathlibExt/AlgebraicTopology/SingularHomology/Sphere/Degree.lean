/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : Avocado
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology

@[expose] public section

namespace AlgebraicTopology

open CategoryTheory

/-!
# Reduced sphere degree endomorphism

For `R : AddCommGrpCat` and `n : ℕ`, the reduced homology functor
`H̃ₙ(-; R)` sends a continuous self-map `f : Sⁿ ⟶ Sⁿ` to an endomorphism
of `H̃ₙ(Sⁿ; R)`. Conjugating through the coefficient-generic oriented
iso `reducedSphereHomologyIso R n : H̃ₙ(Sⁿ; R) ≅ R` yields an endomorphism
of the coefficient object `R`. This is the categorical degree datum.
-/

/-- Categorical degree of a sphere self-map as an endomorphism of `R`,
obtained by conjugating the reduced homology action through
`reducedSphereHomologyIso`. -/
noncomputable def reducedSphereDegreeEndomorphism (R : AddCommGrpCat.{0}) (n : ℕ)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) : R ⟶ R :=
  (reducedSphereHomologyIso R n).inv ≫
    (reducedSingularHomologyFunctor AddCommGrpCat.{0} R n).map f ≫
    (reducedSphereHomologyIso R n).hom


@[simp]
theorem reducedSphereDegreeEndomorphism_id (R : AddCommGrpCat.{0}) (n : ℕ) :
    reducedSphereDegreeEndomorphism R n (𝟙 (TopCat.sphere.{0} n)) = 𝟙 R := by
  unfold reducedSphereDegreeEndomorphism
  rw [(reducedSingularHomologyFunctor AddCommGrpCat.{0} R n).map_id]
  simp

theorem reducedSphereDegreeEndomorphism_comp (R : AddCommGrpCat.{0}) (n : ℕ)
    (f g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    reducedSphereDegreeEndomorphism R n (f ≫ g) =
      reducedSphereDegreeEndomorphism R n f ≫ reducedSphereDegreeEndomorphism R n g := by
  unfold reducedSphereDegreeEndomorphism
  rw [(reducedSingularHomologyFunctor AddCommGrpCat.{0} R n).map_comp]
  simp

@[simp]
theorem reducedSphereDegreeEndomorphism_map_fundamentalClassHom_hom
    (R : AddCommGrpCat.{0}) (n : ℕ)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    reducedSphereFundamentalClassHom R n ≫
        (reducedSingularHomologyFunctor AddCommGrpCat.{0} R n).map f ≫
          (reducedSphereHomologyIso R n).hom =
      reducedSphereDegreeEndomorphism R n f :=
  rfl

theorem reducedSphereDegreeEndomorphism_fundamentalClassHom_map
    (R : AddCommGrpCat.{0}) (n : ℕ)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    reducedSphereFundamentalClassHom R n ≫
        (reducedSingularHomologyFunctor AddCommGrpCat.{0} R n).map f =
      reducedSphereDegreeEndomorphism R n f ≫ reducedSphereFundamentalClassHom R n := by
  simp [reducedSphereDegreeEndomorphism, reducedSphereFundamentalClassHom]

theorem reducedSphereDegreeEndomorphism_eq_of_homotopy (R : AddCommGrpCat.{0}) (n : ℕ)
    {f g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (H : TopCat.Homotopy f g) :
    reducedSphereDegreeEndomorphism R n f = reducedSphereDegreeEndomorphism R n g := by
  unfold reducedSphereDegreeEndomorphism
  rw [reducedSingularHomology_map_eq_of_homotopy (C := AddCommGrpCat.{0}) H R n]

/-- If a sphere self-map factors as `Sⁿ ⟶ W ⟶ Sⁿ` through a space `W` whose
reduced singular homology `H̃ₙ(W; R)` is zero, the induced degree endomorphism
on `R` is zero. This factorization lemma is the reusable input for future
cellular incidence / boundary calculations. -/
theorem reducedSphereDegreeEndomorphism_eq_zero_of_factorization
    (R : AddCommGrpCat.{0}) (n : ℕ)
    {f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n} {W : TopCat.{0}}
    (g : TopCat.sphere.{0} n ⟶ W) (h : W ⟶ TopCat.sphere.{0} n)
    (hf : f = g ≫ h)
    (hW : CategoryTheory.Limits.IsZero
      (reducedSingularHomology AddCommGrpCat.{0} R n W)) :
    reducedSphereDegreeEndomorphism R n f = 0 := by
  subst hf
  unfold reducedSphereDegreeEndomorphism
  rw [(reducedSingularHomologyFunctor AddCommGrpCat.{0} R n).map_comp]
  have hg_zero :
      (reducedSingularHomologyFunctor AddCommGrpCat.{0} R n).map g = 0 :=
    hW.eq_of_tgt _ _
  rw [hg_zero, Limits.zero_comp]
  simp

/-! ## Coefficient naturality -/

/-- The reduced sphere degree endomorphism is natural in the coefficient
object. -/
theorem reducedSphereDegreeEndomorphism_naturality_coefficient
    {R S : AddCommGrpCat.{0}} (a : R ⟶ S) (n : ℕ)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    a ≫ reducedSphereDegreeEndomorphism S n f =
      reducedSphereDegreeEndomorphism R n f ≫ a := by
  unfold reducedSphereDegreeEndomorphism
  rw [← reducedSphereHomologyCoefficientNatIso_app S n,
    ← reducedSphereHomologyCoefficientNatIso_app R n]
  change a ≫ (reducedSphereHomologyCoefficientNatIso n).inv.app S ≫
        ((reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} n).obj S).map f ≫
        (reducedSphereHomologyCoefficientNatIso n).hom.app S =
      (reducedSphereHomologyCoefficientNatIso n).inv.app R ≫
        ((reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} n).obj R).map f ≫
        (reducedSphereHomologyCoefficientNatIso n).hom.app R ≫ a
  have hInv :=
    (reducedSphereHomologyCoefficientNatIso n).inv.naturality_assoc a
      (((reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} n).obj S).map f ≫
        (reducedSphereHomologyCoefficientNatIso n).hom.app S)
  have hSpace :=
    ((reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} n).map a).naturality_assoc f
      ((reducedSphereHomologyCoefficientNatIso n).hom.app S)
  have hHom := (reducedSphereHomologyCoefficientNatIso n).hom.naturality a
  calc
    _ = (reducedSphereHomologyCoefficientNatIso n).inv.app R ≫
          ((reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} n).map a).app
            (TopCat.sphere.{0} n) ≫
          ((reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} n).obj S).map f ≫
          (reducedSphereHomologyCoefficientNatIso n).hom.app S := by
        simpa only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
          evaluation_obj_map, Category.assoc] using hInv
    _ = (reducedSphereHomologyCoefficientNatIso n).inv.app R ≫
          ((reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} n).obj R).map f ≫
          ((reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} n).map a).app
            (TopCat.sphere.{0} n) ≫
          (reducedSphereHomologyCoefficientNatIso n).hom.app S := by
        simpa only [Category.assoc] using congrArg
          (fun k => (reducedSphereHomologyCoefficientNatIso n).inv.app R ≫ k)
          hSpace.symm
    _ = _ := by
      simpa only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
        evaluation_obj_map, Category.assoc] using congrArg
          (fun k => (reducedSphereHomologyCoefficientNatIso n).inv.app R ≫
            ((reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} n).obj R).map f ≫ k)
          hHom

/-- Degree of a fixed sphere self-map, naturally in the coefficient object. -/
noncomputable def reducedSphereDegreeCoefficientNatTrans (n : ℕ)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    (𝟭 AddCommGrpCat.{0} : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0}) ⟶
      𝟭 AddCommGrpCat.{0} where
  app R := reducedSphereDegreeEndomorphism R n f
  naturality _ _ a := reducedSphereDegreeEndomorphism_naturality_coefficient a n f

@[simp]
theorem reducedSphereDegreeCoefficientNatTrans_app (R : AddCommGrpCat.{0})
    (n : ℕ) (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    (reducedSphereDegreeCoefficientNatTrans n f).app R =
      reducedSphereDegreeEndomorphism R n f :=
  rfl

@[simp]
theorem reducedSphereDegreeCoefficientNatTrans_id (n : ℕ) :
    reducedSphereDegreeCoefficientNatTrans n (𝟙 (TopCat.sphere.{0} n)) =
      𝟙 (𝟭 AddCommGrpCat.{0} : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0}) := by
  apply NatTrans.ext
  funext R
  exact reducedSphereDegreeEndomorphism_id R n

theorem reducedSphereDegreeCoefficientNatTrans_comp (n : ℕ)
    (f g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    reducedSphereDegreeCoefficientNatTrans n (f ≫ g) =
      reducedSphereDegreeCoefficientNatTrans n f ≫
        reducedSphereDegreeCoefficientNatTrans n g := by
  apply NatTrans.ext
  funext R
  exact reducedSphereDegreeEndomorphism_comp R n f g

theorem reducedSphereDegreeCoefficientNatTrans_eq_of_homotopy (n : ℕ)
    {f g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (H : TopCat.Homotopy f g) :
    reducedSphereDegreeCoefficientNatTrans n f =
      reducedSphereDegreeCoefficientNatTrans n g := by
  apply NatTrans.ext
  funext R
  exact reducedSphereDegreeEndomorphism_eq_of_homotopy R n H

end AlgebraicTopology
