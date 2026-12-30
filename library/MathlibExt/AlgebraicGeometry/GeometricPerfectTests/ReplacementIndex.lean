/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ReplacementIndexHom

/-! # The DG category indexing chosen replacements -/

@[expose] public noncomputable section

open CategoryTheory MathlibExt.DGSource CochainComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGReplacementIndex

universe u
variable {k : Type u} [CommRing k] {Q C : DGCat k}
    (F : EnrichedFunctor (Cochains k) Q (RightModule k C))
    (R : ∀ x : Q, ModuleReplacement (F.obj x))

/-- The componentwise composition is bilinear. -/
def compLinear {x y z : Index F R} {p q n : ℤ} (h : p + q = n) :
    (hom F R x y).X p →ₗ[k] (hom F R y z).X q →ₗ[k] (hom F R x z).X n where
  toFun a := {
    toFun := compHom h a
    map_add' b c := Subtype.ext (Prod.ext (dgComp_add k a.1.1 b.1.1 c.1.1 h)
      (dgComp_add k a.1.2 b.1.2 c.1.2 h))
    map_smul' t b := Subtype.ext (Prod.ext (dgComp_smul k t a.1.1 b.1.1 h)
      (dgComp_smul k t a.1.2 b.1.2 h)) }
  map_add' a b := LinearMap.ext fun c ↦ Subtype.ext (Prod.ext (add_dgComp k a.1.1 b.1.1 c.1.1 h)
    (add_dgComp k a.1.2 b.1.2 c.1.2 h))
  map_smul' t a := LinearMap.ext fun b ↦ Subtype.ext (Prod.ext (smul_dgComp k t a.1.1 b.1.1 h)
    (smul_dgComp k t a.1.2 b.1.2 h))

/-- The componentwise composition and differential define the DG category of compatible pairs. -/
def categoryData : DGCategoryData k (Index F R) where
  hom := hom F R
  comp _ _ _ h := compLinear F R h
  id := idHom
  d_comp h f g := Subtype.ext (Prod.ext (dgDifferential_dgComp k f.1.1 g.1.1 h)
    (dgDifferential_dgComp k f.1.2 g.1.2 h))
  comp_assoc hp hq h f g j := Subtype.ext (Prod.ext (dgComp_assoc k f.1.1 g.1.1 j.1.1 hp hq h)
    (dgComp_assoc k f.1.2 g.1.2 j.1.2 hp hq h))
  id_comp g := Subtype.ext (Prod.ext (dgId_dgComp k g.1.1) (dgId_dgComp k g.1.2))
  comp_id f := Subtype.ext (Prod.ext (dgComp_dgId k f.1.1) (dgComp_dgId k f.1.2))

/-- The DG enrichment of the chosen-replacement indices. -/
instance instDGCategory : DGCategory k (Index F R) := (categoryData F R).toDGCategory

/-- The index category has the object universe of `Q` itself. -/
def category : DGCat k := DGCat.of k (Index F R)

/-- Projection to the input category retains the first homogeneous component. -/
def projection : category F R ⟶ Q :=
  EnrichedFunctor.ofDGMap (fun x : Index F R ↦ x.obj)
    (fun {x y} n ↦ ((CompatiblePair.fst _ _ : hom F R x y ⟶ _).f n).hom)
    (by intro _ _ _ _; rfl)
    (by
      intro x
      exact congrArg (fun a : (hom F R x x).X 0 ↦ a.1.1) ((categoryData F R).dgId_toDGCategory x))
    (by
      intro x y z p q n a b h
      exact congrArg (fun c : (hom F R x z).X n ↦ c.1.1)
        ((categoryData F R).dgComp_toDGCategory a b h))

/-- The second components give a functor to projectively cofibrant modules. -/
def models : EnrichedFunctor (Cochains k) (category F R) (DGDerivedModules k C) :=
  EnrichedFunctor.ofDGMap (fun x : Index F R ↦ (⟨(R x.obj).module, (R x.obj).cofibrant⟩ :
    DGDerivedModules k C))
    (fun {x y} n ↦ ((CompatiblePair.snd _ _ : hom F R x y ⟶ _).f n).hom)
    (by intro x y n f; rw [DGFullSubcategory.dgDifferential_eq]; rfl)
    (by
      intro x
      rw [DGFullSubcategory.dgId_eq]
      exact congrArg (fun a : (hom F R x x).X 0 ↦ a.1.2) ((categoryData F R).dgId_toDGCategory x))
    (by
      intro x y z p q n a b h
      rw [DGFullSubcategory.dgComp_eq]
      exact congrArg (fun c : (hom F R x z).X n ↦ c.1.2)
        ((categoryData F R).dgComp_toDGCategory a b h))

end MathlibExt.CategoryTheory.DGReplacementIndex
