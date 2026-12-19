/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeExactHomologyTransport

/-!
# Original source and coefficient maps on exact cone homology readers

Native cone-comparison squares and exact-functor short-complex homology give
actual naturality of the cone reader in a strict source square and in an
arbitrary coefficient natural transformation. No naturality square, reader
isomorphism or coefficient invertibility is supplied as a hypothesis.

The target reader is `F` of the original cone homology. Thus the exactness
hypotheses have mathematical content beyond comparison inside the image
complex category. Source maps and coefficients retain their original order.

Source: derived here from native comparison and exact homology naturality.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.NativeConeSquare

universe uC vC uD vD

namespace CochainComplex.NativeConeSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {I J I' J' : CochainComplex C ℤ}

/-- **An arbitrary actual coefficient retains the original exact cone homology reader.**

For `τ : F ⟶ G`, original `φ : I ⟶ J` and integer `n`, use the native cone
map of the actual mapped-complex coefficient square. Its homology followed
by the `G` reader equals the `F` reader followed by `τ` at original cone
homology. Neither `τ` nor its cone map is assumed invertible.

Source: native inverse cone-comparison square and exact coefficient homology. -/
@[reassoc]
theorem exactConeHomologyTransport_coefficient (τ : F ⟶ G) (φ : I ⟶ J) (n : ℤ) :
    let N := τ.mapHomologicalComplex (.up ℤ)
    homologyMap (mappingCone.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
        ((G.mapHomologicalComplex (.up ℤ)).map φ) (N.app I) (N.app J)
        (N.naturality φ)) n ≫ exactConeHomologyTransport G φ n =
      exactConeHomologyTransport F φ n ≫ τ.app ((mappingCone φ).homology n) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let H' := G.mapHomologicalComplex (.up ℤ)
  let N := τ.mapHomologicalComplex (.up ℤ)
  let m := mappingCone.map (H.map φ) (H'.map φ) (N.app I) (N.app J) (N.naturality φ)
  let e := mappingCone.mapHomologicalComplexIso φ F
  let e' := mappingCone.mapHomologicalComplexIso φ G
  let S := (mappingCone φ).sc n
  have hi : m ≫ e'.inv = e.inv ≫ N.app (mappingCone φ) :=
    coefficient_transformation_inverse F G τ φ
  have hh : homologyMap m n ≫ homologyMap e'.inv n =
      homologyMap e.inv n ≫ homologyMap (N.app (mappingCone φ)) n := by
    rw [← homologyMap_comp, hi, homologyMap_comp]
  have hn : homologyMap (N.app (mappingCone φ)) n ≫ (S.mapHomologyIso G).hom =
      (S.mapHomologyIso F).hom ≫ τ.app ((mappingCone φ).homology n) := by
    change ShortComplex.homologyMap (S.mapNatTrans τ) ≫ (S.mapHomologyIso G).hom =
      (S.mapHomologyIso F).hom ≫ τ.app S.homology
    rw [ShortComplex.homologyMap_mapNatTrans]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change homologyMap m n ≫ (homologyMap e'.inv n ≫ (S.mapHomologyIso G).hom) =
    (homologyMap e.inv n ≫ (S.mapHomologyIso F).hom) ≫
      τ.app ((mappingCone φ).homology n)
  calc
    _ = (homologyMap m n ≫ homologyMap e'.inv n) ≫ (S.mapHomologyIso G).hom :=
      (Category.assoc _ _ _).symm
    _ = (homologyMap e.inv n ≫ homologyMap (N.app (mappingCone φ)) n) ≫
        (S.mapHomologyIso G).hom := by rw [hh]
    _ = homologyMap e.inv n ≫
        ((S.mapHomologyIso F).hom ≫ τ.app ((mappingCone φ).homology n)) := by
      rw [Category.assoc, hn]
    _ = _ := (Category.assoc _ _ _).symm

/-- **An actual strict source square retains the original exact-coefficient homology map.**

Supply original `φ,ψ,a,b` with `φ ≫ b = a ≫ ψ`, and let `H = F_*`. The native
cone map of the actual mapped square followed by the target cone reader
equals the source cone reader followed by `F` of the original cone-map
homology. This comparison requires exactness of `F`, with no input reader
or source-map isomorphism.

Source: the actual native source square and exact homology naturality. -/
@[reassoc]
theorem exactConeHomologyTransport_source
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) (n : ℤ) :
    let H := F.mapHomologicalComplex (.up ℤ)
    homologyMap (mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
        (by rw [← H.map_comp, h, H.map_comp])) n ≫
      exactConeHomologyTransport F ψ n =
        exactConeHomologyTransport F φ n ≫
          F.map (homologyMap (mappingCone.map φ ψ a b h) n) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let m := mappingCone.map φ ψ a b h
  let m' := mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
    (by rw [← H.map_comp, h, H.map_comp])
  let e := mappingCone.mapHomologicalComplexIso φ F
  let e' := mappingCone.mapHomologicalComplexIso ψ F
  have hi : m' ≫ e'.inv = e.inv ≫ H.map m := by
    apply (cancel_epi e.hom).1
    rw [← Category.assoc, ← coefficient_source_square F φ ψ a b h,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hh : homologyMap m' n ≫ homologyMap e'.inv n =
      homologyMap e.inv n ≫ homologyMap (H.map m) n := by
    rw [← homologyMap_comp, hi, homologyMap_comp]
  have hn : homologyMap (H.map m) n ≫ (((mappingCone ψ).sc n).mapHomologyIso F).hom =
      (((mappingCone φ).sc n).mapHomologyIso F).hom ≫ F.map (homologyMap m n) := by
    simpa only [] using (ShortComplex.mapHomologyIso_hom_naturality (F := F)
      (φ := (shortComplexFunctor C (.up ℤ) n).map m))
  change homologyMap m' n ≫
      (homologyMap e'.inv n ≫ (((mappingCone ψ).sc n).mapHomologyIso F).hom) =
    (homologyMap e.inv n ≫ (((mappingCone φ).sc n).mapHomologyIso F).hom) ≫
      F.map (homologyMap m n)
  calc
    _ = (homologyMap m' n ≫ homologyMap e'.inv n) ≫
        (((mappingCone ψ).sc n).mapHomologyIso F).hom := (Category.assoc _ _ _).symm
    _ = (homologyMap e.inv n ≫ homologyMap (H.map m) n) ≫
        (((mappingCone ψ).sc n).mapHomologyIso F).hom := by rw [hh]
    _ = homologyMap e.inv n ≫
        ((((mappingCone φ).sc n).mapHomologyIso F).hom ≫ F.map (homologyMap m n)) := by
      rw [Category.assoc, hn]
    _ = _ := (Category.assoc _ _ _).symm

end CochainComplex.NativeConeSequence
