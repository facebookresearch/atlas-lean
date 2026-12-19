/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology
public import MathlibExt.Algebra.Homology.CochainComplex.NativeExactConeReaderComposition

/-!
# Original cone homology equations under degree-local preservation

The native additive cone comparisons exist before any homology-preservation
assumption. In an integer degree `n`, the local short-complex preservation at
the indicated original and mapped cones suffices for their original-target
homology equations. This yields composition and source/coefficient rectangles
without global finite-exactness assumptions on the coefficient functors.

No cone-reader definition or comparison factory is introduced. Every equation
uses native homology of the actual inverse cone comparison followed by the
native comparison for the original cone's degree-`n` short complex.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CochainComplex.NativeLocalConeHomology

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I J I' J' : CochainComplex C ℤ}

/-- In degree `n`, the actual composite original-target cone factors equal the
two-stage factors if `F` preserves that original cone homology and `G` preserves
the two indicated mapped cone homologies. These local conditions suffice;
global finite-exactness or a supplied comparison Iso is not a premise. -/
@[reassoc]
theorem cone_factors_comp (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    (φ : I ⟶ J) (n : ℤ)
    [F.PreservesLeftHomologyOf ((mappingCone φ).sc n)]
    [G.PreservesLeftHomologyOf
      (((F.mapHomologicalComplex (.up ℤ)).obj (mappingCone φ)).sc n)]
    [G.PreservesLeftHomologyOf
      ((mappingCone ((F.mapHomologicalComplex (.up ℤ)).map φ)).sc n)] :
    homologyMap (mappingCone.mapHomologicalComplexIso φ (F ⋙ G)).inv n ≫
        (((mappingCone φ).sc n).mapHomologyIso (F ⋙ G)).hom =
      (homologyMap (mappingCone.mapHomologicalComplexIso
          ((F.mapHomologicalComplex (.up ℤ)).map φ) G).inv n ≫
        (((mappingCone ((F.mapHomologicalComplex (.up ℤ)).map φ)).sc n).
          mapHomologyIso G).hom) ≫
        G.map (homologyMap (mappingCone.mapHomologicalComplexIso φ F).inv n ≫
          (((mappingCone φ).sc n).mapHomologyIso F).hom) := by
  let u := (mappingCone.mapHomologicalComplexIso φ F).inv
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor D (.up ℤ) n).map u) G
  change homologyMap ((G.mapHomologicalComplex (.up ℤ)).map u) n ≫
      ((((F.mapHomologicalComplex (.up ℤ)).obj (mappingCone φ)).sc n).
          mapHomologyIso G).hom =
    (((mappingCone ((F.mapHomologicalComplex (.up ℤ)).map φ)).sc n).
        mapHomologyIso G).hom ≫ G.map (homologyMap u n) at h
  rw [NativeConeSequence.nativeConeComparison_comp_inv F G φ, homologyMap_comp,
    _root_.CategoryTheory.ShortComplex.mapHomologyIso_comp_hom
      ((mappingCone φ).sc n) F G, G.map_comp]
  simpa only [assoc] using congrArg
    (fun t => homologyMap (mappingCone.mapHomologicalComplexIso
      ((F.mapHomologicalComplex (.up ℤ)).map φ) G).inv n ≫
        t ≫ G.map (((mappingCone φ).sc n).mapHomologyIso F).hom) h

/-- The actual cone-map coefficient rectangle holds in degree `n` when only
the two original-cone short-complex homologies are locally preserved. The
arbitrary transformation acts at the original cone homology object, with its
native mapped-complex components and the actual inverse cone comparisons. -/
@[reassoc]
theorem cone_factors_coefficient (F G : C ⥤ D) [F.Additive] [G.Additive]
    (τ : F ⟶ G) (φ : I ⟶ J) (n : ℤ)
    [F.PreservesLeftHomologyOf ((mappingCone φ).sc n)]
    [G.PreservesLeftHomologyOf ((mappingCone φ).sc n)] :
    let N := τ.mapHomologicalComplex (.up ℤ)
    homologyMap (mappingCone.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
        ((G.mapHomologicalComplex (.up ℤ)).map φ) (N.app I) (N.app J)
        (N.naturality φ)) n ≫
      homologyMap (mappingCone.mapHomologicalComplexIso φ G).inv n ≫
        (((mappingCone φ).sc n).mapHomologyIso G).hom =
      homologyMap (mappingCone.mapHomologicalComplexIso φ F).inv n ≫
        (((mappingCone φ).sc n).mapHomologyIso F).hom ≫
          τ.app ((mappingCone φ).homology n) := by
  let N := τ.mapHomologicalComplex (.up ℤ)
  let m := mappingCone.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
    ((G.mapHomologicalComplex (.up ℤ)).map φ) (N.app I) (N.app J) (N.naturality φ)
  have hc := NativeConeSquare.coefficient_transformation_inverse F G τ φ
  change m ≫ (mappingCone.mapHomologicalComplexIso φ G).inv =
    (mappingCone.mapHomologicalComplexIso φ F).inv ≫ N.app (mappingCone φ) at hc
  have hn := (ShortComplex.LeftHomologyMapData.natTransApp
    ((mappingCone φ).sc n).homologyData.left τ).homologyMap_comm
  change homologyMap (N.app (mappingCone φ)) n ≫
      (((mappingCone φ).sc n).mapHomologyIso G).hom =
    (((mappingCone φ).sc n).mapHomologyIso F).hom ≫
      τ.app ((mappingCone φ).homology n) at hn
  change homologyMap m n ≫ homologyMap
      (mappingCone.mapHomologicalComplexIso φ G).inv n ≫
        (((mappingCone φ).sc n).mapHomologyIso G).hom = _
  calc
    _ = homologyMap (m ≫ (mappingCone.mapHomologicalComplexIso φ G).inv) n ≫
        (((mappingCone φ).sc n).mapHomologyIso G).hom := by
      rw [homologyMap_comp, assoc]
    _ = homologyMap ((mappingCone.mapHomologicalComplexIso φ F).inv ≫
        N.app (mappingCone φ)) n ≫
          (((mappingCone φ).sc n).mapHomologyIso G).hom := by rw [hc]
    _ = homologyMap (mappingCone.mapHomologicalComplexIso φ F).inv n ≫
        (homologyMap (N.app (mappingCone φ)) n ≫
          (((mappingCone φ).sc n).mapHomologyIso G).hom) := by
      rw [homologyMap_comp, assoc]
    _ = _ := by rw [hn]

/-- An actual strict source square has its original cone-homology rectangle
in degree `n` under local preservation at its two original cone short complexes.
The mapped cone square and original homology map are retained; no global
finite-exactness or expected source-comparison map is supplied. -/
@[reassoc]
theorem cone_factors_source (F : C ⥤ D) [F.Additive]
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (hab : φ ≫ b = a ≫ ψ) (n : ℤ)
    [F.PreservesLeftHomologyOf ((mappingCone φ).sc n)]
    [F.PreservesLeftHomologyOf ((mappingCone ψ).sc n)] :
    let H := F.mapHomologicalComplex (.up ℤ)
    homologyMap (mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
        (by rw [← H.map_comp, hab, H.map_comp])) n ≫
      homologyMap (mappingCone.mapHomologicalComplexIso ψ F).inv n ≫
        (((mappingCone ψ).sc n).mapHomologyIso F).hom =
      homologyMap (mappingCone.mapHomologicalComplexIso φ F).inv n ≫
        (((mappingCone φ).sc n).mapHomologyIso F).hom ≫
          F.map (homologyMap (mappingCone.map φ ψ a b hab) n) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let m := mappingCone.map φ ψ a b hab
  let mF := mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
    (by rw [← H.map_comp, hab, H.map_comp])
  have hf := NativeConeSquare.coefficient_source_square F φ ψ a b hab
  change H.map m ≫ (mappingCone.mapHomologicalComplexIso ψ F).hom =
    (mappingCone.mapHomologicalComplexIso φ F).hom ≫ mF at hf
  have hc : mF ≫ (mappingCone.mapHomologicalComplexIso ψ F).inv =
      (mappingCone.mapHomologicalComplexIso φ F).inv ≫ H.map m := by
    apply (cancel_epi (mappingCone.mapHomologicalComplexIso φ F).hom).1
    calc
      _ = ((mappingCone.mapHomologicalComplexIso φ F).hom ≫ mF) ≫
          (mappingCone.mapHomologicalComplexIso ψ F).inv := (assoc _ _ _).symm
      _ = (H.map m ≫ (mappingCone.mapHomologicalComplexIso ψ F).hom) ≫
          (mappingCone.mapHomologicalComplexIso ψ F).inv :=
        congrArg (fun t => t ≫ (mappingCone.mapHomologicalComplexIso ψ F).inv) hf.symm
      _ = H.map m := by rw [assoc, Iso.hom_inv_id, comp_id]
      _ = _ := by rw [← assoc, Iso.hom_inv_id, id_comp]
  have hn := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor C (.up ℤ) n).map m) F
  change homologyMap (H.map m) n ≫ (((mappingCone ψ).sc n).mapHomologyIso F).hom =
    (((mappingCone φ).sc n).mapHomologyIso F).hom ≫ F.map (homologyMap m n) at hn
  change homologyMap mF n ≫ homologyMap
      (mappingCone.mapHomologicalComplexIso ψ F).inv n ≫
        (((mappingCone ψ).sc n).mapHomologyIso F).hom = _
  calc
    _ = homologyMap (mF ≫ (mappingCone.mapHomologicalComplexIso ψ F).inv) n ≫
        (((mappingCone ψ).sc n).mapHomologyIso F).hom := by rw [homologyMap_comp, assoc]
    _ = homologyMap ((mappingCone.mapHomologicalComplexIso φ F).inv ≫ H.map m) n ≫
        (((mappingCone ψ).sc n).mapHomologyIso F).hom := by rw [hc]
    _ = homologyMap (mappingCone.mapHomologicalComplexIso φ F).inv n ≫
        (homologyMap (H.map m) n ≫ (((mappingCone ψ).sc n).mapHomologyIso F).hom) := by
      rw [homologyMap_comp, assoc]
    _ = _ := by rw [hn]

end CochainComplex.NativeLocalConeHomology
