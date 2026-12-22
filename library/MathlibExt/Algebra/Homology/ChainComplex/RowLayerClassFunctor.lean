/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialClassMap

/-!
# The functor of single-row layer homology

On the native full subcategory of double complexes with a row-layer total, the
layer homology objects form a functor. Their maps are earned from original row
maps, and the maps from original row cycles form a natural transformation with
epimorphic components.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u v

variable (C : Type u) [Category.{v} C] [Abelian C] (k : ℕ) (p : ℤ)

/-- Actual layer homology is a functor on double complexes with the required total.

Its value is \(H_{p+k}(\operatorname{Tot}L_k(Q))\), and its maps are the
canonical short-complex homology transport of the original row maps. -/
noncomputable def rowLayerHomologyFunctor :
    (rowLayerTotalProperty C k).FullSubcategory ⥤ C where
  obj Q := by
    letI := Q.property
    exact ((rowLayerBicomplex Q.obj k).total (ComplexShape.down ℤ)).homology (p + k)
  map {Q R} f := by
    letI := Q.property
    letI := R.property
    exact rowLayerHomologyTransport (k := k) (f.hom.f k) p
  map_id Q := by
    letI := Q.property
    exact rowLayerHomologyTransport_id (Q := Q.obj) k p
  map_comp {Q R T} f g := by
    letI := Q.property
    letI := R.property
    letI := T.property
    exact rowLayerHomologyTransport_comp (k := k) (f.hom.f k) (g.hom.f k) p

/-- Original row cycles form the source functor of the layer class map.

It is the native inclusion, evaluation at row \(k\), and cycle functor in
degree \(p\), composed without changing the original chain maps. -/
noncomputable abbrev rowLayerOriginalCyclesFunctor :
    (rowLayerTotalProperty C k).FullSubcategory ⥤ C :=
  (rowLayerTotalProperty C k).ι ⋙ HomologicalComplex.eval (ChainComplex C ℤ)
    (ComplexShape.down ℕ) k ⋙
      HomologicalComplex.cyclesFunctor C (ComplexShape.down ℤ) p

/-- The actual surviving-row cycle-class maps assemble into a natural transformation.

At a double chain complex `Q`, define \(c_Q\) to be `rowLayerCycleMap Q k p`,
the map on cycles induced by the surviving-summand inclusion
`rowLayerInclusion Q k p`. With the native total cycle-class projection
\(\pi:Z_{p+k}(\operatorname{Tot}L_kQ)\to H_{p+k}(\operatorname{Tot}L_kQ)\),
the component is \(Z_p(Q_k)\xrightarrow{c_Q}Z_{p+k}(\operatorname{Tot}L_kQ)
\xrightarrow{\pi}H_{p+k}(\operatorname{Tot}L_kQ)\).
Naturality uses the earned homology functor, with no given homology isomorphism. -/
noncomputable def rowLayerCycleClassNatTrans :
    rowLayerOriginalCyclesFunctor C k p ⟶ rowLayerHomologyFunctor C k p where
  app Q := by
    letI := Q.property
    exact rowLayerCycleMap Q.obj k p ≫
      ((rowLayerBicomplex Q.obj k).total (ComplexShape.down ℤ)).homologyπ (p + k)
  naturality {Q R} f := by
    letI := Q.property
    letI := R.property
    exact (rowLayerCycleClass_naturality (k := k) (f.hom.f k) p).symm

/-- Each component of the natural layer class map is an epimorphism.

This is the closed row-layer cycle-to-homology epimorphism applied to the
actual object of the full subcategory. -/
instance rowLayerCycleClassNatTrans_app_epi
    (Q : (rowLayerTotalProperty C k).FullSubcategory) :
    Epi ((rowLayerCycleClassNatTrans C k p).app Q) := by
  letI := Q.property
  exact rowLayerCycleMap_homologyπ_epi Q.obj k p

/-- The whole natural layer class map is an epimorphism in the functor category.

The native pointwise constructor derives this from its epimorphic components. -/
instance rowLayerCycleClassNatTrans_epi : Epi (rowLayerCycleClassNatTrans C k p) :=
  NatTrans.epi_of_epi_app _

end ChainComplex
