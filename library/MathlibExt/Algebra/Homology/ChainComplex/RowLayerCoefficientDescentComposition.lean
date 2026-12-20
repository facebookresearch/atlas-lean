/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerCoefficientDescentNaturality
public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientObservableComposition

/-!
# Exact descent under row maps and composite coefficient functors

The coefficient homology descent is characterized by its value on the existing coefficient
class map. This gives compatibility with postcomposition and arbitrary row maps. For two
successive coefficient functors the native cycle comparison transports the observable;
the original row-layer descent laws then identify the two homology descendants.

\(T_{c_e}D_H(a)=D_G(O_F(a))e_X\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {E : Type u₃} [Category.{v₃} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive]
variable (Q R : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex R k).HasTotal (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex F Q) k).HasTotal (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex F R) k).HasTotal (ComplexShape.down ℤ)]

/-- Postcomposition of the original observable gives postcomposition of its coefficient
homology descendant.

\(D_F(au)=D_F(a)F(u)\).

Source: derived here. -/
theorem rowLayerCoefficientDescHomology_comp (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    {X Y : C} (a : (Q.X k).cycles p ⟶ X)
    (ha : RowCycleBoundaryVanishes Q k p a) (u : X ⟶ Y) :
    rowLayerCoefficientDescHomology F Q k p a ha ≫ F.map u =
      rowLayerCoefficientDescHomology F Q k p (a ≫ u)
        (by simpa only [RowCycleBoundaryVanishes, Category.assoc, zero_comp] using
          congrArg (fun f => f ≫ u) ha) := by
  apply rowLayerCoefficientDescHomology_unique (F := F) (Q := Q) (k := k) p (a ≫ u)
    (by simpa only [RowCycleBoundaryVanishes, Category.assoc, zero_comp] using
      congrArg (fun f => f ≫ u) ha)
  rw [← Category.assoc, rowLayerCoefficientDescHomology_characteristic, ← F.map_comp]

/-- A row map preserving the original observable preserves its coefficient descendant.

\(T_{F(f)}D_F(b)=D_F(a)\quad\text{when }\operatorname{Cy}(f)b=a\).

Source: derived here. -/
theorem rowLayerCoefficientDescHomology_functorial (f : Q.X k ⟶ R.X k) (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    [PreservesLimit (parallelPair ((R.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    {X : C} (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a)
    (b : (R.X k).cycles p ⟶ X) (hb : RowCycleBoundaryVanishes R k p b)
    (h : HomologicalComplex.cyclesMap f p ≫ b = a) :
    rowLayerHomologyTransport (Q := mapBicomplex F Q) (R := mapBicomplex F R) (k := k)
        ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map f) p ≫
      rowLayerCoefficientDescHomology F R k p b hb =
        rowLayerCoefficientDescHomology F Q k p a ha := by
  apply rowLayerCoefficientDescHomology_unique (F := F) (Q := Q) (k := k) p a ha
  rw [← Category.assoc,
    ← rowLayerCoefficientClassMap_functorial (F := F) (Q := Q) (R := R) (k := k) f p,
    Category.assoc, rowLayerCoefficientDescHomology_characteristic, ← F.map_comp, h]

variable (G : D ⥤ E) [G.Additive] (H : C ⥤ E) [H.Additive]
variable [(rowLayerBicomplex (mapBicomplex G (mapBicomplex F Q)) k).HasTotal
  (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex H Q) k).HasTotal (ComplexShape.down ℤ)]

/-- Successive coefficient descent agrees with descent for the isomorphic composite
functor through the actual native coefficient-complex comparison.

\(T_{c_e}D_H(a)=D_G(O_F(a))e_X\).

Source: derived here. -/
theorem rowLayerCoefficientDescHomology_comp_iso (e : F ⋙ G ≅ H) (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    [PreservesLimit (parallelPair
      (((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (Q.X k)).d p
        ((ComplexShape.down ℤ).next p)) 0) G]
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) H]
    {X : C} (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a) :
    rowLayerHomologyTransport
        (Q := mapBicomplex G (mapBicomplex F Q)) (R := mapBicomplex H Q) (k := k)
        ((Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℤ)).app (Q.X k)).hom p ≫
      rowLayerCoefficientDescHomology H Q k p a ha =
    rowLayerCoefficientDescHomology G (mapBicomplex F Q) k p
        (cycleCoefficientObservable F (Q.X k) p a)
        (rowCycleBoundaryVanishes_coefficient (F := F) (Q := Q) (k := k) p a ha) ≫
      e.hom.app X := by
  let Q₂ := mapBicomplex G (mapBicomplex F Q)
  let QH := mapBicomplex H Q
  let f := ((Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℤ)).app (Q.X k)).hom
  let aF := cycleCoefficientObservable F (Q.X k) p a
  have haF : RowCycleBoundaryVanishes (mapBicomplex F Q) k p aF :=
    rowCycleBoundaryVanishes_coefficient (F := F) (Q := Q) (k := k) p a ha
  let aGF := cycleCoefficientObservable G
    ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (Q.X k)) p aF
  have haGF : RowCycleBoundaryVanishes Q₂ k p aGF :=
    rowCycleBoundaryVanishes_coefficient (F := G) (Q := mapBicomplex F Q) (k := k) p aF haF
  let aH := cycleCoefficientObservable H (Q.X k) p a
  have haH : RowCycleBoundaryVanishes QH k p aH :=
    rowCycleBoundaryVanishes_coefficient (F := H) (Q := Q) (k := k) p a ha
  have hpost : RowCycleBoundaryVanishes Q₂ k p (aGF ≫ e.hom.app X) := by
    simpa only [RowCycleBoundaryVanishes, Category.assoc, zero_comp] using
      congrArg (fun g => g ≫ e.hom.app X) haGF
  have hc : HomologicalComplex.cyclesMap f p ≫ aH = aGF ≫ e.hom.app X :=
    cycleCoefficientObservable_comp_iso F G H (Q.X k) p e a
  have hn := rowLayerDescHomology_naturality (Q := Q₂) (R := QH) (k := k)
    f p (aGF ≫ e.hom.app X) hpost aH haH hc
  have hcomp := rowLayerDescHomology_comp (Q := Q₂) (k := k) p aGF haGF (e.hom.app X)
  change rowLayerHomologyTransport (Q := Q₂) (R := QH) (k := k) f p ≫
      rowLayerDescHomology QH k p aH haH =
    rowLayerDescHomology Q₂ k p aGF haGF ≫ e.hom.app X
  exact hn.trans hcomp.symm

end ChainComplex
