/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerCoefficientClassMap
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialClassMap

/-!
# Naturality of coefficient classes in row-layer homology

The homology transport is constructed from the original row map. Combining it
with the native coefficient-cycle comparison proves the class-map square without
an independently assumed total-complex or homology map. Coefficient natural
transformations give a second square between the mapped row layers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable {Q R : ChainComplex (ChainComplex C ℤ) ℕ} (k : ℕ)
variable [(rowLayerBicomplex (coefficientRowObject F Q) k).HasTotal
  (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (coefficientRowObject F R) k).HasTotal
  (ComplexShape.down ℤ)]

/-- The coefficient class map is natural for an actual original row map.

For \(f:Q_k\to R_k\), the square is
\(F(Z(f))e_{F,R}=e_{F,Q}\widetilde H(Ff)\). The right-hand homology
map is constructed by the native short-complex chart, not assumed. -/
@[reassoc]
theorem rowLayerCoefficientClassMap_functorial (f : Q.X k ⟶ R.X k) (p : ℤ) :
    F.map (HomologicalComplex.cyclesMap f p) ≫ rowLayerCoefficientClassMap F R k p =
      rowLayerCoefficientClassMap F Q k p ≫ rowLayerHomologyTransport (k := k)
        ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map f) p := by
  dsimp only [rowLayerCoefficientClassMap]
  rw [← Category.assoc,
    HomologicalComplex.cycleCoefficientComparison_naturality, Category.assoc,
    ← rowLayerCycleClass_naturality
      ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map f) p]
  simp only [Category.assoc]

variable (G : C ⥤ D) [G.Additive]
variable [(rowLayerBicomplex (coefficientRowObject G Q) k).HasTotal
  (ComplexShape.down ℤ)]

/-- A coefficient natural transformation induces the actual mapped-layer class square.

For \(\alpha:F\to G\), it is
\(\alpha_{Z_p(Q_k)}e_G=e_F\widetilde H(\alpha_{Q_k})\).
The original row is fixed; the two homology targets are those of its mapped layers. -/
@[reassoc]
theorem rowLayerCoefficientClassMap_coefficient_naturality (α : F ⟶ G) (p : ℤ) :
    α.app ((Q.X k).cycles p) ≫ rowLayerCoefficientClassMap G Q k p =
      rowLayerCoefficientClassMap F Q k p ≫ rowLayerHomologyTransport (k := k)
        ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (Q.X k)) p := by
  dsimp only [rowLayerCoefficientClassMap]
  rw [← Category.assoc, HomologicalComplex.cycleCoefficientComparison_natTrans,
    Category.assoc, ← rowLayerCycleClass_naturality
      ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (Q.X k)) p]
  simp only [Category.assoc]

end ChainComplex
