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
variable [(rowLayerBicomplex (mapBicomplex F Q) k).HasTotal
  (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex F R) k).HasTotal
  (ComplexShape.down ℤ)]

/-- The coefficient class map is natural for an actual original row map.

Let \(C,D\) be abelian, \(F:C\to D\) additive, and
\(Q,R\in\operatorname{ChainComplex}(\operatorname{ChainComplex}(C,\mathbb Z),\mathbb N)\).
For row \(k\) and degree \(p\), assume the totals of \(L_k(FQ)\) and
\(L_k(FR)\) exist. In each mapped row, the kernel comparison
\(\kappa:FZ_p(Q_k)\to Z_p(FQ_k)\) is followed by the inclusion-induced
cycle map into the total and its homology projection; this defines \(e_{F,Q}\).
The short-complex cycle version and the homology charts \(h_{F,Q},h_{F,R}\)
identify the same classes around total degree \(p+k\).
For \(f:Q_k\to R_k\), the corresponding short-complex map \(f_S\) gives
\(\widetilde H(Ff)=h_{F,Q};H(f_S);h_{F,R}^{-1}\), and
\(F(Z_p(f));e_{F,R}=e_{F,Q};\widetilde H(Ff)\). -/
@[reassoc]
theorem rowLayerCoefficientClassMap_functorial (f : Q.X k ⟶ R.X k) (p : ℤ) :
    F.map (HomologicalComplex.cyclesMap f p) ≫ rowLayerCoefficientClassMap F R k p =
      rowLayerCoefficientClassMap F Q k p ≫ rowLayerHomologyTransport (k := k)
        ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map f) p := by
  dsimp only [rowLayerCoefficientClassMap]
  rw [← Category.assoc,
    HomologicalComplex.cycleCoefficientComparison_naturality, Category.assoc,
    ← rowLayerCycleClass_naturality (Q := mapBicomplex F Q)
      (R := mapBicomplex F R) (k := k)
      ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map f) p]
  simp only [Category.assoc]

variable (G : C ⥤ D) [G.Additive]
variable [(rowLayerBicomplex (mapBicomplex G Q) k).HasTotal
  (ComplexShape.down ℤ)]

/-- A coefficient natural transformation induces the actual mapped-layer class square.

For abelian \(C,D\), additive \(F,G:C\to D\), and \(\alpha:F\to G\), fix
\(Q\in\operatorname{ChainComplex}(\operatorname{ChainComplex}(C,\mathbb Z),\mathbb N)\),
row \(k\in\mathbb N\), and degree \(p\in\mathbb Z\). Assume both mapped single-layer totals
exist. The class map \(e_F:FZ_p(Q_k)\to H_{p+k}(\operatorname{Tot}L_k(FQ))\)
is kernel comparison followed by inclusion-induced total cycles and
homology projection; \(e_G\) is constructed in the same way.
The adjacent short complexes use degrees \(p+1+k,p+k,p-1+k\), with homology
charts \(h_F,h_G\). The mapped row transformation \(\alpha_{Q_k}\) induces
\(a_S\) between these short complexes, so
\(\widetilde H(\alpha_{Q_k})=h_F;H(a_S);h_G^{-1}\).
The equality is \(\alpha_{Z_p(Q_k)};e_G=e_F;\widetilde H(\alpha_{Q_k})\). -/
@[reassoc]
theorem rowLayerCoefficientClassMap_coefficient_naturality (α : F ⟶ G) (p : ℤ) :
    α.app ((Q.X k).cycles p) ≫ rowLayerCoefficientClassMap G Q k p =
      rowLayerCoefficientClassMap F Q k p ≫ rowLayerHomologyTransport (k := k)
        ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (Q.X k)) p := by
  dsimp only [rowLayerCoefficientClassMap]
  rw [← Category.assoc, HomologicalComplex.cycleCoefficientComparison_natTrans,
    Category.assoc, ← rowLayerCycleClass_naturality (Q := mapBicomplex F Q)
      (R := mapBicomplex G Q) (k := k)
      ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (Q.X k)) p]
  simp only [Category.assoc]

end ChainComplex
