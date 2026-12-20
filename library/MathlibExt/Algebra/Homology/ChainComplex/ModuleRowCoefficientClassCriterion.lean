/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.ModuleCycleClassImageCriterion
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialCoefficientClass

/-!
# A sharp coefficient criterion for reaching layer homology

The coefficient cycle comparison need not be surjective onto mapped cycles.
Nevertheless, its composite reaches mapped-layer homology exactly when every
cycle is represented by an original coefficient cycle modulo a boundary. This
criterion places no kernel-preservation or flatness hypothesis on the functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {R : Type v} [Ring R] (F : C ⥤ ModuleCat.{v} R) [F.Additive]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex (mapBicomplex F Q) k).HasTotal
  (ComplexShape.down ℤ)]

/-- Original coefficient cycles map to the explicit short-complex cycles of the mapped layer.

Let `F` be additive and let the mapped layer of the double chain complex `Q`
have its total. At row `k` and degree `p`, let \(S_F\) be the short complex
of \(\operatorname{Tot}L_k(FQ)\) in degrees \(p+1+k,p+k,p-1+k\).
The map is \(FZ_p(Q_k)\xrightarrow{\kappa}Z_p(FQ_k)
\xrightarrow{c'_F}Z(S_F)\), where \(\kappa\) is the kernel comparison and
\(c'_F\) is induced by the surviving-row inclusion through the cycle charts. -/
noncomputable def rowLayerCoefficientShortCycles (p : ℤ) :
    F.obj ((Q.X k).cycles p) ⟶
      (rowLayerTotalShortComplex (mapBicomplex F Q) k p).cycles :=
  HomologicalComplex.cycleCoefficientComparison F (Q.X k) p ≫
    rowLayerShortComplexCycleMap (mapBicomplex F Q) k p

/-- The coefficient class map agrees with the explicit short-complex class map under the chart.

Let \(C\) be abelian, \(R\) a ring, \(F:C\to\operatorname{ModuleCat}(R)\)
additive, \(Q\in\operatorname{ChainComplex}(\operatorname{ChainComplex}(C,\mathbb Z),
\mathbb N)\), \(k\in\mathbb N\), and \(p\in\mathbb Z\).
Assume the mapped single layer \(L_k(FQ)\) has its total. Let \(S_F\) be
its adjacent short complex in degrees \(p+1+k,p+k,p-1+k\), with chart
\(h_F:H_{p+k}(\operatorname{Tot}L_k(FQ))\to H(S_F)\).
The kernel comparison \(\kappa:FZ_p(Q_k)\to Z_p(FQ_k)\) is followed either
by the inclusion-induced total cycle map \(c_F\) or by its short-complex
cycle version \(c'_F:Z_p(FQ_k)\to Z(S_F)\).
With \(e_F=\kappa;c_F;\pi_{\rm tot}\), the equality is
\(e_F;h_F=(\kappa;c'_F);\pi_{\rm short}\). -/
@[reassoc]
theorem rowLayerCoefficientClass_homologyChart (p : ℤ) :
    rowLayerCoefficientClassMap F Q k p ≫
      (rowLayerTotalHomologyChart (mapBicomplex F Q) k p).hom =
        rowLayerCoefficientShortCycles F Q k p ≫
          (rowLayerTotalShortComplex (mapBicomplex F Q) k p).homologyπ := by
  dsimp only [rowLayerCoefficientClassMap, rowLayerCoefficientShortCycles]
  simpa only [Category.assoc] using congrArg
    (fun m => HomologicalComplex.cycleCoefficientComparison F (Q.X k) p ≫ m)
    (rowLayerCycleClass_homologyChart k (mapBicomplex F Q) p)

/-- Coefficient cycles reach layer homology exactly when every class has a
coefficient representative.

Let \(C\) be abelian, \(R\) a ring, and \(F:C\to\operatorname{ModuleCat}(R)\) additive.
Let \(Q\) be a double chain complex, \(k\in\mathbb N\), \(p\in\mathbb Z\), and assume
the mapped single layer \(L_k(FQ)\) has its total. Write \(S\) for its short complex
in degrees \(p+1+k,p+k,p-1+k\).
The outgoing-kernel comparison is
\(\kappa:=\mathrm{cycleCoefficientComparison}\ F\ Q_k\ p:FZ_p(Q_k)\to Z_p(FQ_k)\);
it is characterized by \(\kappa;i_p(FQ_k)=F(i_p(Q_k))\), where \(i_p\) includes cycles.
The surviving-summand inclusion `rowLayerInclusion (mapBicomplex F Q) k p`
induces the total cycle map \(c_{\rm tot}:=\mathrm{rowLayerCycleMap}\ (FQ)\ k\ p\)
and its short-complex version
\(c':=\mathrm{rowLayerShortComplexCycleMap}\ (FQ)\ k\ p:Z_p(FQ_k)\to Z(S)\).
Let \(\pi:=S.\mathrm{homology}\pi\) be the native class projection and let
\(\pi_{\rm tot}\) be the total-cycle class projection.
The map tested for epimorphy is
`rowLayerCoefficientClassMap F Q k p` \(=\kappa;c_{\rm tot};\pi_{\rm tot}\).
Under `rowLayerTotalHomologyChart (mapBicomplex F Q) k p` it is \((\kappa;c');\pi\).
It is epic exactly when every \(z\in Z(S)\) admits \(x\in FZ_p(Q_k)\) such that
\(\pi(z-(\kappa;c')(x))=0\).
Additional mapped cycles are allowed; no kernel-preservation or flatness hypothesis is used. -/
theorem rowLayerCoefficientClass_epi_iff (p : ℤ) :
    Epi (rowLayerCoefficientClassMap F Q k p) ↔
      ∀ z : (rowLayerTotalShortComplex (mapBicomplex F Q) k p).cycles,
        ∃ x : F.obj ((Q.X k).cycles p),
          (rowLayerTotalShortComplex (mapBicomplex F Q) k p).homologyπ
            (z - rowLayerCoefficientShortCycles F Q k p x) = 0 := by
  have h : Epi (rowLayerCoefficientClassMap F Q k p) ↔
      Epi ((rowLayerTotalShortComplex (mapBicomplex F Q) k p).cycleClassMap
        (rowLayerCoefficientShortCycles F Q k p)) := by
    rw [CategoryTheory.ShortComplex.cycleClassMap,
      ← rowLayerCoefficientClass_homologyChart]
    exact (epi_comp_iff_of_isIso (rowLayerCoefficientClassMap F Q k p)
      (rowLayerTotalHomologyChart (mapBicomplex F Q) k p).hom).symm
  exact h.trans (CategoryTheory.ShortComplex.cycleClassMap_epi_iff
    (rowLayerTotalShortComplex (mapBicomplex F Q) k p)
    (rowLayerCoefficientShortCycles F Q k p))

end ChainComplex
