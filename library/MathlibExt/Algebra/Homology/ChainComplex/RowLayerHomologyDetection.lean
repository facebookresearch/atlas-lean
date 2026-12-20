/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialClassMap
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerCoefficientClassMap

/-!
# Detecting maps out of row-layer homology

The canonical row-cycle class epimorphism detects equalities, zero maps, and
compatibility of maps out of layer homology. The coefficient version requires
preservation only of the outgoing kernel. These criteria use the actual cycle
class maps and do not require a preselected map or isomorphism on homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]

/-- Row cycle classes detect equality of arbitrary maps out of layer homology.

For a double chain complex `Q`, row `k`, degree `p`, and an object `X`,
suppose \(L_kQ\) has its total. Write
\(e_Q:Z_p(Q_k)\to H_{p+k}(\operatorname{Tot}L_kQ)\) for the inclusion-induced cycle map
followed by homology projection. For \(a,b:H_{p+k}(\operatorname{Tot}L_kQ)\to X\),
\(e_Q\gg a=e_Q\gg b\) implies \(a=b\), since \(e_Q\) is epi. -/
theorem rowLayerHomology_hom_ext (p : ℤ) {X : C}
    (a b : ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homology (p + k) ⟶ X)
    (h : (rowLayerCycleMap Q k p ≫
        ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyπ (p + k)) ≫ a =
      (rowLayerCycleMap Q k p ≫
        ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyπ (p + k)) ≫ b) :
    a = b := by
  haveI := rowLayerCycleMap_homologyπ_epi Q k p
  exact (cancel_epi _).mp h

/-- A map out of layer homology is zero exactly when it vanishes on row cycle classes.

For a double chain complex `Q` whose row layer has its total, let
\(e_Q:Z_p(Q_k)\to H_{p+k}(\operatorname{Tot}L_kQ)\) be the inclusion-induced
cycle map followed by homology projection. Each
\(a:H_{p+k}(\operatorname{Tot}L_kQ)\to X\) satisfies
\(a=0\Longleftrightarrow e_Q\gg a=0\). -/
theorem rowLayerHomology_eq_zero_iff (p : ℤ) {X : C}
    (a : ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homology (p + k) ⟶ X) :
    a = 0 ↔ (rowLayerCycleMap Q k p ≫
      ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyπ (p + k)) ≫ a = 0 := by
  constructor
  · rintro rfl
    exact comp_zero
  · intro h
    apply rowLayerHomology_hom_ext Q k p a 0
    simpa only [comp_zero] using h

variable {Q} {R : ChainComplex (ChainComplex C ℤ) ℕ}
variable [(rowLayerBicomplex R k).HasTotal (ComplexShape.down ℤ)]

/-- The action on row cycle classes uniquely identifies the canonical homology transport.

For a row map \(f:Q_k\to R_k\), suppose both row layers have their totals.
Let \(e_Q:Z_p(Q_k)\to H_{p+k}(\operatorname{Tot}L_kQ)\) and
\(e_R:Z_p(R_k)\to H_{p+k}(\operatorname{Tot}L_kR)\) be their cycle-class maps.
Let \(S_Q,S_R\) be the short complexes of \(\operatorname{Tot}L_kQ\) and
\(\operatorname{Tot}L_kR\) in degrees \(p+1+k,p+k,p-1+k\).
Let \(s:S_Q\to S_R\) be the short-complex map obtained by conjugating
\(\operatorname{sc}(f)\) with the three degree charts. Transporting \(H(s)\)
through the adjacent homology charts defines \(\widetilde H(f)\).
Each \(a:H_{p+k}(\operatorname{Tot}L_kQ)\to H_{p+k}(\operatorname{Tot}L_kR)\)
with \(e_Q\gg a=Z_p(f)\gg e_R\) equals \(\widetilde H(f)\). -/
theorem rowLayerHomologyTransport_unique (f : Q.X k ⟶ R.X k) (p : ℤ)
    (a : ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homology (p + k) ⟶
      ((rowLayerBicomplex R k).total (ComplexShape.down ℤ)).homology (p + k))
    (h : (rowLayerCycleMap Q k p ≫
        ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyπ (p + k)) ≫ a =
      HomologicalComplex.cyclesMap f p ≫ rowLayerCycleMap R k p ≫
        ((rowLayerBicomplex R k).total (ComplexShape.down ℤ)).homologyπ (p + k)) :
    a = rowLayerHomologyTransport (k := k) f p := by
  apply rowLayerHomology_hom_ext Q k p
  exact h.trans (rowLayerCycleClass_naturality (k := k) f p).symm

end ChainComplex

namespace ChainComplex

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex (mapBicomplex F Q) k).HasTotal
  (ComplexShape.down ℤ)]

/-- Coefficient cycle classes detect equality with only outgoing-kernel preservation.

For an additive functor `F`, a double chain complex `Q`, row `k`, and degree `p`,
suppose the mapped layer has its total and `F` preserves the kernel of
\(Q_{k,p}\to Q_{k,p-1}\). The kernel comparison followed by the inclusion-induced
class map is \(e_F:FZ_p(Q_k)\to H_{p+k}(\operatorname{Tot}L_k(FQ))\).
It is epi, so \(e_F\gg a=e_F\gg b\) detects equality of maps from this homology.
The target is degree-\(p+k\) homology of the mapped layer total,
rather than \(F(H_{p+k}(\operatorname{Tot}L_kQ))\). -/
theorem rowLayerCoefficientClass_hom_ext (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p (p - 1)) 0) F] {X : D}
    (a b : ((rowLayerBicomplex (mapBicomplex F Q) k).total
      (ComplexShape.down ℤ)).homology (p + k) ⟶ X)
    (h : rowLayerCoefficientClassMap F Q k p ≫ a =
      rowLayerCoefficientClassMap F Q k p ≫ b) : a = b := by
  haveI := rowLayerCoefficientClassMap_epi F Q k p
  exact (cancel_epi _).mp h

/-- The outgoing row kernel suffices to detect a zero coefficient-layer homology map.

Let \(C,D\) be abelian, \(F:C\to D\) additive, and
\(Q\in\operatorname{ChainComplex}(\operatorname{ChainComplex}(C,\mathbb Z),\mathbb N)\).
At row \(k\) and degree \(p\), assume that \(F\) preserves the kernel of
\(d:Q_{k,p}\to Q_{k,p-1}\). For the actual total of \(L_k(FQ)\),
let \(\kappa_F:FZ_p(Q_k)\to Z_p(FQ_k)\) be the kernel comparison.
Let \(c_{k,p}:Z_p(FQ_k)\to Z_{p+k}(\operatorname{Tot}L_k(FQ))\)
be the cycle map induced by inclusion of the surviving summand, and let
\(\pi:Z_{p+k}(\operatorname{Tot}L_k(FQ))\to H_{p+k}(\operatorname{Tot}L_k(FQ))\)
be the homology projection. Put \(e=\kappa_F\gg c_{k,p}\gg\pi\). Every
\(a:H_{p+k}(\operatorname{Tot}L_k(FQ))\to X\), \(X\in D\), satisfies
\(a=0\iff e\gg a=0\). No preservation of homology is required. -/
theorem rowLayerCoefficientClass_eq_zero_iff (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p (p - 1)) 0) F] {X : D}
    (a : ((rowLayerBicomplex (mapBicomplex F Q) k).total
      (ComplexShape.down ℤ)).homology (p + k) ⟶ X) :
    a = 0 ↔ rowLayerCoefficientClassMap F Q k p ≫ a = 0 := by
  constructor
  · rintro rfl
    exact comp_zero
  · intro h
    apply rowLayerCoefficientClass_hom_ext F Q k p a 0
    simpa only [comp_zero] using h

end ChainComplex
