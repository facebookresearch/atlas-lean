/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerHomologyDetection

/-!
# Descending original row-cycle maps to layer homology

A map out of original row cycles descends when it kills the original boundaries.
The construction uses native short-complex homology descent, transported through
the canonical row and total-layer charts. The closed class epimorphism makes the
result unique and identifies compatible compositions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]

/-- The native row-short-complex cycle chart gives the same cycles as the row.

Its inverse converts short-complex cycles into the original \(Z_p(Q_k)\). -/
noncomputable abbrev rowLayerOriginalCyclesChart (p : ℤ) :
    (Q.X k).cycles p ≅ (rowLayerRowShortComplex Q k p).cycles :=
  (Q.X k).cyclesIsoSc' (p + 1) p (p - 1) (by simp) (by simp)

/-- Killing short-complex boundaries is the independent condition for a row-cycle functional.

For \(a:Z_p(Q_k)\to X\), it requires that the original incoming differential,
viewed in the native row-cycle chart, has zero composite with \(a\). -/
def RowCycleBoundaryVanishes (p : ℤ) {X : C} (a : (Q.X k).cycles p ⟶ X) : Prop :=
  (rowLayerRowShortComplex Q k p).toCycles ≫
    (rowLayerOriginalCyclesChart Q k p).inv ≫ a = 0

/-- A functional that kills original row boundaries descends to actual layer homology.

The map is constructed by native short-complex homology descent, then transported
along the row-short-complex isomorphism and total-layer homology chart. -/
noncomputable def rowLayerDescHomology (p : ℤ) {X : C}
    (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a) :
    ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homology (p + k) ⟶ X :=
  (rowLayerTotalHomologyChart Q k p).hom ≫
    ShortComplex.homologyMap (rowLayerShortComplexIso Q k p).inv ≫
      (rowLayerRowShortComplex Q k p).descHomology
        ((rowLayerOriginalCyclesChart Q k p).inv ≫ a) ha

/-- The descended map recovers the original functional on every row cycle class.

Let \(C\) be abelian,
\(Q\in\operatorname{ChainComplex}(\operatorname{ChainComplex}(C,\mathbb Z),\mathbb N)\),
\(k\in\mathbb N\), \(p\in\mathbb Z\), and \(X\in C\).
Assume the single layer \(L_kQ\) has its total. Let \(a:Z_p(Q_k)\to X\)
kill the incoming boundary map \(\partial:(Q_k)_{p+1}\to Z_p(Q_k)\)
through the row short-complex cycle chart: \(\partial;a=0\).
Write \(c_Q:Z_p(Q_k)\to Z_{p+k}(\operatorname{Tot}L_kQ)\) for the
inclusion-induced cycle map and \(e_Q=c_Q;\pi_{\rm tot}\) for its class map.
The constructed descent satisfies \(e_Q;\operatorname{desc}(a)=a\). -/
@[reassoc]
theorem rowLayerCycleClass_descHomology (p : ℤ) {X : C}
    (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a) :
    (rowLayerCycleMap Q k p ≫
      ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyπ (p + k)) ≫
        rowLayerDescHomology Q k p a ha = a := by
  dsimp only [rowLayerDescHomology]
  simp only [Category.assoc]
  rw [rowLayerCycleClass_homologyChart_assoc,
    ShortComplex.homologyπ_naturality_assoc]
  erw [ShortComplex.π_descHomology]
  simp only [rowLayerShortComplexCycleMap, rowLayerOriginalCyclesChart,
    Category.assoc, ← ShortComplex.cyclesMap_comp_assoc,
    Iso.hom_inv_id, ShortComplex.cyclesMap_id, Category.id_comp,
    Iso.hom_inv_id_assoc]

/-- The descent is uniquely characterized by its action on original row-cycle classes.

Let \(C\) be abelian and
\(Q\in\operatorname{ChainComplex}(\operatorname{ChainComplex}(C,\mathbb Z),\mathbb N)\).
For \(k\in\mathbb N\), \(p\in\mathbb Z\), and \(X\in C\), assume
\(L_kQ\) has its total. Let
\(a:Z_p(Q_k)\to X\) annihilate the incoming boundary map
\(\partial:(Q_k)_{p+1}\to Z_p(Q_k)\), obtained from the row short
complex through its cycle chart: \(\partial;a=0\). Write
\(e_Q=c_{k,p};\pi:Z_p(Q_k)\to H_{p+k}(\operatorname{Tot}L_kQ)\)
for the inclusion-induced cycle map followed by homology projection.
Every \(b:H_{p+k}(\operatorname{Tot}L_kQ)\to X\) with \(e_Q;b=a\)
equals the constructed descent \(\operatorname{desc}(a)\). -/
theorem rowLayerDescHomology_unique (p : ℤ) {X : C}
    (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a)
    (b : ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homology (p + k) ⟶ X)
    (hb : (rowLayerCycleMap Q k p ≫
      ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyπ (p + k)) ≫ b = a) :
    b = rowLayerDescHomology Q k p a ha := by
  apply rowLayerHomology_hom_ext Q k p
  exact hb.trans (rowLayerCycleClass_descHomology Q k p a ha).symm

/-- Postcomposition of a descended map is computed on the original cycle functional.

Let `Q` be a double chain complex whose row `k` layer has its total, and let
\(a:Z_p(Q_k)\to X\) kill the incoming boundary map
\(\partial_Q:(Q_k)_{p+1}\to Z_p(Q_k)\). The short-complex descent transported
to total homology is \(\operatorname{desc}(a):H_{p+k}(\operatorname{Tot}L_kQ)\to X\).
For \(u:X\to Y\), the map \(a\gg u\) also kills \(\partial_Q\), and
\(\operatorname{desc}(a)\gg u=\operatorname{desc}(a\gg u)\). -/
theorem rowLayerDescHomology_comp (p : ℤ) {X Y : C}
    (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a) (u : X ⟶ Y) :
    rowLayerDescHomology Q k p a ha ≫ u =
      rowLayerDescHomology Q k p (a ≫ u)
        (by simpa only [RowCycleBoundaryVanishes, Category.assoc, zero_comp] using
          congrArg (fun f => f ≫ u) ha) := by
  apply rowLayerDescHomology_unique Q k p
  rw [← Category.assoc, rowLayerCycleClass_descHomology]

variable {Q} {R : ChainComplex (ChainComplex C ℤ) ℕ}
variable [(rowLayerBicomplex R k).HasTotal (ComplexShape.down ℤ)]

/-- Compatibility of original cycle functionals gives compatibility of their descents.

For a row map \(f:Q_k\to R_k\), suppose both row layers have their totals.
Let \(a:Z_p(Q_k)\to X\) and \(b:Z_p(R_k)\to X\) kill the respective incoming
boundaries \(\partial_Q:(Q_k)_{p+1}\to Z_p(Q_k)\) and
\(\partial_R:(R_k)_{p+1}\to Z_p(R_k)\). Their transported descents have sources
\(H_{p+k}(\operatorname{Tot}L_kQ)\) and \(H_{p+k}(\operatorname{Tot}L_kR)\).
If \(Z_p(f)\gg b=a\), then the homology transport induced by the charted
short-complex map satisfies \(\widetilde H(f)\gg\operatorname{desc}(b)=\operatorname{desc}(a)\). -/
@[reassoc]
theorem rowLayerDescHomology_naturality (f : Q.X k ⟶ R.X k) (p : ℤ) {X : C}
    (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a)
    (b : (R.X k).cycles p ⟶ X) (hb : RowCycleBoundaryVanishes R k p b)
    (h : HomologicalComplex.cyclesMap f p ≫ b = a) :
    rowLayerHomologyTransport (k := k) f p ≫ rowLayerDescHomology R k p b hb =
      rowLayerDescHomology Q k p a ha := by
  apply rowLayerDescHomology_unique Q k p a ha
  rw [← Category.assoc, rowLayerCycleClass_naturality, Category.assoc,
    rowLayerCycleClass_descHomology, h]

end ChainComplex
