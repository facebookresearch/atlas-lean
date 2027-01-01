/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerShortComplexFunctor

/-!
# Functorial layer homology from the original row map

The short-complex chart gives a homology map between two row-layer totals directly
from a map of their original rows. The original cycle-to-layer class epimorphism
commutes with this map. The construction uses the native short-complex homology
map and the native change-of-adjacent-index charts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]

/-- The native adjacent-index chart computes layer homology in the explicit short complex.

It identifies \(H_{p+k}(\operatorname{Tot}L_k(Q))\) with the homology of
the three terms in degrees \(p+1+k,p+k,p-1+k\). -/
noncomputable def rowLayerTotalHomologyChart (p : ℤ) :
    ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homology (p + k) ≅
      (rowLayerTotalShortComplex Q k p).homology :=
  ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyIsoSc'
    (p + 1 + k) (p + k) (p - 1 + k)
    (by simp [add_assoc, add_comm, add_left_comm])
    (by simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm])

/-- Row cycles map into the explicit short-complex cycles by the canonical inclusion.

The map is the native cycle map of the row-short-complex chart, precomposed with
the original row's adjacent-index cycle chart. -/
noncomputable def rowLayerShortComplexCycleMap (p : ℤ) :
    (Q.X k).cycles p ⟶ (rowLayerTotalShortComplex Q k p).cycles :=
  ((Q.X k).cyclesIsoSc' (p + 1) p (p - 1) (by simp) (by simp)).hom ≫
    ShortComplex.cyclesMap (rowLayerShortComplexIso Q k p).hom

/-- Let \(S_Q\) be the short complex of \(\operatorname{Tot}L_kQ\) in degrees
\(p+1+k,p+k,p-1+k\). Its cycle inclusion is \(\iota_S:Z(S_Q)\to(S_Q)_2\).

The row inclusion \(j_Q:Q_{k,p}\to(\operatorname{Tot}L_kQ)_{p+k}\) induces
\(c'_Q:Z_p(Q_k)\to Z(S_Q)\). With \(\iota_Q:Z_p(Q_k)\to Q_{k,p}\),
the characteristic equation is \(c'_Q\gg\iota_S=\iota_Q\gg j_Q\). -/
@[reassoc (attr := simp)]
theorem rowLayerShortComplexCycleMap_iCycles (p : ℤ) :
    rowLayerShortComplexCycleMap Q k p ≫
      (rowLayerTotalShortComplex Q k p).iCycles =
      (Q.X k).iCycles p ≫ rowLayerInclusion Q k p := by
  simp only [rowLayerShortComplexCycleMap, Category.assoc,
    ShortComplex.cyclesMap_i,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  rfl

variable {Q} {R : ChainComplex (ChainComplex C ℤ) ℕ}
variable [(rowLayerBicomplex R k).HasTotal (ComplexShape.down ℤ)]

/-- The inclusion-induced cycle maps commute with the actual transported row map.

For \(f:Q_k\to R_k\), let `S_Q`,`S_R` be the total-layer short complexes in
degrees \(p+1+k,p+k,p-1+k\). Define `e_Q`,`e_R` to be the actual
`rowLayerShortComplexIso Q k p` and `rowLayerShortComplexIso R k p`.
Their forward components are the three surviving-summand inclusions from
the row short complexes in degrees \(p+1,p,p-1\). Thus
\(s=e_Q^{-1}\gg\operatorname{sc}(f)\gg e_R:S_Q\to S_R\).
The induced maps \(c'_Q:Z_p(Q_k)\to Z(S_Q)\) and
\(c'_R:Z_p(R_k)\to Z(S_R)\) satisfy
\(c'_Q\gg Z(s)=Z_p(f)\gg c'_R\). -/
@[reassoc]
theorem rowLayerShortComplexCycleMap_naturality (f : Q.X k ⟶ R.X k) (p : ℤ) :
    rowLayerShortComplexCycleMap Q k p ≫
      ShortComplex.cyclesMap (rowLayerShortComplexMap (k := k) f p) =
      HomologicalComplex.cyclesMap f p ≫ rowLayerShortComplexCycleMap R k p := by
  apply (cancel_mono ((rowLayerTotalShortComplex R k p).iCycles)).1
  simp only [Category.assoc, ShortComplex.cyclesMap_i,
    rowLayerShortComplexCycleMap_iCycles,
    rowLayerShortComplexCycleMap_iCycles_assoc]
  rw [rowLayerInclusion_shortComplexMap]
  simpa only [Category.assoc] using
    congrArg (fun m => m ≫ rowLayerInclusion R k p)
      (HomologicalComplex.cyclesMap_i f p).symm

/-- A row map gives an actual map between the homology objects of its layer totals.

It is obtained by the native short-complex homology map and the two adjacent-index
homology charts. There is no separately assumed map on homology. -/
noncomputable def rowLayerHomologyTransport (f : Q.X k ⟶ R.X k) (p : ℤ) :
    ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homology (p + k) ⟶
      ((rowLayerBicomplex R k).total (ComplexShape.down ℤ)).homology (p + k) :=
  (rowLayerTotalHomologyChart Q k p).hom ≫
    ShortComplex.homologyMap (rowLayerShortComplexMap (k := k) f p) ≫
      (rowLayerTotalHomologyChart R k p).inv

/-- The identity row map induces the identity on actual layer homology.

Let \(C\) be abelian, \(k\in\mathbb N\), \(p\in\mathbb Z\), and \(Q\) a natural
chain of integer-indexed chain complexes whose row-\(k\) layer has its actual total.
For each such row family \(X\), set \(L_kX:=\mathrm{rowLayerBicomplex}\ X\ k\) and
\(\widetilde H_X:=H_{p+k}(\operatorname{Tot}L_kX)\). Write
\(A_X:=\mathrm{rowLayerRowShortComplex}\ X\ k\ p\),
\(S_X:=\mathrm{rowLayerTotalShortComplex}\ X\ k\ p\), and
\(e_X:=\mathrm{rowLayerShortComplexIso}\ X\ k\ p:A_X\simeq S_X\).
For \(f:X_k\to Y_k\), the original row map \(\operatorname{sc}(f):A_X\to A_Y\)
has components \(f_{p+1},f_p,f_{p-1}\); define
\(s(f):=e_X^{-1}\gg\operatorname{sc}(f)\gg e_Y:S_X\to S_Y\).
The total-to-short-complex homology chart is
\(h_X:=\mathrm{rowLayerTotalHomologyChart}\ X\ k\ p:
  \widetilde H_X\simeq H(S_X)\).
Define the actual transport by
\(\widetilde H(f):=h_X\gg H(s(f))\gg h_Y^{-1}:\widetilde H_X\to\widetilde H_Y\).
The identity law is \(\widetilde H(1_{Q_k})=1_{\widetilde H_Q}\). -/
@[simp]
theorem rowLayerHomologyTransport_id (p : ℤ) :
    rowLayerHomologyTransport (k := k) (𝟙 (Q.X k)) p = 𝟙 _ := by
  simp only [rowLayerHomologyTransport, rowLayerShortComplexMap_id,
    ShortComplex.homologyMap_id, Category.id_comp, Iso.hom_inv_id]

variable {T : ChainComplex (ChainComplex C ℤ) ℕ}
variable [(rowLayerBicomplex T k).HasTotal (ComplexShape.down ℤ)]

/-- Actual layer homology transports respect composition of original row maps.

Let \(C\) be abelian, \(k\in\mathbb N\), \(p\in\mathbb Z\), and \(Q,R,T\) natural
chains of integer-indexed chain complexes with their actual row-\(k\) layer totals.
For each \(X\in\{Q,R,T\}\), set \(L_kX:=\mathrm{rowLayerBicomplex}\ X\ k\) and
\(\widetilde H_X:=H_{p+k}(\operatorname{Tot}L_kX)\). Write
\(A_X:=\mathrm{rowLayerRowShortComplex}\ X\ k\ p\),
\(S_X:=\mathrm{rowLayerTotalShortComplex}\ X\ k\ p\), and
\(e_X:=\mathrm{rowLayerShortComplexIso}\ X\ k\ p:A_X\simeq S_X\).
For a row map \(u:X_k\to Y_k\), \(\operatorname{sc}(u):A_X\to A_Y\) has components
\(u_{p+1},u_p,u_{p-1}\); define
\(s(u):=e_X^{-1}\gg\operatorname{sc}(u)\gg e_Y:S_X\to S_Y\).
Let \(h_X:=\mathrm{rowLayerTotalHomologyChart}\ X\ k\ p:
  \widetilde H_X\simeq H(S_X)\) be the total-to-short-complex homology chart.
The actual transport is
\(\widetilde H(u):=h_X\gg H(s(u))\gg h_Y^{-1}:\widetilde H_X\to\widetilde H_Y\).
For \(f:Q_k\to R_k\) and \(g:R_k\to T_k\), the law is
\(\widetilde H(f\gg g)=\widetilde H(f)\gg\widetilde H(g)\), with the middle chart
cancelled by the native short-complex homology functoriality. -/
@[reassoc]
theorem rowLayerHomologyTransport_comp (f : Q.X k ⟶ R.X k)
    (g : R.X k ⟶ T.X k) (p : ℤ) :
    rowLayerHomologyTransport (k := k) (f ≫ g) p =
      rowLayerHomologyTransport (k := k) f p ≫
        rowLayerHomologyTransport (k := k) g p := by
  simp only [rowLayerHomologyTransport, rowLayerShortComplexMap_comp,
    ShortComplex.homologyMap_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The row cycle class map is the same map in the total and explicit short-complex charts.

Let \(C\) be abelian,
\(Q\in\operatorname{ChainComplex}(\operatorname{ChainComplex}(C,\mathbb Z),\mathbb N)\),
\(k\in\mathbb N\), \(p\in\mathbb Z\), and assume the layer \(L_kQ\) has its total.
Let \(S_Q\) be its adjacent short complex in total degrees
\(p+1+k,p+k,p-1+k\). The surviving-summand inclusion induces
\(c_Q:Z_p(Q_k)\to Z_{p+k}(\operatorname{Tot}L_kQ)\) and, through the
row and adjacent-degree charts, \(c'_Q:Z_p(Q_k)\to Z(S_Q)\).
The homology chart \(h_Q:H_{p+k}(\operatorname{Tot}L_kQ)\to H(S_Q)\)
intertwines their projections:
\(c_Q;\pi_{\rm tot};h_Q=c'_Q;\pi_{\rm short}\). -/
@[reassoc]
theorem rowLayerCycleClass_homologyChart (Q : ChainComplex (ChainComplex C ℤ) ℕ)
    [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)] (p : ℤ) :
    rowLayerCycleMap Q k p ≫
      ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyπ (p + k) ≫
        (rowLayerTotalHomologyChart Q k p).hom =
      rowLayerShortComplexCycleMap Q k p ≫
        (rowLayerTotalShortComplex Q k p).homologyπ := by
  rw [rowLayerTotalHomologyChart,
    HomologicalComplex.π_homologyIsoSc'_hom, ← Category.assoc]
  congr 1
  apply (cancel_mono ((rowLayerTotalShortComplex Q k p).iCycles)).1
  simp only [Category.assoc, HomologicalComplex.cyclesIsoSc'_hom_iCycles,
    rowLayerCycleMap_iCycles, rowLayerShortComplexCycleMap_iCycles]

/-- The original row-cycle class epimorphism is natural for the earned layer homology map.

For an abelian \(C\),
\(Q,R\in\operatorname{ChainComplex}(\operatorname{ChainComplex}(C,\mathbb Z),\mathbb N)\),
row \(k\in\mathbb N\), and degree \(p\in\mathbb Z\),
assume both single-layer totals exist. Let \(c_Q,c_R\) be the
inclusion-induced maps from row cycles to total cycles and
\(e_Q=c_Q;\pi_{\rm tot}\), \(e_R=c_R;\pi_{\rm tot}\) their class maps.
For \(f:Q_k\to R_k\), let \(S_Q,S_R\) be the adjacent total short complexes
in degrees \(p+1+k,p+k,p-1+k\), and \(h_Q,h_R\) their homology charts.
The row map and degree isomorphisms give \(f_S:S_Q\to S_R\), and
\(\widetilde H(f)=h_Q;H(f_S);h_R^{-1}\).
Then \(e_Q;\widetilde H(f)=Z_p(f);e_R\). -/
@[reassoc]
theorem rowLayerCycleClass_naturality (f : Q.X k ⟶ R.X k) (p : ℤ) :
    (rowLayerCycleMap Q k p ≫
      ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyπ (p + k)) ≫
        rowLayerHomologyTransport (k := k) f p =
      HomologicalComplex.cyclesMap f p ≫ rowLayerCycleMap R k p ≫
        ((rowLayerBicomplex R k).total (ComplexShape.down ℤ)).homologyπ (p + k) := by
  apply (cancel_mono (rowLayerTotalHomologyChart R k p).hom).1
  simp only [rowLayerHomologyTransport, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [rowLayerCycleClass_homologyChart_assoc, rowLayerCycleClass_homologyChart,
    ShortComplex.homologyπ_naturality,
    rowLayerShortComplexCycleMap_naturality_assoc]

end ChainComplex
