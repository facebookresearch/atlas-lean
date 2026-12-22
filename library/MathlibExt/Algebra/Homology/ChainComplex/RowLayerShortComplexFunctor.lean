/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerTotal
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The short complex of a single-row total

The canonical degree isomorphisms identify three consecutive terms of a row with
the corresponding three terms of its total layer. Transporting the native
short-complex functor through that chart gives functorial cycle and homology maps
without requiring a separately supplied morphism between total complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u v

section Charts

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]

/-- Three consecutive row terms form the native short complex in degree \(p\).

Its maps are \(Q_{k,p+1}\to Q_{k,p}\to Q_{k,p-1}\). -/
abbrev rowLayerRowShortComplex (p : ℤ) : ShortComplex C :=
  (Q.X k).sc' (p + 1) p (p - 1)

/-- Three consecutive total-layer terms form the short complex around degree \(p+k\).

Its three terms have degrees \(p+1+k\), \(p+k\), and \(p-1+k\);
both differentials lower degree by one. -/
noncomputable abbrev rowLayerTotalShortComplex (p : ℤ) : ShortComplex C :=
  ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).sc'
    (p + 1 + k) (p + k) (p - 1 + k)

/-- The degree charts give an isomorphism from the row short complex to its total layer.

All three forward maps are the canonical row-layer inclusions. The commuting
squares follow from their differential compatibility. -/
noncomputable def rowLayerShortComplexIso (p : ℤ) :
    rowLayerRowShortComplex Q k p ≅ rowLayerTotalShortComplex Q k p :=
  ShortComplex.isoMk (rowLayerDegreeIso Q k (p + 1))
    (rowLayerDegreeIso Q k p) (rowLayerDegreeIso Q k (p - 1))
    (by simpa only [rowLayerRowShortComplex, rowLayerTotalShortComplex,
      rowLayerDegreeIso, show p + 1 - 1 = p by exact add_sub_cancel_right p 1] using!
        rowLayerInclusion_d Q k (p + 1))
    (rowLayerInclusion_d Q k p)

variable {Q} {R : ChainComplex (ChainComplex C ℤ) ℕ}
variable [(rowLayerBicomplex R k).HasTotal (ComplexShape.down ℤ)]

/-- A row map induces the canonical map between actual total-layer short complexes.

For row `k`, degree `p` and a map \(f:Q_k\to R_k\), put
\(S_Q=\operatorname{sc}_{p+k}(\operatorname{Tot}L_kQ)\) and similarly for `R`.
The actual charts \(e_Q=\mathrm{rowLayerShortComplexIso}\ Q\ k\ p\) and
\(e_R=\mathrm{rowLayerShortComplexIso}\ R\ k\ p\) are isomorphisms from the
row short complexes in degrees \(p+1,p,p-1\) to `S_Q` and `S_R`.
Their three forward components are the surviving-summand inclusions into
total degrees \(p+1+k,p+k,p-1+k\). The transported map is
\(e_Q^{-1}\gg\operatorname{sc}(f)\gg e_R\). -/
noncomputable def rowLayerShortComplexMap (f : Q.X k ⟶ R.X k) (p : ℤ) :
    rowLayerTotalShortComplex Q k p ⟶ rowLayerTotalShortComplex R k p :=
  (rowLayerShortComplexIso Q k p).inv ≫
    (HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℤ)
      (p + 1) p (p - 1)).map f ≫ (rowLayerShortComplexIso R k p).hom

/-- The transported row map has its actual middle-component formula.

For \(f:Q_k\to R_k\), let \(T_Q=\operatorname{Tot}L_kQ\) and similarly `T_R`.
Define \(e_Q=\mathrm{rowLayerShortComplexIso}\ Q\ k\ p\) and likewise `e_R`:
their three forward components include the row terms of degrees
\(p+1,p,p-1\) into total-layer terms of degrees \(p+1+k,p+k,p-1+k\).
Write \(j_Q=(e_Q)_2\) and \(j_R=(e_R)_2\); these are the actual inclusions
\(Q_{k,p}\to(T_Q)_{p+k}\) and \(R_{k,p}\to(T_R)_{p+k}\).
Then \(s=e_Q^{-1}\gg\operatorname{sc}(f)\gg e_R\) has middle component
\(s_2=j_Q^{-1}\gg f_p\gg j_R\). -/
@[simp]
theorem rowLayerShortComplexMap_τ₂ (f : Q.X k ⟶ R.X k) (p : ℤ) :
    (rowLayerShortComplexMap (k := k) f p).τ₂ =
      rowLayerProjection Q k p ≫ f.f p ≫ rowLayerInclusion R k p := rfl

/-- The actual surviving-row inclusions intertwine the transported row map.

For \(f:Q_k\to R_k\), define `e_Q` and `e_R` to be
`rowLayerShortComplexIso Q k p` and `rowLayerShortComplexIso R k p`.
Each isomorphism includes the three row terms in degrees \(p+1,p,p-1\)
into the total-layer short complex in degrees \(p+1+k,p+k,p-1+k\).
Let \(s=e_Q^{-1}\gg\operatorname{sc}(f)\gg e_R\), and let `j_Q`,`j_R` be
the middle inclusion components, namely `rowLayerInclusion Q k p` and
`rowLayerInclusion R k p`. Then \(j_Q\gg s_2=f_p\gg j_R\). -/
@[reassoc]
theorem rowLayerInclusion_shortComplexMap (f : Q.X k ⟶ R.X k) (p : ℤ) :
    rowLayerInclusion Q k p ≫ (rowLayerShortComplexMap (k := k) f p).τ₂ =
      f.f p ≫ rowLayerInclusion R k p := by
  rw [rowLayerShortComplexMap_τ₂, ← Category.assoc,
    rowLayerInclusion_comp_projection, Category.id_comp]

/-- The identity row map induces the identity on the total row short complex.

Let \(C\) be abelian, \(k\in\mathbb N\), \(p\in\mathbb Z\), and \(Q\) a natural
chain of integer-indexed chain complexes whose row-\(k\) layer has its actual total.
For each such row family \(X\), write
\(A_X:=\mathrm{rowLayerRowShortComplex}\ X\ k\ p\),
\(S_X:=\mathrm{rowLayerTotalShortComplex}\ X\ k\ p\), and
\(e_X:=\mathrm{rowLayerShortComplexIso}\ X\ k\ p:A_X\simeq S_X\),
the chart obtained from the surviving-summand identifications.
For a row map \(f:X_k\to Y_k\), \(\operatorname{sc}(f):A_X\to A_Y\) has components
\(f_{p+1},f_p,f_{p-1}\). Define the transported map on the totals by
\(s(f):=e_X^{-1}\gg\operatorname{sc}(f)\gg e_Y:S_X\to S_Y\).
This is \(\mathrm{rowLayerShortComplexMap}\ f\ p\); it satisfies
\(s(1_{Q_k})=1_{S_Q}\). -/
@[simp]
theorem rowLayerShortComplexMap_id (p : ℤ) :
    rowLayerShortComplexMap (k := k) (𝟙 (Q.X k)) p = 𝟙 _ := by
  simp only [rowLayerShortComplexMap, Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

variable {T : ChainComplex (ChainComplex C ℤ) ℕ}
variable [(rowLayerBicomplex T k).HasTotal (ComplexShape.down ℤ)]

/-- Transported maps on the total row short complexes respect composition of row maps.

Let \(C\) be abelian, \(k\in\mathbb N\), \(p\in\mathbb Z\), and \(Q,R,T\) natural
chains of integer-indexed chain complexes with their actual row-\(k\) layer totals.
For each \(X\in\{Q,R,T\}\), write
\(A_X:=\mathrm{rowLayerRowShortComplex}\ X\ k\ p\),
\(S_X:=\mathrm{rowLayerTotalShortComplex}\ X\ k\ p\), and
\(e_X:=\mathrm{rowLayerShortComplexIso}\ X\ k\ p:A_X\simeq S_X\),
the chart obtained from the surviving-summand identifications.
For a row map \(u:X_k\to Y_k\), \(\operatorname{sc}(u):A_X\to A_Y\) has components
\(u_{p+1},u_p,u_{p-1}\). Define
\(s(u):=e_X^{-1}\gg\operatorname{sc}(u)\gg e_Y:S_X\to S_Y\),
the actual \(\mathrm{rowLayerShortComplexMap}\ u\ p\).
For \(f:Q_k\to R_k\) and \(g:R_k\to T_k\), the law is
\(s(f\gg g)=s(f)\gg s(g)\). -/
@[reassoc]
theorem rowLayerShortComplexMap_comp (f : Q.X k ⟶ R.X k)
    (g : R.X k ⟶ T.X k) (p : ℤ) :
    rowLayerShortComplexMap (k := k) (f ≫ g) p =
      rowLayerShortComplexMap (k := k) f p ≫
        rowLayerShortComplexMap (k := k) g p := by
  simp only [rowLayerShortComplexMap, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

end Charts

variable (C : Type u) [Category.{v} C] [Abelian C] (k : ℕ)

/-- The row-layer total predicate holds exactly when that layer has a total.

For an abelian category \(C\), row \(k\), and double chain complex \(Q\),
the predicate is \(\operatorname{HasTotal}(L_kQ,\operatorname{down}\mathbb Z)\).
The following short-complex functor uses its full subcategory, with the
original double-complex morphisms. -/
abbrev rowLayerTotalProperty :
    ObjectProperty (ChainComplex (ChainComplex C ℤ) ℕ) :=
  fun Q => (rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)

/-- Taking the short complex around \(p+k\) in the row layer is functorial.

The maps are earned from the original row map, transported through the three
canonical degree charts. No independently chosen total-map square is a premise. -/
noncomputable def rowLayerShortComplexFunctor (p : ℤ) :
    (rowLayerTotalProperty C k).FullSubcategory ⥤ ShortComplex C where
  obj Q := by
    letI := Q.property
    exact rowLayerTotalShortComplex Q.obj k p
  map {Q R} f := by
    letI := Q.property
    letI := R.property
    exact rowLayerShortComplexMap (k := k) (f.hom.f k) p
  map_id Q := by
    letI := Q.property
    exact rowLayerShortComplexMap_id (Q := Q.obj) k p
  map_comp {Q R T} f g := by
    letI := Q.property
    letI := R.property
    letI := T.property
    exact rowLayerShortComplexMap_comp (k := k) (f.hom.f k) (g.hom.f k) p

end ChainComplex
