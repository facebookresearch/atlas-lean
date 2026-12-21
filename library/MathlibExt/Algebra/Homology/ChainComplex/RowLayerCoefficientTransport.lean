/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialCoefficientClass

/-!
# Coefficient transformations on row-layer homology

A natural transformation of additive coefficient functors gives its native cochain map on
an actual row. The existing row-layer homology transport turns these maps into actions on
the total homology of the row layer. Identity, composition, inverse and interchange laws
follow from the same cochain maps and the existing transport composition law.

\(T_{\beta\alpha}=T_\alpha T_\beta,\qquad T_1=1\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable (F G H : C ⥤ D) [F.Additive] [G.Additive] [H.Additive]
variable (Q R : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex (mapBicomplex F Q) k).HasTotal (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex G Q) k).HasTotal (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex H Q) k).HasTotal (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex F R) k).HasTotal (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex G R) k).HasTotal (ComplexShape.down ℤ)]

/-- The identity coefficient transformation acts by the row-layer homology identity.

\(T_1=1\).

Source: derived here. -/
theorem rowLayerHomologyTransport_coefficient_id (p : ℤ) :
    rowLayerHomologyTransport (Q := mapBicomplex F Q) (R := mapBicomplex F Q) (k := k)
      ((NatTrans.mapHomologicalComplex (𝟙 F) (ComplexShape.down ℤ)).app (Q.X k)) p =
        𝟙 _ := by
  have h : (NatTrans.mapHomologicalComplex (𝟙 F) (ComplexShape.down ℤ)).app (Q.X k) =
      𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (Q.X k)) := by
    ext i
    rfl
  rw [h, rowLayerHomologyTransport_id]

/-- Composition of coefficient transformations acts by composition of their homology maps.

\(T_{\beta\alpha}=T_\alpha T_\beta\).

Source: derived here. -/
theorem rowLayerHomologyTransport_coefficient_comp (α : F ⟶ G) (β : G ⟶ H) (p : ℤ) :
    rowLayerHomologyTransport (Q := mapBicomplex F Q) (R := mapBicomplex H Q) (k := k)
      ((NatTrans.mapHomologicalComplex (α ≫ β) (ComplexShape.down ℤ)).app (Q.X k)) p =
    rowLayerHomologyTransport (Q := mapBicomplex F Q) (R := mapBicomplex G Q) (k := k)
      ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (Q.X k)) p ≫
    rowLayerHomologyTransport (Q := mapBicomplex G Q) (R := mapBicomplex H Q) (k := k)
      ((NatTrans.mapHomologicalComplex β (ComplexShape.down ℤ)).app (Q.X k)) p := by
  have h : (NatTrans.mapHomologicalComplex (α ≫ β) (ComplexShape.down ℤ)).app (Q.X k) =
      (NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (Q.X k) ≫
        (NatTrans.mapHomologicalComplex β (ComplexShape.down ℤ)).app (Q.X k) := by
    ext i
    rfl
  rw [h, rowLayerHomologyTransport_comp]

/-- A row map and a coefficient transformation commute on the actual row-layer homology.

\(T_{F(f)}T_{\alpha_R}=T_{\alpha_Q}T_{G(f)}\).

Source: derived here. -/
theorem rowLayerHomologyTransport_coefficient_naturality
    (α : F ⟶ G) (f : Q.X k ⟶ R.X k) (p : ℤ) :
    rowLayerHomologyTransport (Q := mapBicomplex F Q) (R := mapBicomplex F R) (k := k)
      ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map f) p ≫
    rowLayerHomologyTransport (Q := mapBicomplex F R) (R := mapBicomplex G R) (k := k)
      ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (R.X k)) p =
    rowLayerHomologyTransport (Q := mapBicomplex F Q) (R := mapBicomplex G Q) (k := k)
      ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (Q.X k)) p ≫
    rowLayerHomologyTransport (Q := mapBicomplex G Q) (R := mapBicomplex G R) (k := k)
      ((G.mapHomologicalComplex (ComplexShape.down ℤ)).map f) p := by
  rw [← rowLayerHomologyTransport_comp, ← rowLayerHomologyTransport_comp]
  exact congrArg (fun t :
      (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (Q.X k) ⟶
        (G.mapHomologicalComplex (ComplexShape.down ℤ)).obj (R.X k) =>
      rowLayerHomologyTransport (Q := mapBicomplex F Q) (R := mapBicomplex G R)
        (k := k) t p)
    ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).naturality f)

/-- The inverse of a coefficient natural isomorphism retracts its forward homology action.

\(T_eT_{e^{-1}}=1\).

Source: derived here. -/
theorem rowLayerHomologyTransport_coefficient_iso_hom_inv_id (e : F ≅ G) (p : ℤ) :
    rowLayerHomologyTransport (Q := mapBicomplex F Q) (R := mapBicomplex G Q) (k := k)
      ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.down ℤ)).app (Q.X k)) p ≫
    rowLayerHomologyTransport (Q := mapBicomplex G Q) (R := mapBicomplex F Q) (k := k)
      ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.down ℤ)).app (Q.X k)) p =
        𝟙 _ := by
  rw [← rowLayerHomologyTransport_comp]
  have h : (NatTrans.mapHomologicalComplex e.hom (ComplexShape.down ℤ)).app (Q.X k) ≫
      (NatTrans.mapHomologicalComplex e.inv (ComplexShape.down ℤ)).app (Q.X k) =
        𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (Q.X k)) := by
    ext i
    change e.hom.app ((Q.X k).X i) ≫ e.inv.app ((Q.X k).X i) = 𝟙 _
    exact e.hom_inv_id_app _
  rw [h, rowLayerHomologyTransport_id]

/-- The forward action also retracts the inverse coefficient action.

\(T_{e^{-1}}T_e=1\).

Source: derived here. -/
theorem rowLayerHomologyTransport_coefficient_iso_inv_hom_id (e : F ≅ G) (p : ℤ) :
    rowLayerHomologyTransport (Q := mapBicomplex G Q) (R := mapBicomplex F Q) (k := k)
      ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.down ℤ)).app (Q.X k)) p ≫
    rowLayerHomologyTransport (Q := mapBicomplex F Q) (R := mapBicomplex G Q) (k := k)
      ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.down ℤ)).app (Q.X k)) p =
        𝟙 _ := by
  exact rowLayerHomologyTransport_coefficient_iso_hom_inv_id G F Q k e.symm p

end ChainComplex
