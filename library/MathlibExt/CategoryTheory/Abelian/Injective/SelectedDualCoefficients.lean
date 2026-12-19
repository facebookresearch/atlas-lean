/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedDualHomology
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# **Additive coefficients on opposite injective models**

Let $C,D$ be abelian, $P_X,Q_X$ chosen injective resolutions and
$F,G:C\to D$ additive. Opposite coefficient maps act on the actual dual
model functors. Their maps are the opposites of the original mapped
selected descents. A coefficient transformation $\tau:F\to G$ reverses
direction on these dual models; its homology-op square retains the
original coefficient map on each selected cocomplex.

Write $d_P(f)$ for the dual descent and $\mathcal D_{P,F}$ for the
coefficient image of the dual selected model functor. Homotopy classes
are written $[u]$ and $n$ is a natural-number homology degree.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (P Q : ∀ X : C, InjectiveResolution X)
variable (F : C ⥤ D) [F.Additive]

/-- **Mapped dual models.**
Let $C,D$ be abelian, $P,Q$ actual injective families and $F,G,H:C\to D$ additive. Write
$\mathcal D_{P,F}$ for the coefficient image of the actual dual model functor; coefficient
transformations are $\tau:F\to G$.

 The additive opposite coefficient functor acts on
$\mathcal D_P:C^{\mathrm{op}}\to\operatorname{Ho}(C^{\mathrm{op}})$.

Source: derived here. -/
def coefficientModels : Cᵒᵖ ⥤ HomotopyCategory Dᵒᵖ (ComplexShape.down ℕ) :=
  models P ⋙ F.op.mapHomotopyCategory (ComplexShape.down ℕ)

/-- **Original mapped opposite descent.**
Let $C,D$ be abelian, $P,Q$ actual injective families and $F,G,H:C\to D$ additive. Write
$\mathcal D_{P,F}$ for the coefficient image of the actual dual model functor; coefficient
transformations are $\tau:F\to G$.

 For $f:X\to Y$ in $C^{\mathrm{op}}$,
$\mathcal D_{P,F}(f)=[F^{\mathrm{op}}(d_P(f))]$.

Source: derived here. -/
@[simp]
theorem coefficientModels_map {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (coefficientModels P F).map f =
      (HomotopyCategory.quotient Dᵒᵖ (ComplexShape.down ℕ)).map
        ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map (cochainMap P f)) :=
  Functor.mapHomotopyCategory_map F.op (cochainMap P f)

/-- **Original coefficient-op map reader.**
Let $C,D$ be abelian, $P,Q$ actual injective families and $F,G,H:C\to D$ additive. Write
$\mathcal D_{P,F}$ for the coefficient image of the actual dual model functor; coefficient
transformations are $\tau:F\to G$.

 Mapping the opposite descent is the
opposite of the original mapped chosen descent.

Source: derived here. -/
theorem coefficientModels_map_op {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (coefficientModels P F).map f =
      (HomotopyCategory.quotient Dᵒᵖ (ComplexShape.down ℕ)).map
        ((HomologicalComplex.opFunctor D (ComplexShape.up ℕ)).map
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (Selected.cochainMap P f.unop)).op) := by
  rw [coefficientModels_map]
  rfl

/-- **Opposite family comparison with coefficients.**
Let $C,D$ be abelian, $P,Q$ actual injective families and $F,G,H:C\to D$ additive. Write
$\mathcal D_{P,F}$ for the coefficient image of the actual dual model functor; coefficient
transformations are $\tau:F\to G$.

 The original dual family
isomorphism gives $\mathcal D_{Q,F}\cong\mathcal D_{P,F}$.

Source: derived here. -/
def coefficientComparison : coefficientModels Q F ≅ coefficientModels P F :=
  Functor.isoWhiskerRight (comparison P Q) (F.op.mapHomotopyCategory (ComplexShape.down ℕ))

variable {F} {G H : C ⥤ D} [G.Additive] [H.Additive]

/-- **Opposite coefficient transformation.**
Let $C,D$ be abelian, $P,Q$ actual injective families and $F,G,H:C\to D$ additive. Write
$\mathcal D_{P,F}$ for the coefficient image of the actual dual model functor; coefficient
transformations are $\tau:F\to G$.

 The original $\tau:F\to G$ gives
$\tau^{\mathrm{op}}_P:\mathcal D_{P,G}\to\mathcal D_{P,F}$.

Source: derived here. -/
def coefficientMap (τ : F ⟶ G) : coefficientModels P G ⟶ coefficientModels P F :=
  Functor.whiskerLeft (models P) (τ.op.mapHomotopyCategory (ComplexShape.down ℕ))

/-- **Actual coefficient component reader.**
Let $C,D$ be abelian, $P,Q$ actual injective families and $F,G,H:C\to D$ additive. Write
$\mathcal D_{P,F}$ for the coefficient image of the actual dual model functor; coefficient
transformations are $\tau:F\to G$.

 The opposite coefficient map retains
the opposite of $\tau(P_{X^{\mathrm{unop}}})$ on the original selected cocomplex.

Source: derived here. -/
@[simp]
theorem coefficientMap_app (τ : F ⟶ G) (X : Cᵒᵖ) :
    (coefficientMap P τ).app X =
      (HomotopyCategory.quotient Dᵒᵖ (ComplexShape.down ℕ)).map
        ((HomologicalComplex.opFunctor D (ComplexShape.up ℕ)).map
          ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X.unop).cocomplex).op) := rfl

/-- **Original opposite coefficient/source square.**
Let $C,D$ be abelian, $P,Q$ actual injective families and $F,G,H:C\to D$ additive. Write
$\mathcal D_{P,F}$ for the coefficient image of the actual dual model functor; coefficient
transformations are $\tau:F\to G$.

 Every source morphism retains
the naturality of the actual reversed coefficient map.

Source: derived here. -/
@[reassoc]
theorem coefficientMap_naturality (τ : F ⟶ G) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (coefficientModels P G).map f ≫ (coefficientMap P τ).app Y =
      (coefficientMap P τ).app X ≫ (coefficientModels P F).map f :=
  (coefficientMap P τ).naturality f

/-- **Coefficient/family comparison square.**
Let $C,D$ be abelian, $P,Q$ actual injective families and $F,G,H:C\to D$ additive. Write
$\mathcal D_{P,F}$ for the coefficient image of the actual dual model functor; coefficient
transformations are $\tau:F\to G$.

 For the original $\tau:F\to G$,
opposite coefficient naturality retains both actual selected-family comparisons.

Source: derived here. -/
@[reassoc]
theorem coefficientComparison_naturality (τ : F ⟶ G) (X : Cᵒᵖ) :
    (coefficientComparison P Q G).hom.app X ≫ (coefficientMap P τ).app X =
      (coefficientMap Q τ).app X ≫ (coefficientComparison P Q F).hom.app X :=
  (τ.op.mapHomotopyCategory (ComplexShape.down ℕ)).naturality
    ((comparison P Q).hom.app X)

/-- **Original homology-op coefficient square.**
Let $C,D$ be abelian, $P,Q$ actual injective families and $F,G,H:C\to D$ additive. Write
$\mathcal D_{P,F}$ for the coefficient image of the actual dual model functor; coefficient
transformations are $\tau:F\to G$.

 The actual opposed map on $P_X$
retains $H^n(\tau(P_X))^{\mathrm{op}}$ through the two homology-op charts.

Source: derived here. -/
@[reassoc]
theorem coefficient_homologyOp (τ : F ⟶ G) (X : Cᵒᵖ) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((HomologicalComplex.opFunctor D (ComplexShape.up ℕ)).map
          ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X.unop).cocomplex).op) n ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (P X.unop).cocomplex).homologyOp n).hom =
      (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (P X.unop).cocomplex).homologyOp n).hom ≫
        (HomologicalComplex.homologyMap
          ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X.unop).cocomplex) n).op :=
  HomologicalComplex.homologyOp_hom_naturality
    ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X.unop).cocomplex) n

end CategoryTheory.InjectiveResolution.Selected.Dual
