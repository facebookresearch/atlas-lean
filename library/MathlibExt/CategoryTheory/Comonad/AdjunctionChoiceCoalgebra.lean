/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Adjunction.ComonadChoice
public import MathlibExt.CategoryTheory.Comonad.Comodule
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Actual adjunction comparison in native coalgebra categories

The native coalgebra category and iso constructor receive the coaction map of a native
comonad morphism. For the canonical comparison of independently supplied adjunctions,
the existing left-adjoint comparison identifies their actual comparison functors.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Comonad

variable {C : Type uC} [Category.{vC} C] {G H J : Comonad C}

/-- Forgetting the transported coalgebra is the existing forgetful functor. -/
theorem coalgebraFunctorOfComonadHom_comp_forget (φ : G ⟶ H) :
    coalgebraFunctorOfComonadHom φ ⋙ H.forget = G.forget := rfl

/-- An actual comonad iso gives the equivalence of its native coalgebra categories. -/
def coalgebraEquivalence (e : G ≅ H) : G.Coalgebra ≌ H.Coalgebra where
  functor := coalgebraFunctorOfComonadHom e.hom
  inverse := coalgebraFunctorOfComonadHom e.inv
  unitIso := coalgebraFunctorOfComonadHomId.symm ≪≫
    (coalgebraFunctorOfComonadHomEq e.hom_inv_id).symm ≪≫
      coalgebraFunctorOfComonadHomComp e.hom e.inv
  counitIso := (coalgebraFunctorOfComonadHomComp e.inv e.hom).symm ≪≫
    coalgebraFunctorOfComonadHomEq e.inv_hom_id ≪≫ coalgebraFunctorOfComonadHomId
  functor_unitIso_comp X := by
    apply Coalgebra.Hom.ext
    change (𝟙 X.A ≫ 𝟙 X.A ≫ 𝟙 X.A) ≫ (𝟙 X.A ≫ 𝟙 X.A ≫ 𝟙 X.A) = 𝟙 X.A
    simp only [Category.id_comp]

/-- The forward equivalence uses the actual forward comonad morphism. -/
@[simp]
theorem coalgebraEquivalence_functor (e : G ≅ H) :
    (coalgebraEquivalence e).functor = coalgebraFunctorOfComonadHom e.hom := rfl

/-- The inverse equivalence uses the actual inverse comonad morphism. -/
@[simp]
theorem coalgebraEquivalence_inverse (e : G ≅ H) :
    (coalgebraEquivalence e).inverse = coalgebraFunctorOfComonadHom e.inv := rfl

/-- An actual comonad iso identifies the two native cofree functors after coaction transport. -/
def cofreeComparisonIso (e : G ≅ H) : G.cofree ⋙ coalgebraFunctorOfComonadHom e.hom ≅ H.cofree :=
  NatIso.ofComponents (fun M => Coalgebra.isoMk
    (A := (G.cofree ⋙ coalgebraFunctorOfComonadHom e.hom).obj M) (B := H.cofree.obj M)
    (((comonadToFunctor C).mapIso e).app M) (by
      change (G.δ.app M ≫ e.hom.app (G.obj M)) ≫ H.map (e.hom.app M) =
        e.hom.app M ≫ H.δ.app M
      exact (Category.assoc (G.δ.app M) (e.hom.app (G.obj M))
        (H.map (e.hom.app M))).trans (e.hom.app_δ M).symm)) (by
    intro M N f
    apply Coalgebra.Hom.ext
    change G.map f ≫ e.hom.app N = e.hom.app M ≫ H.map f
    exact e.hom.naturality f)

/-- The cofree comparison retains the actual forward comonad component. -/
@[simp]
theorem cofreeComparisonIso_hom_app_f (e : G ≅ H) (M : C) :
    ((cofreeComparisonIso e).hom.app M).f = e.hom.app M := rfl

/-- Its inverse retains the actual inverse comonad component. -/
@[simp]
theorem cofreeComparisonIso_inv_app_f (e : G ≅ H) (M : C) :
    ((cofreeComparisonIso e).inv.app M).f = e.inv.app M := rfl

/-- The actual cofree counit is preserved by the comparison's underlying map. -/
@[reassoc]
theorem cofreeComparisonIso_counit (e : G ≅ H) (M : C) :
    ((cofreeComparisonIso e).hom.app M).f ≫ H.ε.app M = G.ε.app M :=
  e.hom.app_ε M

/-- The actual cofree comparison is natural under every coefficient morphism. -/
@[reassoc]
theorem cofreeComparisonIso_naturality (e : G ≅ H) {M N : C} (f : M ⟶ N) :
    G.map f ≫ ((cofreeComparisonIso e).hom.app N).f =
      ((cofreeComparisonIso e).hom.app M).f ≫ H.map f := e.hom.naturality f

section AdjunctionChoice

variable {D : Type uD} [Category.{vD} D]
  {L₀ L₁ : D ⥤ C} {R₀ R₁ : C ⥤ D}
  (a : L₀ ⊣ R₀) (b : L₁ ⊣ R₁) (r : R₀ ≅ R₁)

/-- The actual canonical left comparison commutes with the two comparison coactions. -/
theorem adjunctionChoice_comparison_coaction (X : D) :
    L₀.map (a.unit.app X) ≫ (Adjunction.ComonadChoice.iso a b r).hom.app (L₀.obj X) ≫
        b.toComonad.map ((Adjunction.RightIsoComparison.comparison a b r).hom.app X) =
      (Adjunction.RightIsoComparison.comparison a b r).hom.app X ≫ L₁.map (b.unit.app X) := by
  let c := Adjunction.RightIsoComparison.comparison a b r
  change L₀.map (a.unit.app X) ≫
      (L₀.map (r.hom.app (L₀.obj X)) ≫ c.hom.app (R₁.obj (L₀.obj X))) ≫
        L₁.map (R₁.map (c.hom.app X)) = c.hom.app X ≫ L₁.map (b.unit.app X)
  calc
    _ = L₀.map (a.unit.app X) ≫ L₀.map (r.hom.app (L₀.obj X)) ≫
        (L₀.map (R₁.map (c.hom.app X)) ≫ c.hom.app (R₁.obj (L₁.obj X))) := by
      rw [Category.assoc, c.hom.naturality (R₁.map (c.hom.app X))]
    _ = L₀.map (a.unit.app X ≫ r.hom.app (L₀.obj X) ≫ R₁.map (c.hom.app X)) ≫
        c.hom.app (R₁.obj (L₁.obj X)) := by
      simp only [L₀.map_comp, Category.assoc]
    _ = L₀.map (b.unit.app X) ≫ c.hom.app (R₁.obj (L₁.obj X)) :=
      congrArg (fun f => L₀.map f ≫ c.hom.app (R₁.obj (L₁.obj X)))
        (Adjunction.RightIsoComparison.unit a b r X)
    _ = _ := c.hom.naturality (b.unit.app X)

/-- The canonical actual adjunction comparison identifies the two native comparison functors. -/
def adjunctionChoiceComparisonIso :
    Comonad.comparison a ⋙ coalgebraFunctorOfComonadHom (Adjunction.ComonadChoice.iso a b r).hom ≅
      Comonad.comparison b :=
  let c := Adjunction.RightIsoComparison.comparison a b r
  NatIso.ofComponents (fun X => Coalgebra.isoMk
    (A := (Comonad.comparison a ⋙
      coalgebraFunctorOfComonadHom (Adjunction.ComonadChoice.iso a b r).hom).obj X)
    (B := (Comonad.comparison b).obj X) (c.app X) (by
      change (L₀.map (a.unit.app X) ≫
          (Adjunction.ComonadChoice.iso a b r).hom.app (L₀.obj X)) ≫
            b.toComonad.map (c.hom.app X) =
        c.hom.app X ≫ L₁.map (b.unit.app X)
      exact (Category.assoc _ _ _).trans (adjunctionChoice_comparison_coaction a b r X))) (by
    intro X Y f
    apply Coalgebra.Hom.ext
    change L₀.map f ≫ c.hom.app Y = c.hom.app X ≫ L₁.map f
    exact c.hom.naturality f)

/-- The comparison's underlying map is precisely the existing canonical left-adjoint map. -/
@[simp]
theorem adjunctionChoiceComparisonIso_hom_app_f (X : D) :
    ((adjunctionChoiceComparisonIso a b r).hom.app X).f =
      (Adjunction.RightIsoComparison.comparison a b r).hom.app X := rfl

/-- Its inverse retains the actual inverse canonical left comparison. -/
@[simp]
theorem adjunctionChoiceComparisonIso_inv_app_f (X : D) :
    ((adjunctionChoiceComparisonIso a b r).inv.app X).f =
      (Adjunction.RightIsoComparison.comparison a b r).inv.app X := rfl

end AdjunctionChoice

end CategoryTheory.Comonad

end
