/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.RationalHodgeStructures
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Rational mixed Hodge objects and their graded quotients -/

public noncomputable section

open CategoryTheory

namespace MathlibExt.Geometry.RationalHodgeStructures

/-- A rational mixed Hodge object consists of a finite-dimensional rational vector space, its
chosen complexification, a finite increasing rational weight filtration, and a finite decreasing
complex Hodge filtration satisfying mixed purity.

Source: [P. Deligne, *Théorie de Hodge, II* (the rational variant (2.3.8),
p. 31)][deligne1971hodge]. -/
structure RationalMHS where
  /-- The rational vector space. -/
  rat : ModuleCat.{0} ℚ
  /-- The complex realization and comparison map. -/
  cmp : RationalComplexification rat
  /-- The mixed Hodge structure on the realization. -/
  hodge : MixedHodgeStructure cmp

namespace RationalMHS

instance : Category RationalMHS where
  Hom A B := MixedHodgeMap A.hodge B.hodge
  id A := MixedHodgeMap.id A.hodge
  comp f g := g.comp f
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

-- The rational vector space underlying each mixed Hodge object.
@[expose] def rational : RationalMHS ⥤ ModuleCat.{0} ℚ where
  obj A := A.rat
  map f := ModuleCat.ofHom f.rationalMap

-- The complex vector space underlying each mixed Hodge object.
@[expose] def complex : RationalMHS ⥤ ModuleCat.{0} ℂ where
  obj A := A.cmp.complexSpace
  map f := ModuleCat.ofHom f.complexMap

-- The complexification of the `m`th rational weight step.
@[expose] def weightComplex (A : RationalMHS) (m : ℤ) : Submodule ℂ A.cmp.complexSpace :=
  complexifiedSubspace A.cmp (A.hodge.W m)

-- A rational inclusion of weight steps induces an inclusion of their complex spans.
theorem weightComplex_mono (A : RationalMHS) : Monotone A.weightComplex :=
  fun _ _ h ↦ Submodule.span_mono (Set.image_mono (A.hodge.monotone h))

-- A mixed Hodge map preserves the complexified weight steps as well.
theorem map_weightComplex {A B : RationalMHS} (f : A ⟶ B) (m : ℤ) :
    (A.weightComplex m).map f.complexMap ≤ B.weightComplex m := by
  rw [weightComplex, complexifiedSubspace, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨f.rationalMap v, f.weights m (Submodule.mem_map_of_mem hv), (f.comparison v).symm⟩

private def subquotientFunctor {K : Type} [Field K] (G : RationalMHS ⥤ ModuleCat.{0} K)
    (U V : ∀ A, Submodule K (G.obj A))
    (hU : ∀ {A B} (f : A ⟶ B), (U A).map (G.map f).hom ≤ U B)
    (hV : ∀ {A B} (f : A ⟶ B), (V A).map (G.map f).hom ≤ V B) :
    RationalMHS ⥤ ModuleCat.{0} K where
  obj A := ModuleCat.of K (U A ⧸ (V A).comap (U A).subtype)
  map f := ModuleCat.ofHom (Submodule.mapQ _ _
    ((G.map f).hom.restrict (fun _ hx ↦ hU f (Submodule.mem_map_of_mem hx)))
    (fun _ hx ↦ hV f (Submodule.mem_map_of_mem hx)))
  map_id A := by
    apply ModuleCat.hom_ext
    apply Submodule.quot_hom_ext
    intro x
    simp only [ModuleCat.hom_id, ModuleCat.hom_ofHom, Submodule.mapQ_apply]
    congr 1
    apply Subtype.ext
    change (G.map (𝟙 A)).hom x.val = x.val
    rw [G.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply Submodule.quot_hom_ext
    intro x
    simp only [Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, Submodule.mapQ_apply,
      LinearMap.comp_apply]
    rfl

-- The rational weight-graded quotient `Wₘ/Wₘ₋₁` and the maps induced on it.
def grWeight (m : ℤ) : RationalMHS ⥤ ModuleCat.{0} ℚ :=
  subquotientFunctor rational (fun A ↦ A.hodge.W m) (fun A ↦ A.hodge.W (m - 1))
    (fun f ↦ f.weights m) (fun f ↦ f.weights (m - 1))

-- The complex Hodge-graded quotient `Fᵖ/Fᵖ⁺¹` and the maps induced on it.
def grHodge (p : ℤ) : RationalMHS ⥤ ModuleCat.{0} ℂ :=
  subquotientFunctor complex (fun A ↦ A.hodge.F p) (fun A ↦ A.hodge.F (p + 1))
    (fun f ↦ f.hodge p) (fun f ↦ f.hodge (p + 1))

-- The combined denominator inside `Wₘ ∩ Fᵖ` is the restriction of
-- `(Wₘ₋₁ ∩ Fᵖ) + (Wₘ ∩ Fᵖ⁺¹)`, so this is the Hodge quotient on weight grade `m`.
-- The complex graded quotient `Gr_F^p Gr_m^W` and the maps induced on it.
def grHodgeWeight (p m : ℤ) : RationalMHS ⥤ ModuleCat.{0} ℂ :=
  subquotientFunctor complex
    (fun A ↦ A.weightComplex m ⊓ A.hodge.F p)
    (fun A ↦ (A.weightComplex (m - 1) ⊓ A.hodge.F p) ⊔
      (A.weightComplex m ⊓ A.hodge.F (p + 1)))
    (fun f ↦ le_inf
      ((Submodule.map_mono inf_le_left).trans (map_weightComplex f m))
      ((Submodule.map_mono inf_le_right).trans (f.hodge p)))
    (fun f ↦ by
      rw [Submodule.map_sup]
      exact sup_le_sup (le_inf
        ((Submodule.map_mono inf_le_left).trans (map_weightComplex f (m - 1)))
        ((Submodule.map_mono inf_le_right).trans (f.hodge p)))
        (le_inf ((Submodule.map_mono inf_le_left).trans (map_weightComplex f m))
          ((Submodule.map_mono inf_le_right).trans (f.hodge (p + 1)))))

end RationalMHS

end MathlibExt.Geometry.RationalHodgeStructures
