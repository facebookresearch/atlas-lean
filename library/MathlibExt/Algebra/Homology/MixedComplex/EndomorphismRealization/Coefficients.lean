/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.Naturality
public import MathlibExt.Algebra.Homology.MixedComplex.CoefficientUnitRepresentativeDefects

/-!
# Coefficients of the endomorphism mixed realization

An additive coefficient functor carries the actual realization of d to the
realization of its image, with identity component maps. The chain and mixed
operator squares follow from the single-boundary formulas and preservation
of zero morphisms. These comparisons are natural, compose through successive
coefficients, and carry an actual coefficient-unit map to the commuting
endomorphism square on its original object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace MixedComplex.EndomorphismRealization

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

/-- The coefficient image maps to the realization of the mapped endomorphism. -/
def coefficientHom (F : C ⥤ D) [F.Additive] (V : C) (d : V ⟶ V) :
    F.mapMixedComplex.obj (mixed V d) ⟶ mixed (F.obj V) (F.map d) where
  underlying := ChainComplex.ofHom (fun _ => 𝟙 (F.obj V)) (by
    intro n
    change 𝟙 (F.obj V) ≫ (underlying (F.obj V) (F.map d)).d (n + 1) n =
      F.map ((underlying V d).d (n + 1) n) ≫ 𝟙 (F.obj V)
    simp only [underlying, ChainComplex.of_d, differential]
    by_cases hn : n = 1
    · simp only [if_pos hn, Category.id_comp, Category.comp_id]
    · simp only [if_neg hn, F.map_zero, zero_comp, comp_zero])
  comm_B' n := by
    change 𝟙 (F.obj V) ≫ (if n = 0 then F.map d else 0) =
      F.map (if n = 0 then d else 0) ≫ 𝟙 (F.obj V)
    by_cases hn : n = 0
    · simp only [if_pos hn, Category.id_comp, Category.comp_id]
    · simp only [if_neg hn, F.map_zero, zero_comp, comp_zero]

/-- The reverse coefficient model map has the same identity components. -/
def coefficientInv (F : C ⥤ D) [F.Additive] (V : C) (d : V ⟶ V) :
    mixed (F.obj V) (F.map d) ⟶ F.mapMixedComplex.obj (mixed V d) where
  underlying := ChainComplex.ofHom (fun _ => 𝟙 (F.obj V)) (by
    intro n
    change 𝟙 (F.obj V) ≫ F.map ((underlying V d).d (n + 1) n) =
      (underlying (F.obj V) (F.map d)).d (n + 1) n ≫ 𝟙 (F.obj V)
    simp only [underlying, ChainComplex.of_d, differential]
    by_cases hn : n = 1
    · simp only [if_pos hn, Category.id_comp, Category.comp_id]
    · simp only [if_neg hn, F.map_zero, zero_comp, comp_zero])
  comm_B' n := by
    change 𝟙 (F.obj V) ≫ F.map (if n = 0 then d else 0) =
      (if n = 0 then F.map d else 0) ≫ 𝟙 (F.obj V)
    by_cases hn : n = 0
    · simp only [if_pos hn, Category.id_comp, Category.comp_id]
    · simp only [if_neg hn, F.map_zero, zero_comp, comp_zero]

/-- Applying coefficients gives the actual realization of the mapped endomorphism. -/
def coefficientIso (F : C ⥤ D) [F.Additive] (V : C) (d : V ⟶ V) :
    F.mapMixedComplex.obj (mixed V d) ≅ mixed (F.obj V) (F.map d) where
  hom := coefficientHom F V d
  inv := coefficientInv F V d
  hom_inv_id := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    change 𝟙 (F.obj V) ≫ 𝟙 (F.obj V) = 𝟙 (F.obj V)
    rw [Category.id_comp]
  inv_hom_id := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    change 𝟙 (F.obj V) ≫ 𝟙 (F.obj V) = 𝟙 (F.obj V)
    rw [Category.id_comp]

/-- The forward coefficient comparison has identity component maps. -/
@[simp]
lemma coefficientIso_hom_f (F : C ⥤ D) [F.Additive] (V : C) (d : V ⟶ V) (n : ℕ) :
    (coefficientIso F V d).hom.underlying.f n = 𝟙 (F.obj V) :=
  rfl

/-- The reverse coefficient comparison has identity component maps. -/
@[simp]
lemma coefficientIso_inv_f (F : C ⥤ D) [F.Additive] (V : C) (d : V ⟶ V) (n : ℕ) :
    (coefficientIso F V d).inv.underlying.f n = 𝟙 (F.obj V) :=
  rfl

/-- Additivity maps the original commuting endomorphism square. -/
lemma coefficient_square (F : C ⥤ D) [F.Additive]
    {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) :
    F.map d ≫ F.map p = F.map p ≫ F.map e := by
  rw [← F.map_comp, hp, F.map_comp]

/-- Coefficient comparisons preserve the original component maps on commuting squares. -/
lemma coefficientIso_naturality (F : C ⥤ D) [F.Additive]
    {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) :
    F.mapMixedComplex.map (map p hp) ≫ (coefficientIso F W e).hom =
      (coefficientIso F V d).hom ≫ map (F.map p) (coefficient_square F p hp) := by
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  change F.map p ≫ 𝟙 (F.obj W) = 𝟙 (F.obj V) ≫ F.map p
  rw [Category.comp_id, Category.id_comp]

/-- The comparison for successive coefficients is the two-stage actual comparison. -/
lemma coefficientIso_comp (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    (V : C) (d : V ⟶ V) :
    G.mapMixedComplex.map (coefficientIso F V d).hom ≫
        (coefficientIso G (F.obj V) (F.map d)).hom =
      (coefficientIso (F ⋙ G) V d).hom := by
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  change G.map (𝟙 (F.obj V)) ≫ 𝟙 (G.obj (F.obj V)) = 𝟙 (G.obj (F.obj V))
  rw [G.map_id, Category.id_comp]

section Units

variable [Abelian C]

/-- Naturality of a coefficient unit gives its original commuting endomorphism square. -/
lemma unit_square (F : C ⥤ C) [F.Additive] (η : 𝟭 C ⟶ F)
    (V : C) (d : V ⟶ V) : d ≫ η.app V = η.app V ≫ F.map d :=
  η.naturality d

/-- The actual coefficient-unit mixed map becomes the original object square
under the coefficient realization isomorphism. -/
lemma coefficientUnitMixedMap_model (F : C ⥤ C) [F.Additive]
    (η : 𝟭 C ⟶ F) (V : C) (d : V ⟶ V) :
    coefficientUnitMixedMap F η (mixed V d) ≫ (coefficientIso F V d).hom =
      map (η.app V) (unit_square F η V d) := by
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  change (𝟙 V ≫ η.app V) ≫ 𝟙 (F.obj V) = η.app V
  rw [Category.id_comp, Category.comp_id]

end Units

end MixedComplex.EndomorphismRealization
