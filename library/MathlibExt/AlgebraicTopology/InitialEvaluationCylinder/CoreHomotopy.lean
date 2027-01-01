/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.WeakEquivalence
public import MathlibExt.AlgebraicTopology.NativeSZeroFoldModels
public import MathlibExt.AlgebraicTopology.StableInfinityMappingSpaceMaps

/-!
# Precomposition by naturally equivalent maps on native cores

Pair the inverse triangles of two equivalences, then apply enriched
composition. This gives the simplicial homotopy needed on the whole
core of the functor object.
-/

open CategoryTheory MonoidalCategory Opposite SSet SimplicialCategory
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u

noncomputable section

namespace MathlibExt.AlgebraicTopology.InitialEvaluationCylinder

open QuasicategoricalModels StableInfinityMappingSpaceMaps NativeSZeroFoldModels

variable {X Y Z : SSet.{u}}

private lemma pair_equivalence {x : X _⦋1⦌} {y : Y _⦋1⦌}
    (hx : IsEquivalenceEdge X x) (hy : IsEquivalenceEdge Y y) :
    IsEquivalenceEdge (X ⊗ Y) (x, y) := by
  obtain ⟨u, a, b, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hx
  obtain ⟨v, c, d, g₁, g₂, g₃, g₄, g₅, g₆⟩ := hy
  exact ⟨(u, v), (a, c), (b, d), Prod.ext h₁ g₁, Prod.ext h₂ g₂, Prod.ext h₃ g₃,
    Prod.ext h₄ g₄, Prod.ext h₅ g₅, Prod.ext h₆ g₆⟩

private lemma core_edge {e : X _⦋1⦌} (h : IsEquivalenceEdge X e) :
    IsCoreSimplex X (op ⦋1⦌) e := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · have eq : edgeInclusion (n := ⦋1⦌) 0 0 le_rfl =
        SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 := by ext k; fin_cases k <;> rfl
    erw [eq, op_comp, Functor.map_comp_apply]
    exact identity_edge_isEquivalence X _
  · have eq : edgeInclusion (n := ⦋1⦌) 0 1 (by decide) = 𝟙 _ := by
      ext k; fin_cases k <;> rfl
    erw [eq, op_id, Functor.map_id_apply]
    exact h
  · exact False.elim ((by decide : ¬(1 : Fin 2) ≤ 0) hij)
  · have eq : edgeInclusion (n := ⦋1⦌) 1 1 le_rfl =
        SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by ext k; fin_cases k <;> rfl
    erw [eq, op_comp, Functor.map_comp_apply]
    exact identity_edge_isEquivalence X _

private def pair : core X ⊗ core Y ⟶ core (X ⊗ Y) where
  app _ := ↾fun a ↦ ⟨(a.1.val, a.2.val),
    fun i j h ↦ pair_equivalence (a.1.property i j h) (a.2.property i j h)⟩
  naturality _ _ _ := rfl

/-- Precomposition with naturally equivalent maps gives a simplicial
cylinder between the maps of functor cores for every target simplicial set. -/
public lemma precomposition_cylinder {f g : X ⟶ Y}
    (h : NaturallyEquivalentMaps f g) (Z : SSet.{u}) :
    ∃ H : core (mapping Y Z) ⊗ Δ[1] ⟶ core (mapping X Z),
      ι₀ ≫ H = coreMap (precomposition f Z) ∧ ι₁ ≫ H = coreMap (precomposition g Z) := by
  obtain ⟨e, he, hs, ht⟩ := h
  let a : (core (mapping X Y)) _⦋1⦌ := ⟨e, core_edge he⟩
  let F := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.snd (core (mapping Y Z)) Δ[1] ≫ SSet.yonedaEquiv.symm a)
    (CartesianMonoidalCategory.fst _ _)
  refine ⟨F ≫ pair ≫ coreMap (sHomComp X Y Z), ?_, ?_⟩
  · ext n x
    apply Subtype.ext
    change _ = (sHomComp X Y Z).app n
      ((mapping X Y).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (mappingZero X Y f), x.val)
    rw [← hs]
    unfold SimplicialObject.δ
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  · ext n x
    apply Subtype.ext
    change _ = (sHomComp X Y Z).app n
      ((mapping X Y).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (mappingZero X Y g), x.val)
    rw [← ht]
    unfold SimplicialObject.δ
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl

/-- A map with a strict section and a natural equivalence from the
other composite to the identity satisfies the categorical weak equivalence
test on every native mapping core. -/
public theorem weak_of_section (f : X ⟶ Y) (g : Y ⟶ X) (hg : g ≫ f = 𝟙 Y)
    (h : NaturallyEquivalentMaps (f ≫ g) (𝟙 X)) : CategoricalWeakEquivalence f := by
  intro Z _
  obtain ⟨H, h₀, h₁⟩ := precomposition_cylinder h Z
  refine IntervalRealization.weak_of_retraction _ (coreMap (precomposition g Z)) ?_ H ?_ ?_
  · rw [← coreMap_comp, ← coreMap_id]
    exact congrArg coreMap ((eHomWhiskerRight_comp SSet g f Z).symm.trans
      (by rw [hg, eHomWhiskerRight_id]))
  · rw [h₀, ← coreMap_comp]
    exact congrArg coreMap (eHomWhiskerRight_comp SSet f g Z)
  · rw [h₁, ← coreMap_id]
    exact congrArg coreMap (eHomWhiskerRight_id SSet X Z)

end MathlibExt.AlgebraicTopology.InitialEvaluationCylinder
