/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HolomorphicSheafHiggsModels
import MathlibExt.Algebra.Category.ModuleCat.Sheaf.Monoidal

/-!
# Associativity of the holomorphic sheaf tensor product

For three sheaves of holomorphic modules, the associator takes the section
$(e \otimes f) \otimes g$ to $e \otimes (f \otimes g)$ on every open set.
-/

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicSheafHiggsModels
open scoped Manifold ContDiff TensorProduct

-- The two ways of inserting the reflection unit agree up to this isomorphism.
private noncomputable def reassociateReflectedTensor {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {L : C ⥤ D} {R : D ⥤ C}
    [L.Monoidal] [R.Full] [R.Faithful] (adj : L ⊣ R) (X Y Z : C) :
    { e : L.obj (R.obj (L.obj (X ⊗ Y)) ⊗ Z) ≅ L.obj (X ⊗ R.obj (L.obj (Y ⊗ Z))) //
      (adj.unit.app (X ⊗ Y) ▷ Z) ≫ adj.unit.app _ ≫ R.map e.hom =
        ((α_ X Y Z).hom ≫ X ◁ adj.unit.app (Y ⊗ Z)) ≫ adj.unit.app _ } := by
  let l := adj.unit.app (X ⊗ Y) ▷ Z
  let r := (α_ X Y Z).hom ≫ X ◁ adj.unit.app (Y ⊗ Z)
  have hl : IsIso (L.map l) := by
    dsimp only [l]
    rw [Functor.Monoidal.map_whiskerRight]
    infer_instance
  have hr : IsIso (L.map r) := by
    dsimp only [r]
    rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
    infer_instance
  let e := (asIso (L.map l)).symm ≪≫ asIso (L.map r)
  have h : L.map l ≫ e.hom = L.map r := by simp [e]
  refine ⟨e, ?_⟩
  rw [← adj.unit_naturality_assoc l, ← R.map_comp, h, adj.unit_naturality]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- Native tensor association preserves every actual triple pure tensor. -/
public noncomputable def native_holomorphic_tensor_associator :
    TensorAssociatorSource (n := n) (M := M) := by
  let O := holomorphicCommutativePresheaf (n := n) (M := M)
  have hO : Presheaf.IsSheaf (Opens.grothendieckTopology M) (O ⋙ forget₂ CommRingCat RingCat) :=
    (holomorphicStructureRing (n := n) (M := M)).property
  let adj := SheafOfModules.sheafifyAdj O hO
  let P := SheafOfModules.toPMod O hO
  let a (E F G : HolomorphicModules (n := n) (M := M)) :=
    reassociateReflectedTensor adj (P.obj E) (P.obj F) (P.obj G)
  refine ⟨fun E F G ↦ (a E F G).val, ?_⟩
  intro E F G U e f g
  exact congrArg (fun k ↦ (k.app (op U)).hom ((e ⊗ₜ f) ⊗ₜ g)) (a E F G).property
