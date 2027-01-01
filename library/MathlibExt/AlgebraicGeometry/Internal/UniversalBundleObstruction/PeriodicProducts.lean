/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PlaneSubstitution
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.RationalSpecialization

@[expose] public noncomputable section

/-!
# Periodic maps on products and their generic points
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies (pointSection)
open _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles
open _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

universe u

private theorem iterHom_comm {𝒞 : Type*} [Category 𝒞] {X : 𝒞} (f : X ⟶ X) (m : ℕ) :
    iterHom f m ≫ f = f ≫ iterHom f m := by
  induction m with
  | zero => simp [iterHom]
  | succ m ih => rw [iterHom, Category.assoc, ih]

-- An endomorphism of an integral scheme some positive iterate of which is the identity maps the
-- generic point into every nonempty open set.
theorem genImage_mem_of_iterHom {Y : Scheme.{u}} [IsIntegral Y] (τ : Y ⟶ Y) {n : ℕ}
    (hn : iterHom τ (n + 1) = 𝟙 Y) (W : Y.Opens) (hW : Nonempty W) : genImage τ ∈ W := by
  apply genImage_mem
  obtain ⟨⟨w, hw⟩⟩ := hW
  refine ⟨⟨(iterHom τ n).base w, ?_⟩⟩
  change τ.base ((iterHom τ n).base w) ∈ W
  have : (iterHom τ n ≫ τ).base w = w := by
    rw [iterHom_comm, ← iterHom, hn]
    rfl
  rw [← this] at hw
  exact hw

-- Forgetting the base commutes with iteration.
theorem iterHom_left {S : Scheme.{u}} {A : Over S} (f : A ⟶ A) (m : ℕ) :
    (iterHom f m).left = iterHom f.left m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterHom, Over.comp_left, ih]; rfl

-- Iterating a map on the second factor is the product with its iterate.
theorem iterHom_prodMap {S : Scheme.{u}} (A B : Over S) (σ : B ⟶ B) (m : ℕ) :
    iterHom (prod.map (𝟙 A) σ) m = prod.map (𝟙 A) (iterHom σ m) := by
  induction m with
  | zero => exact prod.map_id_id.symm
  | succ m ih => rw [iterHom, ih, prod.map_map, Category.comp_id]; rfl

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
