/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ClosedPair
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ConePrimitive
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ModuleConeMap
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.PrimitiveCriterion

/-! # The Hom complex out of a cofibrant right DG module preserves trivial fibrations -/

public section

open CategoryTheory MathlibExt.DGSource CochainComplex CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleShifts

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {P A B : RightModule k C}

private theorem id_trivial (A : RightModule k C) : IsModuleTrivialFibration (𝟙 A) := by
  intro x
  rw [component_id]
  exact ⟨quasiIso_of_isIso _, fun _ ↦ Function.surjective_id⟩

/-- Lift a prescribed primitive through postcomposition. The closed pair `(-z,b)` lifts along
the map from the identity cone to the cone of `q`; its second coordinate is the required lift. -/
theorem homPostcompose_primitive_lift (hP : IsCofibrantModule P) (q : A ⟶ B)
    (hq : IsModuleTrivialFibration q) {n : ℤ} (z : DGHom k (n + 1) P A)
    (hz : dgDifferential k (n + 1) z = 0) (b : DGHom k n P B)
    (h : (homPostcompose P q).f (n + 1) z = dgDifferential k n b) :
    ∃ a : DGHom k n P A, dgDifferential k n a = z ∧ (homPostcompose P q).f n a = b := by
  let L := coneSquareMap (𝟙 A) q (𝟙 A) q rfl
  have ht : IsModuleTrivialFibration L := coneSquareMap_trivial _ _ _ _ _ (id_trivial A) hq
  obtain ⟨w, hw, hL⟩ := exists_closed_homPostcompose_lift hP L ht (conePair q (-z) b)
    (conePair_neg_closed q z hz b h)
  let u := secondHom (𝟙 A) w
  have hx (x : Cᵒᵖ) :
      δ n (n + 1) (DGFunctor.dgApp k n x u : Cochain _ _ n) = DGFunctor.dgApp k (n + 1) x z ∧
      (DGFunctor.dgApp k n x u : Cochain _ _ n).comp (Cochain.ofHom (moduleComponent q x))
        (add_zero _) = DGFunctor.dgApp k n x b := by
    have ew := (component_delta w x).trans ((congrArg (DGFunctor.dgApp k (n + 1) x) hw).trans
      (map_zero _))
    have eq := ((homPostcompose_app L w x).symm.trans (congrArg (DGFunctor.dgApp k n x) hL)).trans
      (conePair_app q (-z) b x)
    rw [map_neg] at eq
    have emap : moduleComponent L x = conePoint (𝟙 A) q (𝟙 A) q rfl x :=
      coneSquareMap_component _ _ _ _ _ x
    rw [emap, conePoint_eq (𝟙 A) q (𝟙 A) q rfl x rfl] at eq
    dsimp only [u]
    rw [secondHom_app]
    exact mappingCone.primitive_of_cone_lift (moduleComponent (𝟙 A) x) (component_id A x)
      (moduleComponent q x) _ (DGFunctor.dgApp k n x w) ew (DGFunctor.dgApp k (n + 1) x z)
      (DGFunctor.dgApp k n x b) eq
  refine ⟨u, DGFunctor.dgHom_ext k fun x ↦ ?_, DGFunctor.dgHom_ext k fun x ↦ ?_⟩
  · exact (component_delta u x).symm.trans (hx x).1
  · exact (homPostcompose_app q u x).trans (hx x).2

/-- A surjective quasi-isomorphism of right DG modules remains a surjective quasi-isomorphism
on the actual cochain Hom complex out of any projectively cofibrant module. -/
theorem homPostcompose_trivial (hP : IsCofibrantModule P) (q : A ⟶ B)
    (hq : IsModuleTrivialFibration q) :
    (∀ n, Function.Surjective ((homPostcompose P q).f n)) ∧ QuasiIso (homPostcompose P q) :=
  surjective_quasiIso_of_primitive_lift _ fun _ z hz b h ↦ homPostcompose_primitive_lift hP q hq
    z hz b h

end MathlibExt.CategoryTheory.DGModuleConeShiftModels
