/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.SimplexParameterMinimum
import MathlibExt.AlgebraicTopology.SimplicialObject.ConstantSourcePrism
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
meta import Mathlib.Tactic.FinCases

/-!
# Coordinates of minimum simplex parameters and a constant-source edge

The first input is the nondegenerate identity edge of `Δ[1]`. The parameter is
constant zero or constant one. Taking the minimum gives second coordinates
`(0,0)` or `(0,1)`, while the domain map gives `(0,1)` in both cases and pullback
retains the constant parameter. The first coordinate remains the identity edge.

The same identity edge gives a simplicial homotopy from the constant-zero
vertex to the constant-one vertex. Its degree-zero homotopy component is the
actual identity edge, with distinct endpoints.
-/

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.SimplexParameterMinimum

private abbrev X : SSet.{0} := SSet.stdSimplex.obj ⦋1⦌
private abbrev degree : SimplexCategoryᵒᵖ := op ⦋1⦌
private abbrev did : ⦋1⦌ ⟶ ⦋1⦌ := 𝟙 _

private def x : X.obj degree := SSet.stdSimplex.objEquiv.symm did

private def parameter (b : Fin 2) : X.obj degree :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ b)

private def input (b : Fin 2) : (X ⊗ X).obj degree := (x, parameter b)

private lemma x_coordinate (i : Fin 2) : SSet.stdSimplex.asOrderHom x i = i := rfl

private lemma parameter_coordinate (b i : Fin 2) :
    SSet.stdSimplex.asOrderHom (parameter b) i = b := rfl

private abbrev minimum : X ⊗ X ⟶ X ⊗ X :=
  SSet.SimplexParameterComparison.minimumMap did did

private abbrev domain : X ⊗ X ⟶ X ⊗ X :=
  SSet.SimplexParameterComparison.domainMap did did

private abbrev pullback : X ⊗ X ⟶ X ⊗ X :=
  SSet.SimplexParameterComparison.pullbackMap (q := ⦋1⦌) did

private def firstCoords (f : X ⊗ X ⟶ X ⊗ X) (b : Fin 2) : Fin 2 × Fin 2 :=
  (SSet.stdSimplex.asOrderHom ((f.app degree (input b)).1) 0,
    SSet.stdSimplex.asOrderHom ((f.app degree (input b)).1) 1)

private def secondCoords (f : X ⊗ X ⟶ X ⊗ X) (b : Fin 2) : Fin 2 × Fin 2 :=
  (SSet.stdSimplex.asOrderHom ((f.app degree (input b)).2) 0,
    SSet.stdSimplex.asOrderHom ((f.app degree (input b)).2) 1)

private lemma minimum_first (b : Fin 2) : (minimum.app degree (input b)).1 = x := by
  rw [SSet.SimplexParameterComparison.minimumMap_fst_apply]
  change (SSet.stdSimplex.map did).app degree x = x
  simp [did]

private lemma minimum_coordinate (b i : Fin 2) :
    SSet.stdSimplex.asOrderHom ((minimum.app degree (input b)).2) i = min i b := by
  rw [SSet.SimplexParameterComparison.minimumMap_snd_apply]
  rfl

private lemma domain_coordinate (b i : Fin 2) :
    SSet.stdSimplex.asOrderHom ((domain.app degree (input b)).2) i = i := by
  rw [SSet.SimplexParameterComparison.domainMap_apply]
  change SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.map did).app degree x) i = i
  simp only [did, Functor.map_id, NatTrans.id_app]
  rfl

private lemma pullback_coordinate (b i : Fin 2) :
    SSet.stdSimplex.asOrderHom ((pullback.app degree (input b)).2) i = b := by
  rw [SSet.SimplexParameterComparison.pullbackMap_apply]
  exact parameter_coordinate b i

example : x ∈ X.nonDegenerate 1 :=
  SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1

example (b i : Fin 2) :
    (SSet.stdSimplex.asOrderHom
        ((SSet.SimplexParameterComparison.coordinateMap
          (SimplexCategory.ParameterComparison.minimumCoordinates did did)).app
            degree (input b)).1 i,
      SSet.stdSimplex.asOrderHom
        ((SSet.SimplexParameterComparison.coordinateMap
          (SimplexCategory.ParameterComparison.minimumCoordinates did did)).app
            degree (input b)).2 i) = (i, min i b) :=
  SSet.SimplexParameterComparison.coordinateMap_apply
    (SimplexCategory.ParameterComparison.minimumCoordinates did did) degree (input b) i

example (b : Fin 2) : firstCoords minimum b = (0, 1) := by
  simp only [firstCoords, minimum_first]
  rfl

example : secondCoords minimum 0 = (0, 0) := by
  simp only [secondCoords, minimum_coordinate]
  decide

example : secondCoords minimum 1 = (0, 1) := by
  simp only [secondCoords, minimum_coordinate]
  decide

example : secondCoords domain 0 = (0, 1) := by
  simp only [secondCoords, domain_coordinate]

example : secondCoords domain 1 = (0, 1) := by
  simp only [secondCoords, domain_coordinate]

example : secondCoords pullback 0 = (0, 0) := by
  simp only [secondCoords, pullback_coordinate]

example : secondCoords pullback 1 = (1, 1) := by
  simp only [secondCoords, pullback_coordinate]

example (b : Fin 2) : pullback.app degree (input b) = input b := by
  rw [SSet.SimplexParameterComparison.pullbackMap_apply]
  change ((SSet.stdSimplex.map did).app degree x, parameter b) = (x, parameter b)
  simp [did]

example : minimum ≠ domain := by
  intro h
  have h' := congrArg (fun f : X ⊗ X ⟶ X ⊗ X =>
    SSet.stdSimplex.asOrderHom ((f.app degree (input 0)).2) 1) h
  rw [minimum_coordinate, domain_coordinate] at h'
  exact (by decide : (0 : Fin 2) ≠ 1) h'

private def edge : PUnit ⟶ X.obj (op ⦋1⦌) := CategoryTheory.homOfElement x

private def f : (SimplicialObject.const (Type 0)).obj PUnit ⟶ X :=
  SimplicialObject.ConstantSourcePrism.fromZero (edge ≫ X.δ (1 : Fin 2))

private def g : (SimplicialObject.const (Type 0)).obj PUnit ⟶ X :=
  SimplicialObject.ConstantSourcePrism.fromZero (edge ≫ X.δ (0 : Fin 2))

private lemma hf : edge ≫ X.δ (1 : Fin 2) = f.app (op ⦋0⦌) :=
  (SimplicialObject.ConstantSourcePrism.fromZero_zero
    (edge ≫ X.δ (1 : Fin 2))).symm

private lemma hg : edge ≫ X.δ (0 : Fin 2) = g.app (op ⦋0⦌) :=
  (SimplicialObject.ConstantSourcePrism.fromZero_zero
    (edge ≫ X.δ (0 : Fin 2))).symm

private def prism : SimplicialObject.Homotopy f g :=
  SimplicialObject.ConstantSourcePrism.homotopy f g edge hf hg

private lemma cut_zero :
    SimplexCategory.toMk₁ ((0 : Fin 1).castSucc.succ) = (𝟙 ⦋1⦌) := by
  ext i : 3
  fin_cases i <;> rfl

private lemma h_zero : (prism.h (n := 0) (0 : Fin 1)) PUnit.unit = x := by
  change (SimplicialObject.ConstantSourcePrism.homotopy f g edge hf hg).h
    (n := 0) (0 : Fin 1) PUnit.unit = x
  rw [SimplicialObject.ConstantSourcePrism.homotopy_h, cut_zero]
  simp only [op_id, Functor.map_id, Category.comp_id]
  rfl

private lemma f_zero_coordinate :
    SSet.stdSimplex.asOrderHom (f.app (op ⦋0⦌) PUnit.unit) (0 : Fin 1) = 0 := by
  dsimp only [f]
  rw [SimplicialObject.ConstantSourcePrism.fromZero_zero]
  change SSet.stdSimplex.asOrderHom (X.δ (1 : Fin 2) x) (0 : Fin 1) = 0
  rfl

private lemma g_zero_coordinate :
    SSet.stdSimplex.asOrderHom (g.app (op ⦋0⦌) PUnit.unit) (0 : Fin 1) = 1 := by
  dsimp only [g]
  rw [SimplicialObject.ConstantSourcePrism.fromZero_zero]
  change SSet.stdSimplex.asOrderHom (X.δ (0 : Fin 2) x) (0 : Fin 1) = 1
  rfl

example : (prism.h (n := 0) (0 : Fin 1)) PUnit.unit = x := h_zero

example : (prism.h (n := 0) (0 : Fin 1)) PUnit.unit ∈ X.nonDegenerate 1 := by
  rw [h_zero]
  exact SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1

example :
    SSet.stdSimplex.asOrderHom (f.app (op ⦋0⦌) PUnit.unit) (0 : Fin 1) = 0 ∧
      SSet.stdSimplex.asOrderHom (g.app (op ⦋0⦌) PUnit.unit) (0 : Fin 1) = 1 :=
  ⟨f_zero_coordinate, g_zero_coordinate⟩

example : f ≠ g := by
  intro h
  have h' := congrArg (fun t : (SimplicialObject.const (Type 0)).obj PUnit ⟶ X =>
    SSet.stdSimplex.asOrderHom (t.app (op ⦋0⦌) PUnit.unit) (0 : Fin 1)) h
  rw [f_zero_coordinate, g_zero_coordinate] at h'
  exact (by decide : (0 : Fin 2) ≠ 1) h'

end MathlibExtTest.SimplexParameterMinimum
