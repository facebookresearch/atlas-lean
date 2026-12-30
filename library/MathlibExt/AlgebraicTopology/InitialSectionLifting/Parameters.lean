/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import MathlibExt.AlgebraicTopology.InitialSectionLifting.RelativeHorn

/-!
# Families with prescribed parameter boundary

A map on a diagram times a parameter simplex can be viewed as a map
from the diagram into a mapping object. Express the base, boundary,
and horizontal conditions on its individual simplices.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u

noncomputable section

namespace MathlibExt.AlgebraicTopology.InitialSectionLifting

open Subcomplex.PairingCore CategoricalCocartesianSections

variable {V A B E T : SSet.{u}} {n : ℕ}

/-- Apply `MonoidalClosed.curry` in the parameter variable after exchanging
the diagram and the parameter by the braiding. -/
@[expose] public def transpose (V T E : SSet.{u}) : (V ⊗ T ⟶ E) ≃ (V ⟶ mapping T E) where
  toFun a := MonoidalClosed.curry ((β_ T V).hom ≫ a)
  invFun b := (β_ V T).hom ≫ MonoidalClosed.uncurry b
  left_inv a := by dsimp only; erw [MonoidalClosed.uncurry_curry, ← Category.assoc,
    SymmetricCategory.symmetry, Category.id_comp]
  right_inv b := by dsimp only; erw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp,
    MonoidalClosed.curry_uncurry]

/-- Evaluating the uncurried parameter family at a pair of simplices. -/
public lemma transpose_apply (a : V ⟶ mapping T E) {i : SimplexCategoryᵒᵖ}
    (x : V.obj i) (t : T.obj i) :
    ((transpose V T E).symm a).app i (x, t) = ((a.app i x).app i (𝟙 i)) t := rfl

/-- Naturality of the transposition along diagram maps. -/
public lemma transpose_comp (c : A ⟶ V) (a : V ⊗ T ⟶ E) :
    transpose A T E (c ▷ T ≫ a) = c ≫ transpose V T E a := by
  apply (transpose A T E).symm.injective
  rw [Equiv.symm_apply_apply]
  have h := (transpose V T E).symm_apply_apply a
  ext i x
  exact (congrArg (fun g ↦ g (c.app i x.1, x.2)) (congr_app h i)).symm

variable (p : E ⟶ B) (q : A ⟶ B) (b : A ⊗ ∂Δ[n].toSSet ⟶ E)

/-- A family above a diagram map, extending the given parameter boundary
and cocartesian in the diagram direction at each parameter vertex. -/
public structure Extends (c : V ⟶ A) (a : V ⊗ Δ[n] ⟶ E) : Prop where
  /-- Agreement with the specified base on every simplex. -/
  over : a ≫ p = fst _ _ ≫ c ≫ q
  /-- Agreement with the original family on the boundary. -/
  boundary : c ▷ _ ≫ b = _ ◁ ∂Δ[n].ι ≫ a
  /-- The horizontal edge condition. -/
  horizontal : Horizontal p a

/-- The same three conditions on a single diagram simplex and its
corresponding simplex of the parameter mapping object. -/
@[expose] public def compatible (m : ℕ) (x : A _⦋m⦌) (a : (mapping Δ[n] E) _⦋m⦌) : Prop :=
  (∀ t, p.app _ (a.app _ (𝟙 (op ⦋m⦌)) t) = q.app _ x) ∧
  (∀ t : ∂Δ[n].toSSet _⦋m⦌, b.app _ (x, t) = a.app _ (𝟙 (op ⦋m⦌)) t.val) ∧
  ∀ (f : op ⦋m⦌ ⟶ op ⦋1⦌) (r : (Δ[n] : SSet.{u}) _⦋0⦌),
    IsCocartesianEdge p (a.app _ f ((Δ[n] : SSet).σ 0 r))

/-- The pointwise relation for a map into the parameter mapping object
is equivalent to the three family conditions after transposition. -/
public lemma related_iff (c : V ⟶ A) (a : V ⟶ mapping Δ[n] E) :
    Related (compatible p q b) c a ↔ Extends p q b c ((transpose V Δ[n] E).symm a) := by
  constructor
  · intro h
    constructor
    · ext ⟨⟨m⟩⟩ x
      exact (h m x.1).1 x.2
    · ext ⟨⟨m⟩⟩ x
      exact (h m x.1).2.1 x.2
    · intro r e
      exact (h 1 e).2.2 (𝟙 _) r
  · intro h m x
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun f r ↦ ?_⟩
    · exact congrArg (fun g ↦ g (x, t)) (congr_app h.over _)
    · exact congrArg (fun g ↦ g (x, t)) (congr_app h.boundary _)
    · have e := h.horizontal r (V.map f x)
      rw [transpose_apply, NatTrans.naturality_apply] at e
      change IsCocartesianEdge p ((a.app _ x).app _ (f ≫ 𝟙 _) ((Δ[n] : SSet).σ 0 r)) at e
      rwa [Category.comp_id] at e

end MathlibExt.AlgebraicTopology.InitialSectionLifting
