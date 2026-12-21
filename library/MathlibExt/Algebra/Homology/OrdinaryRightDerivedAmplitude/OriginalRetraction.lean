/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Original natural retractions on ordinary right-derived functors

An original pair of natural transformations whose composite is the identity retains
that composite in every ordinary right-derived degree. The component equations use
the original transformations through the native right-derived action. Two successive
original retractions give the corresponding four-factor equation.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- An original natural retraction retains its identity composite after ordinary
right derivation. -/
@[reassoc]
lemma rightDerived_comp_eq_id_of_comp_eq_id (α : F ⟶ G) (β : G ⟶ F)
    (h : α ≫ β = 𝟙 F) (n : ℕ) :
    NatTrans.rightDerived α n ≫ NatTrans.rightDerived β n = 𝟙 (F.rightDerived n) := by
  calc
    NatTrans.rightDerived α n ≫ NatTrans.rightDerived β n =
        NatTrans.rightDerived (α ≫ β) n := (NatTrans.rightDerived_comp α β n).symm
    _ = NatTrans.rightDerived (𝟙 F) n :=
      congrArg (fun τ : F ⟶ F => NatTrans.rightDerived τ n) h
    _ = 𝟙 (F.rightDerived n) := NatTrans.rightDerived_id F n

/-- The component of an original natural retraction is still a retraction in every
ordinary right-derived degree. -/
@[reassoc]
lemma rightDerived_app_comp_eq_id_of_comp_eq_id (α : F ⟶ G) (β : G ⟶ F)
    (h : α ≫ β = 𝟙 F) (n : ℕ) (X : C) :
    (NatTrans.rightDerived α n).app X ≫ (NatTrans.rightDerived β n).app X =
      𝟙 ((F.rightDerived n).obj X) := by
  change (NatTrans.rightDerived α n ≫ NatTrans.rightDerived β n).app X =
    𝟙 ((F.rightDerived n).obj X)
  exact congrArg (fun τ : F.rightDerived n ⟶ F.rightDerived n => τ.app X)
    (rightDerived_comp_eq_id_of_comp_eq_id α β h n)

/-- Two successive original natural retractions retain their four-factor identity
under the native ordinary right-derived action. -/
@[reassoc]
lemma rightDerived_four_comp_eq_id_of_retractions
    (α : F ⟶ G) (β : G ⟶ F) (γ : G ⟶ H) (δ : H ⟶ G)
    (hFG : α ≫ β = 𝟙 F) (hGH : γ ≫ δ = 𝟙 G) (n : ℕ) :
    (NatTrans.rightDerived α n ≫ NatTrans.rightDerived γ n) ≫
        (NatTrans.rightDerived δ n ≫ NatTrans.rightDerived β n) =
      𝟙 (F.rightDerived n) := by
  have hmiddle := rightDerived_comp_eq_id_of_comp_eq_id γ δ hGH n
  have houter := rightDerived_comp_eq_id_of_comp_eq_id α β hFG n
  calc
    (NatTrans.rightDerived α n ≫ NatTrans.rightDerived γ n) ≫
        (NatTrans.rightDerived δ n ≫ NatTrans.rightDerived β n) =
        NatTrans.rightDerived α n ≫
          ((NatTrans.rightDerived γ n ≫ NatTrans.rightDerived δ n) ≫
            NatTrans.rightDerived β n) := by
      simp only [Category.assoc]
    _ = NatTrans.rightDerived α n ≫
        (𝟙 (G.rightDerived n) ≫ NatTrans.rightDerived β n) :=
      congrArg (fun τ : G.rightDerived n ⟶ G.rightDerived n =>
        NatTrans.rightDerived α n ≫ (τ ≫ NatTrans.rightDerived β n)) hmiddle
    _ = NatTrans.rightDerived α n ≫ NatTrans.rightDerived β n := by
      rw [Category.id_comp]
    _ = 𝟙 (F.rightDerived n) := houter

/-- The four-factor equation for two original natural retractions holds at every
object in every ordinary right-derived degree. -/
@[reassoc]
lemma rightDerived_app_four_comp_eq_id_of_retractions
    (α : F ⟶ G) (β : G ⟶ F) (γ : G ⟶ H) (δ : H ⟶ G)
    (hFG : α ≫ β = 𝟙 F) (hGH : γ ≫ δ = 𝟙 G) (n : ℕ) (X : C) :
    ((NatTrans.rightDerived α n).app X ≫ (NatTrans.rightDerived γ n).app X) ≫
        ((NatTrans.rightDerived δ n).app X ≫ (NatTrans.rightDerived β n).app X) =
      𝟙 ((F.rightDerived n).obj X) := by
  change ((NatTrans.rightDerived α n ≫ NatTrans.rightDerived γ n) ≫
      (NatTrans.rightDerived δ n ≫ NatTrans.rightDerived β n)).app X =
    𝟙 ((F.rightDerived n).obj X)
  exact congrArg (fun τ : F.rightDerived n ⟶ F.rightDerived n => τ.app X)
    (rightDerived_four_comp_eq_id_of_retractions α β γ δ hFG hGH n)

end CategoryTheory.NatTrans
