/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupTorsorGeometry
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The scheme-valued orbit relation

For an internal group action the two maps from the action graph define an equivalence
relation on maps from each test scheme. Inversion interchanges the two projections.
-/

@[expose] public noncomputable section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
variable {S : Scheme.{u}} {G D : Over S} [GrpObj G] [ModObj G D]

private theorem actionDecomp {W : Over S} (a : W ⟶ G ⊗ D) :
    (a ≫ fst G D) • (a ≫ snd G D) = a ≫ γ[G,D] := by
  rw [Hom.smul_def, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]

private def swapAction : G ⊗ D ⟶ G ⊗ D := lift (fst G D)⁻¹ γ[G,D]

private theorem swapAction_act : swapAction (G := G) (D := D) ≫ γ[G,D] = snd G D := by
  change (fst G D)⁻¹ • γ[G,D] = _
  rw [show γ[G,D] = (fst G D) • (snd G D) from (by simp [Hom.smul_def])]
  exact inv_smul_smul _ _

private theorem swapAction_iso : IsIso (swapAction (G := G) (D := D)) := by
  have e : swapAction (G := G) (D := D) ≫ swapAction = 𝟙 _ := by
    ext1
    · change swapAction ≫ lift _ _ ≫ fst G D = _
      rw [lift_fst, GrpObj.comp_inv]
      simp [swapAction]
    · change swapAction ≫ lift _ _ ≫ snd G D = _
      rw [lift_snd, swapAction_act, Category.id_comp]
  exact ⟨⟨swapAction, e, e⟩⟩

/-- The action map has every isomorphism-invariant property of the second projection. -/
theorem propAction (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (h : P (snd G D).left) : P γ[G,D].left := by
  have hs : IsIso (swapAction (G := G) (D := D)) := swapAction_iso
  have e : γ[G,D].left = swapAction.left ≫ (snd G D).left :=
    (congrArg Over.Hom.left (lift_snd (fst G D)⁻¹ γ[G,D])).symm
  rwa [e, P.cancel_left_of_respectsIso]

variable (G D) in
/-- The two maps from the action graph induce an equivalence relation on scheme-valued points. -/
theorem equivAction (T : Scheme.{u}) : Equivalence fun x y : T ⟶ D.left =>
    ∃ a : T ⟶ (G ⊗ D).left, a ≫ (snd G D).left = x ∧ a ≫ γ[G,D].left = y where
  refl x := by
    let W := Over.mk (x ≫ D.hom)
    let v : W ⟶ D := Over.homMk x
    exact ⟨(lift (1 : W ⟶ G) v).left, congrArg Over.Hom.left (lift_snd _ v),
      congrArg Over.Hom.left (one_smul (W ⟶ G) v)⟩
  symm := by
    rintro _ _ ⟨a, rfl, rfl⟩
    refine ⟨a ≫ swapAction.left, ?_, ?_⟩
    · rw [Category.assoc]
      exact congrArg (a ≫ ·) (congrArg Over.Hom.left (lift_snd (fst G D)⁻¹ γ[G,D]))
    · rw [Category.assoc]
      exact congrArg (a ≫ ·) (congrArg Over.Hom.left (swapAction_act (G := G) (D := D)))
  trans := by
    rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, e, rfl⟩
    let W := Over.mk (a ≫ (G ⊗ D).hom)
    let u : W ⟶ G ⊗ D := Over.homMk a
    let v : W ⟶ G ⊗ D := Over.homMk b (by
      change b ≫ (G ⊗ D).hom = a ≫ (G ⊗ D).hom
      calc
        b ≫ (G ⊗ D).hom = (b ≫ (snd G D).left) ≫ D.hom := by rw [Category.assoc, Over.w]
        _ = (a ≫ γ[G,D].left) ≫ D.hom := congrArg (· ≫ D.hom) e
        _ = a ≫ (G ⊗ D).hom := by rw [Category.assoc, Over.w]; rfl)
    have uv : u ≫ γ[G,D] = v ≫ snd G D := Over.OverMorphism.ext e.symm
    let g := (v ≫ fst G D) * (u ≫ fst G D)
    refine ⟨(lift g (u ≫ snd G D)).left, congrArg Over.Hom.left (lift_snd ..), ?_⟩
    apply congrArg Over.Hom.left (show g • (u ≫ snd G D) = v ≫ γ[G,D] from ?_)
    rw [show g = _ * _ from rfl, mul_smul, actionDecomp, uv, actionDecomp]

end MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
