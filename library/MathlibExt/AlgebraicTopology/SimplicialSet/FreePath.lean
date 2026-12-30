/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexFirstContraction

/-!
# Constant simplicial paths and evaluation

Precomposition with the first-vertex contraction of the interval shrinks a path to its
initial vertex. The contraction leaves constant paths fixed throughout.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet.FreePath

variable (Y : SSet.{u})

/-- The constant-path inclusion, adjoint to the projection away from the interval. -/
def constantPath : Y ⟶ (ihom Δ[1]).obj Y := curry (snd _ _)

/-- Evaluate an internal map at a specified vertex of its domain. -/
def evaluate {A : SSet.{u}} (v : A _⦋0⦌) : (ihom A).obj Y ⟶ Y :=
  lift (SSet.const v) (𝟙 _) ≫ (ihom.ev A).app Y

/-- Evaluating a family of maps at a vertex restricts its adjoint to that vertex. -/
lemma comp_evaluate {A B : SSet.{u}} (v : A _⦋0⦌) (f : B ⟶ (ihom A).obj Y) :
    f ≫ evaluate Y v = lift (SSet.const v) (𝟙 B) ≫ uncurry f := by
  rw [evaluate, uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Each endpoint evaluates a constant path to its value. -/
lemma constantPath_evaluate (i : Fin 2) :
    constantPath Y ≫ evaluate Y (stdSimplex.obj₀Equiv.symm i) = 𝟙 Y := by
  rw [comp_evaluate, constantPath, uncurry_curry, lift_snd]

local notation "P" => Functor.obj (ihom Δ[1])

/-- At time `t` evaluate the original path at `min(s,t)` instead of `s`. -/
def shrink : P Y ⊗ Δ[1] ⟶ P Y :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (stdSimplex.homotopyConstFirstId 1).h)
    (snd _ _ ≫ fst _ _) ≫ (ihom.ev Δ[1]).app Y)

/-- At time zero shrinking replaces the path by the constant path at its initial vertex. -/
lemma shrink_zero : (ι₀ : P Y ⟶ _) ≫ shrink Y =
    evaluate Y (stdSimplex.obj₀Equiv.symm 0) ≫ constantPath Y := by
  apply uncurry_injective
  rw [uncurry_natural_left, shrink, uncurry_curry, uncurry_natural_left,
    constantPath, uncurry_curry]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨s, p⟩
  have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] => f.app d s)
    (stdSimplex.homotopyConstFirstId 1).h₀
  exact congrArg (fun v => ((ihom.ev Δ[1]).app Y).app d (v, p)) h

/-- At time one shrinking returns the original path. -/
lemma shrink_one : (ι₁ : P Y ⟶ _) ≫ shrink Y = 𝟙 _ := by
  apply uncurry_injective
  rw [uncurry_natural_left, shrink, uncurry_curry, uncurry_id_eq_ev]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨s, p⟩
  have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] => f.app d s)
    (stdSimplex.homotopyConstFirstId 1).h₁
  exact congrArg (fun v => ((ihom.ev Δ[1]).app Y).app d (v, p)) h

/-- The whole cylinder on the constant-path inclusion is stationary under shrinking. -/
lemma shrink_constant : constantPath Y ▷ Δ[1] ≫ shrink Y = fst _ _ ≫ constantPath Y := by
  apply uncurry_injective
  rw [uncurry_natural_left, shrink, uncurry_curry, uncurry_natural_left,
    constantPath, uncurry_curry]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨s, y, t⟩
  let v := (stdSimplex.homotopyConstFirstId 1).h.app d (s, t)
  change ((Δ[1] ◁ curry (snd Δ[1] Y) ≫ (ihom.ev Δ[1]).app Y).app d) (v, y) = y
  rw [whiskerLeft_curry_ihom_ev_app]
  rfl

end SSet.FreePath
