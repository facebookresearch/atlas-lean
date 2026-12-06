/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.LowDegreeCochain
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Pullback of low-degree Lie–Rinehart cochains

A Lie–Rinehart morphism over the identity of the coefficient algebra pulls back
one- and two-cochains by precomposition in each input. The pullbacks are linear over
the coefficient algebra, commute with the base-linear coboundaries in degrees zero
and one, and preserve the wedge of two one-cochains. In degree zero the map is the
identity on coefficients.
-/

public section

open LieRinehartCohomology
open scoped LieRing

namespace LieRinehartAlgebra.Hom

variable {R A L M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
  [LieRing M] [Module A M] [LieRingModule M A] [LieAlgebra R M]
  [LieRing N] [Module A N] [LieRingModule N A] [LieAlgebra R N]

private lemma lcomp_eval (f : Hom (AlgHom.id R A) L M) (α : OneCochain A M) (x : L) :
    LinearMap.lcomp A A f.toLinearMap' α x = α (f x) :=
  LinearMap.lcomp_apply (S := A) (N := A) f.toLinearMap' α x

/-- Pullback of two-cochains along `f` over the identity of `A` is the `A`-linear map
sending an alternating `A`-bilinear form `ω` to the form taking `(x, y)` to `ω (f x, f y)`. -/
def pullbackTwo (f : Hom (AlgHom.id R A) L M) : TwoCochain A M →ₗ[A] TwoCochain A L where
  toFun ω := ω.compLinearMap f.toLinearMap'
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The pulled-back two-cochain evaluates the original form on the images of both inputs. -/
@[simp] lemma pullbackTwo_apply (f : Hom (AlgHom.id R A) L M)
    (ω : TwoCochain A M) (x y : L) : f.pullbackTwo ω ![x, y] = ω ![f x, f y] := by
  change ω (fun i ↦ f (![x, y] i)) = _
  apply congrArg ω
  funext i
  fin_cases i <;> rfl

/-- Pullback along the identity is the identity on one-cochains. -/
@[simp] lemma pullbackOne_id :
    LinearMap.lcomp A A (Hom.id : Hom (AlgHom.id R A) L L).toLinearMap' = LinearMap.id := by
  apply LinearMap.ext
  intro α
  exact LinearMap.ext fun _ ↦ by rfl

/-- Pullback along the identity is the identity on two-cochains. -/
@[simp] lemma pullbackTwo_id :
    (Hom.id : Hom (AlgHom.id R A) L L).pullbackTwo = LinearMap.id := by
  apply LinearMap.ext
  intro ω
  exact AlternatingMap.ext fun _ ↦ by rfl

/-- Pullback of a one-cochain along `g ∘ f` first pulls it back along `g`, then along `f`. -/
lemma pullbackOne_comp (f : Hom (AlgHom.id R A) L M) (g : Hom (AlgHom.id R A) M N) :
    LinearMap.lcomp A A (show Hom (AlgHom.id R A) L N from f.comp g).toLinearMap' =
      (LinearMap.lcomp A A f.toLinearMap').comp (LinearMap.lcomp A A g.toLinearMap') := by
  apply LinearMap.ext
  intro α
  exact LinearMap.ext fun _ ↦ by rfl

/-- Pullback of a two-cochain along `g ∘ f` first pulls it back along `g`, then along `f`. -/
lemma pullbackTwo_comp (f : Hom (AlgHom.id R A) L M) (g : Hom (AlgHom.id R A) M N) :
    (show Hom (AlgHom.id R A) L N from f.comp g).pullbackTwo =
      f.pullbackTwo.comp g.pullbackTwo := by
  apply LinearMap.ext
  intro ω
  exact AlternatingMap.ext fun _ ↦ by rfl

/-- Pulling back the wedge of two one-cochains gives the wedge of their pullbacks. -/
lemma pullbackTwo_wedge₁₁ (f : Hom (AlgHom.id R A) L M) (α β : OneCochain A M) :
    f.pullbackTwo (wedge₁₁ α β) =
      wedge₁₁ (LinearMap.lcomp A A f.toLinearMap' α) (LinearMap.lcomp A A f.toLinearMap' β) := by
  apply twoCochain_ext
  intro x y
  simp only [pullbackTwo_apply, lcomp_eval, wedge₁₁_apply]

section Differential

variable [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [LieRinehartRing A M] [LieRinehartAlgebra R A M]

/-- Pullback commutes with the degree-zero coboundary because `f` preserves the anchor. -/
lemma pullbackOne_d₀₁ (f : Hom (AlgHom.id R A) L M) (a : A) :
    LinearMap.lcomp A A f.toLinearMap' (d₀₁ R a) = d₀₁ R a := by
  apply LinearMap.ext
  intro x
  simp only [lcomp_eval, d₀₁_apply]
  exact (f.apply_lie a x).symm

/-- Pullback commutes with the degree-one coboundary because `f` preserves both the
anchor action and the Lie bracket. -/
lemma pullbackTwo_d₁₂ (f : Hom (AlgHom.id R A) L M) (α : OneCochain A M) :
    f.pullbackTwo (d₁₂ R α) = d₁₂ R (LinearMap.lcomp A A f.toLinearMap' α) := by
  apply twoCochain_ext
  intro x y
  simp only [pullbackTwo_apply, d₁₂_apply, lcomp_eval]
  have anchor_x : ⁅x, α (f y)⁆ = ⁅f x, α (f y)⁆ := f.apply_lie _ _
  have anchor_y : ⁅y, α (f x)⁆ = ⁅f y, α (f x)⁆ := f.apply_lie _ _
  rw [← anchor_x, ← anchor_y]
  exact congrArg (fun z ↦ ⁅x, α (f y)⁆ - ⁅y, α (f x)⁆ - α z) (f.toLieHom.map_lie x y).symm

end Differential

end LieRinehartAlgebra.Hom
