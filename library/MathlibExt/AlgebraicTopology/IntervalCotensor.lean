/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Closed.PointwiseRing
public import MathlibExt.AlgebraicTopology.IntervalCylinderCorner

/-!
# Extending families of simplicial paths

Suppose a family of simplicial paths on `A` agrees at both ends with the restrictions
of two maps on `B` along `i : A ⟶ B`. Given an extension of the glued map to the cylinder
on `B`, currying it extends the family along `i` with the two prescribed endpoints.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

namespace SSet.IntervalCylinder

variable {A B X : SSet.{u}}

/-- Suppose the uncurried family `a` agrees on both ends with the restrictions of `g` along
`i`. If `l` extends the glued map to the full cylinder, currying `l` extends `a` along `i`
and has the two prescribed evaluations `g`. -/
public lemma curry_extension (i : A ⟶ B) (a : A ⟶ (ihom Δ[1]).obj X)
    (g : Fin 2 → (B ⟶ X)) (w : ∀ b, face b A ≫ uncurry a = i ≫ g b)
    (l : Δ[1] ⊗ B ⟶ X) (hl : (corner i).ι ≫ l = glue i (uncurry a) g w) :
    i ≫ curry l = a ∧ ∀ b, curry l ≫ evalAt (vertex b) X = g b := by
  constructor
  · rw [← curry_natural_left, curry_eq_iff]
    have h := congrArg (fun f ↦ (corner i).inl ≫ f) hl
    rw [← Category.assoc, Functor.PushoutObjObj.inl_ι, inl_glue] at h
    exact h
  · intro b
    rw [comp_evalAt, uncurry_curry]
    change face b B ≫ l = _
    rw [← cap_ι i, Category.assoc, hl, cap_glue]

end SSet.IntervalCylinder
