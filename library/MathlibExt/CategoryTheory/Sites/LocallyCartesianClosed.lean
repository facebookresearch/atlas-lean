/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Closed.Ideal
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Sheafification
public import MathlibExt.CategoryTheory.Comma.Over.Reflective
public import MathlibExt.CategoryTheory.LocallyCartesianClosed.Presheaf

/-!
# Local Cartesian closure of sheaf categories

A sheaf slice is reflective in its presheaf slice. Under `HasSheafify J A`, sheafification is
a reflector preserving finite limits; so is the induced slice reflector, and closure of the
required presheaf slice transfers to the sheaf slice. This argument uses an arbitrary site and
target category.

For `Type w`-valued sheaves, essential smallness of the indexing category in `w` supplies the
presheaf slice closure. Sheafification is a separate hypothesis: for example, Mathlib's
`Mathlib.CategoryTheory.Sites.LeftExact` provides `HasSheafify J (Type (max u v))`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Sheaf

universe w v vA u uA

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

section ArbitraryTarget

variable {A : Type uA} [Category.{vA} A] [HasSheafify J A]

/-- Assume `HasSheafify J A`, so that sheafification preserves finite limits. For
`B : Sheaf J A` and supplied Cartesian structures on `Over B` and `Over B.obj`,
a monoidal closed structure on `Over B.obj` induces one on `Over B`. No
subcanonicity or smallness of the site is required. -/
@[instance_reducible]
noncomputable def overMonoidalClosedOfPresheaf (B : Sheaf J A)
    [CartesianMonoidalCategory (Over B)] [CartesianMonoidalCategory (Over B.obj)]
    [MonoidalClosed (Over B.obj)] : MonoidalClosed (Over B) := by
  let i : Over B ⥤ Over B.obj := Over.post (sheafToPresheaf J A)
  letI : Reflective i := Over.reflectivePost (sheafToPresheaf J A) B
  letI : Limits.PreservesFiniteLimits (reflector i) :=
    Over.preservesFiniteLimitsReflectorPost (sheafToPresheaf J A) B
  exact cartesianClosedOfReflective i

end ArbitraryTarget

variable [EssentiallySmall.{w} C] [HasSheafify J (Type w)]

/-- If the site category is essentially small in `w` and
`HasSheafify J (Type w)` holds, every slice of `Type w`-valued `J`-sheaves is
Cartesian closed on any supplied Cartesian structure of that slice. -/
@[instance_reducible]
noncomputable def overMonoidalClosed (B : Sheaf J (Type w))
    [CartesianMonoidalCategory (Over B)] : MonoidalClosed (Over B) := by
  letI : CartesianMonoidalCategory (Over B.obj) := Over.cartesianMonoidalCategory B.obj
  letI : MonoidalClosed (Over B.obj) := Presheaf.overMonoidalClosed B.obj
  exact overMonoidalClosedOfPresheaf J B

/-- On a site essentially small in `w` with `HasSheafify J (Type w)`, every map
of `Type w`-valued sheaves admits a dependent product for the caller's chosen
pullback functor. The construction uses the library's Cartesian structure on
the target slice. -/
@[instance_reducible]
noncomputable def exponentiableMorphism {A B : Sheaf J (Type w)} (f : A ⟶ B)
    [ChosenPullbacksAlong f] : ExponentiableMorphism f := by
  letI : CartesianMonoidalCategory (Over B) := Over.cartesianMonoidalCategory B
  letI : MonoidalClosed (Over B) := overMonoidalClosed J B
  letI : ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f)) :=
    ChosenPullbacksAlong.ofHasPullbacksAlong _
  exact ExponentiableMorphism.ofClosedOver f

end CategoryTheory.Sheaf
