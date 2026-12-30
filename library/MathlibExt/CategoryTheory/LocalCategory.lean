/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Yoneda

/-!
# Local categories

A local category is a category with finite limits whose global-sections functor to types has a
right adjoint. Frey uses such categories to characterize categories of partitioned assemblies, and
names arrows dense or closed and objects separated, generic or discrete in terms of that
adjunction. This file also defines weakly locally cartesian closed categories in the sense
of Carboni and Rosolini, the other notion that characterization uses.

## Main definitions

* `CategoryTheory.LocalCategory.globalSections`: the functor `C(1, -)` to types.
* `CategoryTheory.LocalCategory.IsLocal`: the global-sections functor has a right adjoint.
* `CategoryTheory.LocalCategory.IsWellPointedLocal`: local, with a faithful global-sections
  functor.
* `CategoryTheory.LocalCategory.nabla`, `unit`: the right adjoint `∇` and the unit `η`.
* `CategoryTheory.LocalCategory.IsDense`, `IsClosed`: dense and closed arrows.
* `CategoryTheory.LocalCategory.IsSeparated`, `IsGeneric`, `IsDiscrete`: separated, generic and
  discrete objects.
* `CategoryTheory.LocalCategory.IsWeaklyLocallyCartesianClosed`: weak local cartesian closure.

## References

* J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
  Algebra 223(5) (2019) 2000–2014 (not read; unverified); read in arXiv:1404.6997v2, whose
  numbering and pages are cited.
* A. Carboni and G. Rosolini, *Locally cartesian closed exact completions*, J. Pure Appl.
  Algebra 154 (2000) (not read; unverified).
-/

public section

namespace CategoryTheory.LocalCategory

open Limits

universe v u

variable (C : Type u) [Category.{v} C]

/-- **Global-sections functor.** For a category `C` with a terminal object `1` (the chosen
terminal object `⊤_ C`), the global-sections functor `Γ = C(1, -)` sends an object `X` to the type
of arrows `1 ⟶ X`, and an arrow to postcomposition with it.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.2, p. 8. -/
noncomputable abbrev globalSections [HasTerminal C] : C ⥤ Type v :=
  coyoneda.obj (Opposite.op (⊤_ C))

/-- **Local category (Frey).** A category `C` with finite limits, whose arrows between two objects
form a type in `Type v`, is a local category when its global-sections functor `Γ = C(1, -)` to
`Type v`, with `1` the chosen terminal object of `C`, has a right adjoint.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.2, p. 8. -/
abbrev IsLocal [HasFiniteLimits C] : Prop :=
  (globalSections C).IsLeftAdjoint

/-- **Well-pointed local category (Frey).** A category `C` with finite limits is a well-pointed
local category when it is a local category and its global-sections functor `Γ = C(1, -)`, with
`1` the chosen terminal object of `C`, is faithful.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.2, p. 8. -/
def IsWellPointedLocal [HasFiniteLimits C] : Prop :=
  IsLocal C ∧ (globalSections C).Faithful

/-- **Unfolding `IsWellPointedLocal`.** A category with finite limits is a well-pointed local
category exactly when it is a local category and its global-sections functor is faithful.

Source: derived here. -/
theorem isWellPointedLocal_iff [HasFiniteLimits C] :
    IsWellPointedLocal C ↔ IsLocal C ∧ (globalSections C).Faithful :=
  Iff.rfl

variable {C}

/-- **The right adjoint `∇` of a local category.** For a local category `C`, the right adjoint
`∇ : Type v ⥤ C` of the global-sections functor, as chosen by `Functor.rightAdjoint`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.2, p. 8. -/
noncomputable abbrev nabla [HasFiniteLimits C] [IsLocal C] : Type v ⥤ C :=
  (globalSections C).rightAdjoint

/-- **The unit of a local category.** For a local category `C` and an object `X`, the component
`η_X : X ⟶ ∇ Γ X` of the unit of the adjunction between the global-sections functor `Γ` and its
right adjoint `∇`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.3, p. 9. -/
noncomputable abbrev unit [HasFiniteLimits C] [IsLocal C] (X : C) :
    X ⟶ nabla.obj ((globalSections C).obj X) :=
  (Adjunction.ofIsLeftAdjoint (globalSections C)).unit.app X

/-- **Dense arrow (Frey).** An arrow `f : B ⟶ A` of a category with a terminal object is dense
when its image `Γ f : Γ B → Γ A` under the global-sections functor is a bijection. The source
defines this for arrows of a local category.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.3, p. 9. -/
def IsDense [HasTerminal C] {B A : C} (f : B ⟶ A) : Prop :=
  Function.Bijective ((globalSections C).map f)

/-- **Unfolding `IsDense`.** An arrow `f` of a category with a terminal object is dense exactly
when its image `Γ f` under the global-sections functor `Γ` is a bijection.

Source: derived here. -/
theorem isDense_iff [HasTerminal C] {B A : C} (f : B ⟶ A) :
    IsDense f ↔ Function.Bijective ((globalSections C).map f) :=
  Iff.rfl

/-- **Closed arrow (Frey).** An arrow `f : B ⟶ A` of a local category is closed when the square
with sides `f`, `η_B : B ⟶ ∇ Γ B`, `η_A : A ⟶ ∇ Γ A` and `∇ Γ f : ∇ Γ B ⟶ ∇ Γ A` is a pullback
square. Here `Γ` is the global-sections functor, `∇` its right adjoint and `η` the unit of the
adjunction between them.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.3, p. 9. -/
def IsClosed [HasFiniteLimits C] [IsLocal C] {B A : C} (f : B ⟶ A) : Prop :=
  IsPullback f (unit B) (unit A) (nabla.map ((globalSections C).map f))

/-- **Unfolding `IsClosed`.** An arrow `f : B ⟶ A` of a local category is closed exactly when the
square with sides `f`, `η_B`, `η_A` and `∇ Γ f` is a pullback square, where `Γ` is the
global-sections functor, `∇` its right adjoint and `η` the unit of the adjunction between them.

Source: derived here. -/
theorem isClosed_iff [HasFiniteLimits C] [IsLocal C] {B A : C} (f : B ⟶ A) :
    IsClosed f ↔ IsPullback f (unit B) (unit A) (nabla.map ((globalSections C).map f)) :=
  Iff.rfl

/-- **Separated object (Frey).** An object `G` of a local category is separated when the unit
`η_G : G ⟶ ∇ Γ G` of the adjunction between the global-sections functor `Γ` and its right
adjoint `∇` is a monomorphism.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.3, p. 9. -/
def IsSeparated [HasFiniteLimits C] [IsLocal C] (G : C) : Prop :=
  Mono (unit G)

/-- **Unfolding `IsSeparated`.** An object `G` of a local category is separated exactly when the
unit `η_G : G ⟶ ∇ Γ G` of the adjunction between the global-sections functor `Γ` and its right
adjoint `∇` is a monomorphism.

Source: derived here. -/
theorem isSeparated_iff [HasFiniteLimits C] [IsLocal C] (G : C) :
    IsSeparated G ↔ Mono (unit G) :=
  Iff.rfl

/-- **Generic object (Frey).** An object `G` of a local category is generic when every object
`X` has a closed arrow `X ⟶ G`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.3, p. 9. -/
def IsGeneric [HasFiniteLimits C] [IsLocal C] (G : C) : Prop :=
  ∀ X : C, ∃ f : X ⟶ G, IsClosed f

/-- **Unfolding `IsGeneric`.** An object `G` of a local category is generic exactly when every
object has a closed arrow to `G`.

Source: derived here. -/
theorem isGeneric_iff [HasFiniteLimits C] [IsLocal C] (G : C) :
    IsGeneric G ↔ ∀ X : C, ∃ f : X ⟶ G, IsClosed f :=
  Iff.rfl

/-- **Discrete object (Frey).** An object `G` of a local category is discrete when for all arrows
`e : D ⟶ X` and `f : D ⟶ G` such that `e` is closed and `Γ e` is surjective, there is exactly
one arrow `g : X ⟶ G` with `e ≫ g = f`. Here `Γ` is the global-sections functor.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 3.3, p. 9. -/
def IsDiscrete [HasFiniteLimits C] [IsLocal C] (G : C) : Prop :=
  ∀ ⦃D X : C⦄ (e : D ⟶ X) (f : D ⟶ G), IsClosed e →
    Function.Surjective ((globalSections C).map e) → ∃! g : X ⟶ G, e ≫ g = f

/-- **Unfolding `IsDiscrete`.** An object `G` of a local category is discrete exactly when,
whenever `e : D ⟶ X` is a closed arrow whose image `Γ e` is surjective and `f : D ⟶ G` is any
arrow, exactly one arrow `g : X ⟶ G` satisfies `e ≫ g = f`. Here `Γ` is the global-sections
functor.

Source: derived here. -/
theorem isDiscrete_iff [HasFiniteLimits C] [IsLocal C] (G : C) :
    IsDiscrete G ↔ ∀ ⦃D X : C⦄ (e : D ⟶ X) (f : D ⟶ G), IsClosed e →
      Function.Surjective ((globalSections C).map e) → ∃! g : X ⟶ G, e ≫ g = f :=
  Iff.rfl

variable (C)

/-- **Weakly locally cartesian closed category (Carboni and Rosolini).** A category `C` with
finite limits is weakly locally cartesian closed when, for every arrow `u : J ⟶ I` and every
arrow `b : B ⟶ J`, the presheaf on `C / I` sending `X` to the arrows over `J` from the pullback
`u^* X` to `b` is weakly representable: some object `P` of `C / I` has a natural transformation
from the presheaf represented by `P` to it whose components are all surjective.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, before Proposition 3.7,
p. 10, recalling A. Carboni and G. Rosolini, *Locally cartesian closed exact completions*, J. Pure
Appl. Algebra 154 (2000), Remark 3.2 (not read; unverified). -/
def IsWeaklyLocallyCartesianClosed [HasFiniteLimits C] : Prop :=
  ∀ ⦃B J I : C⦄ (b : B ⟶ J) (u : J ⟶ I),
    ∃ (P : Over I) (α : yoneda.obj P ⟶ (Over.pullback u).op ⋙ yoneda.obj (Over.mk b)),
      ∀ X, Function.Surjective (α.app X)

/-- **Unfolding `IsWeaklyLocallyCartesianClosed`.** A category with finite limits is weakly
locally cartesian closed exactly when, for every arrow `u : J ⟶ I` and every arrow `b : B ⟶ J`,
some object `P` of `C / I` has a natural transformation from the presheaf it represents to the
presheaf sending `X` to the arrows over `J` from `u^* X`, the pullback of `X` along `u`, to `b`,
with surjective components.

Source: derived here. -/
theorem isWeaklyLocallyCartesianClosed_iff [HasFiniteLimits C] :
    IsWeaklyLocallyCartesianClosed C ↔ ∀ ⦃B J I : C⦄ (b : B ⟶ J) (u : J ⟶ I),
      ∃ (P : Over I) (α : yoneda.obj P ⟶ (Over.pullback u).op ⋙ yoneda.obj (Over.mk b)),
        ∀ X, Function.Surjective (α.app X) :=
  Iff.rfl

end CategoryTheory.LocalCategory
