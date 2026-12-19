/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The actual category of finite-image coefficient functors

The objects are actual functors between two module categories preserving
all cospan limits and span colimits. The native full subcategory keeps every
natural transformation, including noninvertible coefficient maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe uS uR v w
variable (S : Type uS) (R : Type uR) [Ring S] [Ring R]

/-- **Finite-image coefficient objects satisfy structural preservation predicates.**
For rings $S,R$, a functor $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ belongs to this
property when it preserves every cospan limit and span colimit. These are native
diagram-preservation properties, with independent module carrier universes.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.

Source: derived here.
-/
def actualFiniteImageCoefficientProperty :
    ObjectProperty (ModuleCat.{v} S ⥤ ModuleCat.{w} R) :=
  fun F =>
    (∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Z) (g : Y ⟶ Z),
      PreservesLimit (cospan f g) F) ∧
    (∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Y) (g : X ⟶ Z),
      PreservesColimit (span f g) F)

/-- **The coefficient category uses the native full subcategory on actual functors.**
For the rings and carrier worlds above, objects are actual module functors with
the displayed structural preservation properties. Morphisms retain all actual
natural transformations, with no component invertibility assumption.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.

Source: derived here.
-/
abbrev ActualFiniteImageCoefficient :=
  (show ObjectProperty (ModuleCat.{v} S ⥤ ModuleCat.{w} R) from
    actualFiniteImageCoefficientProperty (S := S) (R := R)).FullSubcategory

/-- **The actual coefficient forgetful functor is the native full-subcategory inclusion.**
For fixed $S,R$, this functor retains the original coefficient functor and every
actual natural transformation. It does not select or replace a coefficient model.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.

Source: derived here.
-/
def actualFiniteImageCoefficientForget :
    ActualFiniteImageCoefficient (S := S) (R := R) ⥤
      (ModuleCat.{v} S ⥤ ModuleCat.{w} R) :=
  (actualFiniteImageCoefficientProperty (S := S) (R := R)).ι

/-- **Every coefficient object supplies preservation of each original cospan limit.**
For an actual coefficient object $F$ and $f:X\to Z$, $g:Y\to Z$ in $\mathsf{Mod}_S^v$,
the first structural field supplies the native preservation instance for that
original diagram. No comparison outcome is added to the hypotheses.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.

Source: derived here.
-/
instance actualFiniteImageCoefficient_preservesCospan
    (F : ActualFiniteImageCoefficient (S := S) (R := R))
    {X Y Z : ModuleCat.{v} S} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PreservesLimit (cospan f g) F.obj :=
  F.property.1 f g

/-- **Every coefficient object supplies preservation of each original span colimit.**
For an actual coefficient object $F$ and $f:X\to Y$, $g:X\to Z$ in $\mathsf{Mod}_S^v$,
the second structural field supplies the native preservation instance for the
original span. The original source and target maps are retained.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.

Source: derived here.
-/
instance actualFiniteImageCoefficient_preservesSpan
    (F : ActualFiniteImageCoefficient (S := S) (R := R))
    {X Y Z : ModuleCat.{v} S} (f : X ⟶ Y) (g : X ⟶ Z) :
    PreservesColimit (span f g) F.obj :=
  F.property.2 f g

end ModuleCat
