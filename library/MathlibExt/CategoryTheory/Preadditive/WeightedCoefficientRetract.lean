/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Original coefficient maps under a natural functor retract

Let $F$ be an actual natural retract of $G$, with components $s_X:F(X)\to G(X)$,
$t_X:G(X)\to F(X)$ satisfying $t_X\circ s_X=1$. Every original mapped arrow is
$F(f)=t_Y\circ G(f)\circ s_X$. This earns preservation of zero morphisms and additivity from $G$.
Native arrow functoriality then lets monomorphisms, epimorphisms and isomorphisms descend
from $G(f)$ to $F(f)$, without a faithfulness or exactness premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {F G : C ⥤ D} (r : Retract F G)

/-- **An actual natural retract determines each original coefficient map.**
For functors $F,G:C\to D$ and a given natural retract with $t_X\circ s_X=1_{F(X)}$,
the original arrow $f:X\to Y$ satisfies $F(f)=t_Y\circ G(f)\circ s_X$. The formula is earned
from naturality and the literal retraction equation, with no supplied comparison square.

Source: derived here.
-/
theorem coefficientRetract_map {X Y : C} (f : X ⟶ Y) :
    F.map f = r.i.app X ≫ G.map f ≫ r.r.app Y := by
  calc
    F.map f = F.map f ≫ (r.i.app Y ≫ r.r.app Y) := by
      rw [Retract.retract_app, Category.comp_id]
    _ = (F.map f ≫ r.i.app Y) ≫ r.r.app Y := (Category.assoc _ _ _).symm
    _ = (r.i.app X ≫ G.map f) ≫ r.r.app Y := by rw [r.i.naturality f]
    _ = r.i.app X ≫ G.map f ≫ r.r.app Y := Category.assoc _ _ _

/-- **An actual coefficient retract inherits preservation of zero morphisms.**
For categories with zero morphisms and a natural retract $F\triangleleft G$, if $G$
preserves zero morphisms, then $F$ does too. The original formula $F(0)=t_Y\circ G(0)\circ s_X$
earns this property; it is not assumed separately for the smaller coefficient functor.

Source: derived here.
-/
theorem coefficientRetract_preservesZero
    [HasZeroMorphisms C] [HasZeroMorphisms D] [G.PreservesZeroMorphisms] :
    F.PreservesZeroMorphisms where
  map_zero X Y := by
    rw [coefficientRetract_map r (0 : X ⟶ Y), G.map_zero]
    simp

/-- **An actual coefficient retract inherits additivity.**
For preadditive categories $C,D$ and a natural retract $F\triangleleft G$, additivity
of $G$ implies additivity of $F$. The native bilinear composition of $t_Y\circ G(f)\circ s_X$ proves
the original addition law on each Hom group, without exactness or a new functor choice.

Source: derived here.
-/
theorem coefficientRetract_additive [Preadditive C] [Preadditive D] [G.Additive] :
    F.Additive where
  map_add {X Y f g} := by
    rw [coefficientRetract_map r (f + g), G.map_add, Preadditive.add_comp,
      Preadditive.comp_add, ← coefficientRetract_map r f, ← coefficientRetract_map r g]

/-- **A larger coefficient image detects isomorphisms for its actual natural retract.**
For a natural retract $F\triangleleft G$ and an original arrow $f:X\to Y$, if
$G(f)$ is an isomorphism, then $F(f)$ is an isomorphism. The native map-arrow functor and
evaluation produce the actual arrow retract used by the native isomorphism property.

Source: derived here.
-/
theorem coefficientRetract_isIso {X Y : C} (f : X ⟶ Y) [IsIso (G.map f)] :
    IsIso (F.map f) :=
  MorphismProperty.of_retract (P := MorphismProperty.isomorphisms D)
    ((r.map (Functor.mapArrowFunctor C D)).app (Arrow.mk f)) (by infer_instance)

/-- **A larger coefficient image detects monomorphisms for its actual natural retract.**
For a natural retract $F\triangleleft G$ and an original arrow $f:X\to Y$, if
$G(f)$ is a monomorphism, then $F(f)$ is a monomorphism. This follows from the canonical
native arrow retract, and requires no preservation of all kernels by either functor.

Source: derived here.
-/
theorem coefficientRetract_mono {X Y : C} (f : X ⟶ Y) [Mono (G.map f)] :
    Mono (F.map f) :=
  MorphismProperty.of_retract (P := MorphismProperty.monomorphisms D)
    ((r.map (Functor.mapArrowFunctor C D)).app (Arrow.mk f)) (by infer_instance)

/-- **A larger coefficient image detects epimorphisms for its actual natural retract.**
For a natural retract $F\triangleleft G$ and an original arrow $f:X\to Y$, if
$G(f)$ is an epimorphism, then $F(f)$ is an epimorphism. The argument uses the canonical
native arrow retract rather than a cokernel exactness premise.

Source: derived here.
-/
theorem coefficientRetract_epi {X Y : C} (f : X ⟶ Y) [Epi (G.map f)] :
    Epi (F.map f) :=
  MorphismProperty.of_retract (P := MorphismProperty.epimorphisms D)
    ((r.map (Functor.mapArrowFunctor C D)).app (Arrow.mk f)) (by infer_instance)

end CategoryTheory.Limits.WeightedKernel
