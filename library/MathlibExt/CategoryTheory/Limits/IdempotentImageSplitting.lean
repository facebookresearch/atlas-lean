/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# The actual image splitting of an idempotent

Native image inclusion and factorization maps split an idempotent in an
abelian category. An already-proved differential-stability equation transfers
to that image inclusion, giving the termwise stable-retract complex input.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native image projection followed by inclusion is the original endomorphism. -/
lemma image_projection_inclusion {X : C} (p : X ⟶ X) :
    factorThruImage p ≫ image.ι p = p := image.fac p

/-- Idempotence gives the genuine inclusion/projection retraction on its image. -/
lemma image_inclusion_projection {X : C} (p : X ⟶ X) (hp : p ≫ p = p) :
    image.ι p ≫ factorThruImage p = 𝟙 (image p) := by
  apply (cancel_mono (image.ι p)).mp
  simp only [Category.assoc, image.fac, Category.id_comp]
  apply (cancel_epi (factorThruImage p)).mp
  simpa only [← Category.assoc, image.fac] using hp

/-- The actual image inclusion inherits a proved projector stability equation. -/
lemma image_inclusion_stable {X Y : C} (p : X ⟶ X) (q : Y ⟶ Y)
    (d : X ⟶ Y) (h : p ≫ d ≫ q = p ≫ d) :
    image.ι p ≫ d ≫ q = image.ι p ≫ d := by
  apply (cancel_epi (factorThruImage p)).mp
  simpa only [← Category.assoc, image.fac] using h

/-- The native image retraction gives the stable termwise-retract condition. -/
lemma image_retraction_stable {X Y : C} (p : X ⟶ X) (q : Y ⟶ Y)
    (d : X ⟶ Y) (h : p ≫ d ≫ q = p ≫ d) :
    image.ι p ≫ d ≫ factorThruImage q ≫ image.ι q = image.ι p ≫ d := by
  simpa only [Category.assoc, image.fac] using image_inclusion_stable p q d h

end CategoryTheory.Limits
