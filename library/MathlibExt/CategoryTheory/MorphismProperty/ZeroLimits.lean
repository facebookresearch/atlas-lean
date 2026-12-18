/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Zero morphisms through limiting and colimiting diagrams

In a category with zero morphisms, a map between two limiting cones is zero
when every component of the inducing natural transformation is zero. The
dual statement holds for colimiting cocones. The proof uses the actual cone
or cocone equation and joint detection by its projections or inclusions.

The indexing category has independent object and morphism universes. No
additivity, exactness, global existence of limits, or nonempty index is
assumed. Finite products and coproducts are specializations of these two
native stability conditions.

Source: derived here.
-/

@[expose] public section

open CategoryTheory.Limits

universe uC vC uJ vJ

namespace CategoryTheory.MorphismProperty

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]

/-- **Zero maps are stable under limits of any shape.** For a zero natural
transformation \(f:X\Rightarrow Y\), the actual comparison
\(\phi:\lim X\to\lim Y\) satisfying
\(\phi\pi_{Y,j}=\pi_{X,j}f_j\) is zero.

**Hypotheses.** \(C\) has zero morphisms, \(J\) is an arbitrary category, and
the two displayed cones are limiting. No global limit-existence hypothesis
or preservation condition is inserted.

Source: derived here. -/
theorem eq_zero_isStableUnderLimitsOfShape (J : Type uJ) [Category.{vJ} J] :
    (fun {X Y : C} (f : X ⟶ Y) => f = 0).IsStableUnderLimitsOfShape J := by
  constructor
  intro X Y cX cY hX hY α hα φ hφ
  change φ = 0
  apply hY.hom_ext
  intro j
  rw [hφ j]
  have hj : α.app j = 0 := hα j
  rw [hj, comp_zero, zero_comp]

/-- **Zero maps are stable under colimits of any shape.** If the inducing
transformation is zero, the actual cocone comparison
\(\phi:\operatorname{colim}X\to\operatorname{colim}Y\) with
\(\iota_{X,j}\phi=f_j\iota_{Y,j}\) is zero.

**Hypotheses.** \(C\) has zero morphisms and the two cocones are colimiting.
The object and morphism universes of \(J\) are independent; an empty shape
is included.

Source: derived here. -/
theorem eq_zero_isStableUnderColimitsOfShape (J : Type uJ) [Category.{vJ} J] :
    (fun {X Y : C} (f : X ⟶ Y) => f = 0).IsStableUnderColimitsOfShape J := by
  constructor
  intro X Y cX cY hX hY α hα φ hφ
  change φ = 0
  apply hX.hom_ext
  intro j
  rw [hφ j]
  have hj : α.app j = 0 := hα j
  rw [hj, zero_comp, comp_zero]

/-- **Finite product stability of zero maps.** The zero property satisfies
the native finite-product stability condition, including the empty product.

**Hypotheses.** Only zero morphisms in \(C\) are required; this assertion
uses actual given finite limiting cones.

Source: derived here. -/
instance eq_zero_isStableUnderFiniteProducts :
    (fun {X Y : C} (f : X ⟶ Y) => f = 0).IsStableUnderFiniteProducts := by
  constructor
  intro J _
  exact eq_zero_isStableUnderLimitsOfShape (C := C) (Discrete J)

/-- **Finite coproduct stability of zero maps.** The dual native finite
stability condition holds without an additive or abelian assumption.

**Hypotheses.** \(C\) has zero morphisms. The empty finite coproduct remains
part of the statement.

Source: derived here. -/
instance eq_zero_isStableUnderFiniteCoproducts :
    (fun {X Y : C} (f : X ⟶ Y) => f = 0).IsStableUnderFiniteCoproducts := by
  constructor
  intro J _
  exact eq_zero_isStableUnderColimitsOfShape (C := C) (Discrete J)

end CategoryTheory.MorphismProperty
