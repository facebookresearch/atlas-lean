/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Fibrancy under object isomorphisms

Let C have a terminal object and a specified class of fibrations that is stable under
precomposition with isomorphisms. An object X is fibrant when its map X → terminal C is a
fibration.

For an isomorphism e : X ≅ Y, the terminal map of Y is e.inv followed by the terminal map of X,
and symmetrically. Therefore X is fibrant if and only if Y is fibrant, and fibrancy can be
transported in either direction. These transfers require a terminal object and
`(fibrations C).RespectsLeft (isomorphisms C)` for the specified fibration class. The case of
fibrations respecting isomorphisms, `(fibrations C).RespectsIso`, is a special case; the
declaration names keep the `respectsIso` suffix for compatibility.
-/

@[expose] public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty

variable {C : Type*} [Category* C]

section

variable [CategoryWithFibrations C] [HasTerminal C]

/-- Fibrancy equivalence along an object isomorphism.

In a category with terminal object and fibrations stable under precomposition with
isomorphisms, an isomorphism e : X ≅ Y gives IsFibrant X ↔ IsFibrant Y. The terminal map of
each object is the inverse or forward isomorphism followed by the terminal map of the other.
Fibrations respecting isomorphisms are a special case. -/
theorem isFibrant_iff_of_iso_of_respectsIso [(fibrations C).RespectsLeft (isomorphisms C)]
    {X Y : C} (e : X ≅ Y) : IsFibrant X ↔ IsFibrant Y := by
  simp only [fibration_iff]
  constructor
  · intro h
    have hY : terminal.from Y = e.inv ≫ terminal.from X := terminal.hom_ext _ _
    rw [hY]
    exact RespectsLeft.precomp e.inv (isomorphisms.infer_property _) _ h
  · intro h
    have hX : terminal.from X = e.hom ≫ terminal.from Y := terminal.hom_ext _ _
    rw [hX]
    exact RespectsLeft.precomp e.hom (isomorphisms.infer_property _) _ h

/-- Transport of fibrancy along an isomorphism.

If fibrations are stable under precomposition with isomorphisms and C has a terminal object,
an isomorphism X ≅ Y and fibrancy of X imply fibrancy of Y. Fibrations respecting isomorphisms
are a special case. -/
theorem IsFibrant.of_iso_of_respectsIso [(fibrations C).RespectsLeft (isomorphisms C)]
    {X Y : C} (h : IsFibrant X) (e : X ≅ Y) : IsFibrant Y :=
  (isFibrant_iff_of_iso_of_respectsIso e).mp h

end

end HomotopicalAlgebra
