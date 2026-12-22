/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.SingleObj

/-!
# Connected groupoids and their automorphism groups

The inclusion of the one-object category of the endomorphism group of any object of a
connected groupoid is an equivalence. Fullness and faithfulness come from the identification
of the source homs with the endomorphisms, and connectedness supplies essential surjectivity.

## References

* Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf),
  second-edition author manuscript (November 19, 2026 snapshot), Proposition 1.5.13 and its proof
  (p. 36), using Theorem 1.5.9 and the one-object category in Example 1.1.4(ii).
-/

public section

open CategoryTheory

namespace MathlibExt.CategoryTheory.Groupoid

/-- **Connected groupoids are equivalent to their automorphism groups.** For any object `g`
of a connected groupoid `G` (nonempty and connected by zigzags), the functor induced by the
identity monoid homomorphism on `End g` is an equivalence. It sends the unique object of
`SingleObj (End g)` to `g` and each arrow to its underlying endomorphism. Here `End g` is a
group with product `f * h = f ∘ h` and unit `𝟙 g`, and the composite of `x` followed by `y`
in `SingleObj (End g)` is `y * x`. See Riehl, *Category Theory in Context*, second-edition
author manuscript (November 19, 2026), Proposition 1.5.13 (p. 36). -/
theorem singleObj_end_functor_isEquivalence {G : Type*} [Groupoid G] [IsConnected G] (g : G) :
    (SingleObj.functor (MonoidHom.id (End g))).IsEquivalence where
  faithful := ⟨fun h => End.homEquiv.injective h⟩
  full := ⟨fun f => ⟨End.of f, rfl⟩⟩
  essSurj := ⟨fun x =>
    (nonempty_hom_of_preconnected_groupoid g x).elim fun f =>
      ⟨SingleObj.star (End g), ⟨asIso f⟩⟩⟩

end MathlibExt.CategoryTheory.Groupoid
