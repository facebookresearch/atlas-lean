/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Groupoid
public import MathlibExt.CategoryTheory.FiberedCategory.TwoYoneda

/-!
# The 2-Yoneda lemma for fibered categories

The Stacks Project (Tags 0GWI and 004B) and A. Vistoli, *Grothendieck topologies, fibered
categories and descent theory*, §3.6.2 (not read; unverified), state that for a fibered category
`p : 𝒳 ⥤ 𝒮` and an object `U` of `𝒮`, evaluation at the identity of `U` is an equivalence from
the cartesian functors over `𝒮` out of the slice category of arrows into `U` to the fiber of `p`
over `U`, and that when `p` is fibered in groupoids every functor over `𝒮` out of that slice
category is cartesian.

This module states these claims as a wanted theorem; its building blocks are in
`MathlibExt.CategoryTheory.FiberedCategory.TwoYoneda`.

## Implementation notes

The page's prerequisites, the characterization of categories fibered in groupoids
(`WantedExt.AlgebraicGeometry.FiberedInGroupoids.characterization`, a theorem) and the Yoneda
lemma (`CategoryTheory.coyonedaLemma`, Mathlib's Yoneda isomorphism), are not used by this
statement; they would enter a proof, which it does not have yet.

## References

* [The Stacks project authors, *The Stacks Project* (commit a04446e57ec1, Tag 0GWI)
  (not read; unverified)][stacks-project]
* [The Stacks project authors, *The Stacks Project* (commit a04446e57ec1, Tag 004B)
  (not read; unverified)][stacks-project]
* A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental
  Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005 (§3.6.2, pp. 64–66)
  (not read; unverified)
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.TwoYonedaFibered

open CategoryTheory CategoryTheory.Functor MathlibExt.CategoryTheory.TwoYoneda

universe v₁ u₁ v₂ u₂

/-- **The 2-Yoneda lemma for fibered categories.** The Stacks Project (Tags 0GWI and 004B) and
A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, §3.6.2
(not read; unverified), state that, for a functor `p : 𝒳 ⥤ 𝒮` and an object `U` of `𝒮`:

1. if `p` is fibered, evaluation at the identity of `U`, from the category of cartesian functors
   over `𝒮` from the slice category of arrows into `U` to `𝒳`, to the fiber of `p` over `U`, is
   an equivalence of categories;
2. if `p` is fibered in groupoids, every functor over `𝒮` from that slice category to `𝒳` is
   cartesian, and evaluation at the identity of `U`, from the category of all these functors to
   the fiber of `p` over `U`, is an equivalence of groupoids, with a quasi-inverse that sends
   each object `x` of the fiber to a functor sending each arrow `f : V ⟶ U` to a pullback of `x`
   along `f`.

In this statement the slice category of arrows into `U` is `slice U`, a category over `𝒮`
through `Over.forget U`, and the identity of `U` is its object `idObj U`. Functors over `𝒮` are
Mathlib's based functors `slice U ⥤ᵇ BasedCategory.ofFunctor p`, whose morphisms are the natural
transformations with components over identities. A based functor is cartesian
(`IsCartesianFunctor`) when it sends cartesian arrows to cartesian arrows, and the cartesian ones
form the full subcategory `CartesianFunctor`; cartesian arrows are Mathlib's `IsCartesian`, which
in a fibered category agree with the strongly cartesian ones
(`Functor.IsFibered.isStronglyCartesian_of_isCartesian`). Evaluation at `idObj U` is
`evalId p U` on all based functors and `cartesianEvalId p U` on the cartesian ones; both land in
`p.Fiber U`. That
`p` is fibered in groupoids is written as `p` being fibered with every fiber a groupoid, condition
3 of `WantedExt.AlgebraicGeometry.FiberedInGroupoids.characterization`, and an equivalence of
groupoids as an equivalence whose source is a groupoid, the fibers being groupoids by
hypothesis. A quasi-inverse is a functor `Ψ` with `Ψ ⋙ evalId p U ≅ 𝟭` and
`evalId p U ⋙ Ψ ≅ 𝟭`, and a pullback of `x` along `f` is the source of a cartesian arrow over
`f` with target `x`.

Source: [The Stacks project authors, *The Stacks Project* (commit a04446e57ec1, Tag 0GWI)
(not read; unverified)][stacks-project].

Source: [The Stacks project authors, *The Stacks Project* (commit a04446e57ec1, Tag 004B)
(not read; unverified)][stacks-project].

Source: A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in
*Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005 (§3.6.2, pp. 64–66)
(not read; unverified). -/
theorem_wanted two_yoneda {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    (p : 𝒳 ⥤ 𝒮) (U : 𝒮) :
    (p.IsFibered → (cartesianEvalId p U).IsEquivalence) ∧
    (p.IsFibered → (∀ V : 𝒮, IsGroupoid (p.Fiber V)) →
      (∀ G : slice U ⥤ᵇ BasedCategory.ofFunctor p, IsCartesianFunctor G) ∧
      IsGroupoid (slice U ⥤ᵇ BasedCategory.ofFunctor p) ∧
      (evalId p U).IsEquivalence ∧
      ∃ Ψ : p.Fiber U ⥤ (slice U ⥤ᵇ BasedCategory.ofFunctor p),
        Nonempty (Ψ ⋙ evalId p U ≅ 𝟭 (p.Fiber U)) ∧
        Nonempty (evalId p U ⋙ Ψ ≅ 𝟭 (slice U ⥤ᵇ BasedCategory.ofFunctor p)) ∧
        ∀ (x : p.Fiber U) (V : 𝒮) (f : V ⟶ U),
          ∃ φ : (Ψ.obj x).obj (Over.mk f) ⟶ x.1, p.IsCartesian f φ)

end WantedExt.AlgebraicGeometry.TwoYonedaFibered
