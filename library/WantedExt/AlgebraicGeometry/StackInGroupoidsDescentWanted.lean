/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import MathlibExt.CategoryTheory.FiberedCategory.FiberedDescent

/-!
# Descent of objects and morphisms in stacks in groupoids

The Stacks Project (commit a04446e57ec1, Tags 026B, 026E, 02ZI and 02ZJ) (not read; unverified)
states that a category over a site with fibre products is a stack in groupoids, that is, fibered
in groupoids with sheaves of morphisms between pullbacks and effective descent data, exactly when
it is a stack whose fiber categories are groupoids.

The repository page
[Descent of objects and morphisms in stacks in groupoids](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/AlgebraicGeometry/algebraic-stacks/fibered-categories-and-stacks/descent-of-objects-and-morphisms-in-stacks-in-groupoids.md)
states the same and credits A. Vistoli, *Grothendieck topologies, fibered categories and descent
theory*, §4.1.2, Definition 4.6, pp. 75–77 (not read; unverified).

This module states the claim as a wanted theorem; its building blocks are in
`MathlibExt.CategoryTheory.FiberedCategory.FiberedDescent`.

## Implementation notes

The page's prerequisite on stacks in groupoids is linked to
`AlgebraicGeometry.FppfStacks.StackInGroupoids`, a pseudofunctor on schemes that is a stack for
the fppf topology; this statement concerns a category fibered over an arbitrary site, so it does
not use that declaration. The prerequisite on the sheaf of morphisms between two sheaves is
linked to `CategoryTheory.sheafHom`, which concerns two sheaves, while the presheaf here is that
of morphisms between pullbacks of two objects of a fiber (`isomPresheaf`), so the statement does
not use it either. The characterization of categories fibered in groupoids
(`WantedExt.AlgebraicGeometry.FiberedInGroupoids.characterization`, a theorem) is not used by
this statement either; it would enter a proof, which it does not have yet, and the statement
writes fibered in groupoids as its condition 3.

## References

* [The Stacks project authors, *The Stacks Project* (commit a04446e57ec1, Tags 026B, 026E, 02ZI
  and 02ZJ) (not read; unverified)][stacks-project]
* The repository page
  [Descent of objects and morphisms in stacks in groupoids](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/AlgebraicGeometry/algebraic-stacks/fibered-categories-and-stacks/descent-of-objects-and-morphisms-in-stacks-in-groupoids.md),
  which credits A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in
  *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005 (§4.1.2, Definition 4.6,
  pp. 75–77) (not read; unverified)
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.StackInGroupoidsDescent

open CategoryTheory CategoryTheory.Limits MathlibExt.CategoryTheory.FiberedDescent

universe v₁ u₁ v₂ u₂

/-- **Descent of objects and morphisms in stacks in groupoids.** The Stacks Project (commit
a04446e57ec1, Tags 026B, 026E, 02ZI and 02ZJ) (not read; unverified) states that, for a site `𝒞`
with fibre products and a category `p : 𝒳 ⥤ 𝒞` over `𝒞`, the following conditions are
equivalent:

1. `𝒳` is a stack in groupoids over `𝒞`: it is fibered in groupoids; for every object `U` of `𝒞`
   and all objects `x` and `y` of the fiber over `U`, the presheaf
   $\underline{\mathrm{Isom}}_U(x, y)$ on the slice category over `U`, which sends `f : V ⟶ U`
   to the morphisms from `f^* x` to `f^* y` in the fiber over `V`, is a sheaf (descent of
   morphisms); and every descent datum relative to every covering of `𝒞` is effective (descent of
   objects);
2. `𝒳` is a stack over `𝒞`, that is, for every covering `{Uᵢ ⟶ U}` the canonical functor from
   the fiber over `U` to the descent data relative to the covering is an equivalence, and every
   fiber of `p` is a groupoid.

Here a descent datum relative to a covering `{Uᵢ ⟶ U}` consists of objects `xᵢ` of the fibers
over the `Uᵢ` and isomorphisms `φᵢⱼ : pr₀^* xᵢ ⟶ pr₁^* xⱼ` in the fiber over `Uᵢ ×_U Uⱼ` with
`pr₀₂^* φᵢₖ = pr₁₂^* φⱼₖ ∘ pr₀₁^* φᵢⱼ` over `Uᵢ ×_U Uⱼ ×_U Uₖ`.

In this statement the site is a Grothendieck topology `J` on `𝒞` with `HasPullbacks 𝒞`, and a
covering of `U` is a family `f : ∀ i, X i ⟶ U`, indexed by a type `ι` in the universe of the
objects and morphisms of `𝒞`, whose generated sieve `Sieve.ofArrows X f` covers `U` for `J`.
That `p` is fibered in groupoids is written as `p` being fibered with every fiber a groupoid,
condition 3 of
`WantedExt.AlgebraicGeometry.FiberedInGroupoids.characterization`, and stacks are fibered by
definition, so both conditions start with `p.IsFibered`. The pullback `f^* x` is a chosen domain
of a cartesian arrow over `f` with target `x` (`pb`), and $\underline{\mathrm{Isom}}_U(x, y)$ is
`isomPresheaf p x y`, a sheaf for the topology `J.over U` that `J` induces on the slice category.
Descent data are `DescentDatum p f`, with the triple fibre product taken as
`(Uᵢ ×_U Uⱼ) ×_{Uⱼ} (Uⱼ ×_U Uₖ)`, the pullbacks `pr₀₂^* pr₀^* xᵢ` and `pr₀₁^* pr₀^* xᵢ` (and
likewise for `xⱼ` and `xₖ`) compared by the canonical isomorphism `cmp`, and morphisms of
descent data the families of morphisms of the fibers compatible with the `φᵢⱼ`. A descent datum
is effective when it is isomorphic to the descent datum of an object of the fiber over `U`
(`DescentDatum.IsEffective`), and the canonical functor is `toDescentDatum p f`.

Source: [The Stacks project authors, *The Stacks Project* (commit a04446e57ec1, Tags 026B, 026E,
02ZI and 02ZJ) (not read; unverified)][stacks-project].

Source: as stated on the repository page
[Descent of objects and morphisms in stacks in groupoids](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/AlgebraicGeometry/algebraic-stacks/fibered-categories-and-stacks/descent-of-objects-and-morphisms-in-stacks-in-groupoids.md),
which credits A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in
*Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005 (§4.1.2, Definition 4.6,
pp. 75–77) (not read; unverified). -/
theorem_wanted isStackInGroupoids_iff {𝒞 : Type u₁} [Category.{v₁} 𝒞] [HasPullbacks 𝒞]
    (J : GrothendieckTopology 𝒞) {𝒳 : Type u₂} [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒞) :
    (∃ _ : p.IsFibered, (∀ U : 𝒞, IsGroupoid (p.Fiber U)) ∧
      (∀ (U : 𝒞) (x y : p.Fiber U), Presieve.IsSheaf (J.over U) (isomPresheaf p x y)) ∧
      ∀ (U : 𝒞) (ι : Type (max u₁ v₁)) (X : ι → 𝒞) (f : ∀ i, X i ⟶ U), Sieve.ofArrows X f ∈ J U →
        ∀ D : DescentDatum p f, D.IsEffective) ↔
    (∃ _ : p.IsFibered,
      (∀ (U : 𝒞) (ι : Type (max u₁ v₁)) (X : ι → 𝒞) (f : ∀ i, X i ⟶ U), Sieve.ofArrows X f ∈ J U →
        (toDescentDatum p f).IsEquivalence) ∧
      ∀ U : 𝒞, IsGroupoid (p.Fiber U))

end WantedExt.AlgebraicGeometry.StackInGroupoidsDescent
