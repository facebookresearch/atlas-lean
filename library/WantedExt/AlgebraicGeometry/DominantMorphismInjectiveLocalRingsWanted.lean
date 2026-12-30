/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Dominant morphisms of integral schemes are injective on local rings

A morphism of integral schemes sends the generic point to the generic point exactly when it is
dominant, and then every induced map of local rings is injective.
-/

namespace WantedExt.AlgebraicGeometry.DominantMorphismInjectiveLocalRings

open _root_.AlgebraicGeometry

universe u

/-- **Dominant morphisms of integral schemes are injective on local rings.** Let $X$ and $Y$ be
integral schemes and let $f \colon X \to Y$ be a morphism of schemes. Then $f$ sends the generic
point of $X$ to the generic point of $Y$ if and only if $f$ is dominant. If it does, then at every
point $x \in X$ the map of local rings $\mathcal{O}_{Y,f(x)} \to \mathcal{O}_{X,x}$ induced by $f$
is injective.

Here `genericPoint X` is the generic point of the underlying space of `X`, `IsDominant f` says that
the image of `f` is dense, and `f.stalkMap x` is the induced map of stalks
$\mathcal{O}_{Y,f(x)} \to \mathcal{O}_{X,x}$.

Source: as stated on the repository page `graph/roadmap/AlgebraicGeometry/algebraic-curves/`
`javanpeykar-s-bound-for-belyi-curves/belyi-s-theorem-proof/`
`dominant-morphism-injective-local-rings.md`, which credits [The Stacks project,
*The Stacks Project* (Lemma 29.8.8 (Tag 0CC1): the equivalence of (1) and (2), and the
implication from (2) to (6))][stacks-project] (not read; unverified). -/
public theorem_wanted genericPoint_eq_iff_isDominant_and_stalkMap_injective
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) :
    (f (genericPoint X) = genericPoint Y ↔ IsDominant f) ∧
      (f (genericPoint X) = genericPoint Y → ∀ x : X, Function.Injective (f.stalkMap x))

end WantedExt.AlgebraicGeometry.DominantMorphismInjectiveLocalRings
