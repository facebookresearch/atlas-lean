/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.WaldhausenExcision

/-!
# Tests for homotopy pullback squares of S-constructions

An equivalence of abelian categories given by additive functors induces a homotopy equivalence
between the realizations of the simplicial sets of all exact flags. An exact functor satisfying the
Artin–Rees condition gives a square with two identity functors, and so a homotopy pullback of
S-constructions.
-/

open CategoryTheory Limits MathlibExt.ArtinRees MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
open MathlibExt.AlgebraicGeometry.WaldhausenExactFlags.Internal

universe v u

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]

/-- An equivalence of abelian categories given by additive functors induces a homotopy equivalence
between the realizations of the simplicial sets of all exact flags. -/
example (e : C ≌ D) [e.functor.Additive] [e.inverse.Additive] :
    SSet.RealizationEquiv (mapFlags (P := (⊤ : ObjectProperty C)) (Q := (⊤ : ObjectProperty D))
      e.functor (preservesFlags_of_exact _ fun _ _ => trivial)) :=
  realizationEquiv_mapFlags _ (preservesFlags_of_exact e.inverse fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) e.unit e.counit (fun _ _ => inferInstance)
    fun _ _ => inferInstance

/-- Let `G` be an exact functor which sends the objects of `P` to objects of `Q` and satisfies the
Artin–Rees condition. The square with `G` on two opposite sides and identities on the others gives a
homotopy pullback of S-constructions. -/
example (P : ObjectProperty C) (Q : ObjectProperty D) (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (hG : ∀ x, P x → Q (G.obj x))
    (h : IsArtinReesLocalization P Q G) :
    Nonempty (ContinuousMap.HomotopyEquiv (SSet.toTop.obj (diagonal P))
      (SSet.Internal.pathPullback (SSet.toTop.map (mapDiagonal P Q G hG))
        (SSet.toTop.map (mapDiagonal Q Q (𝟭 D) fun _ hx => hx)))) := by
  obtain ⟨e, -⟩ := overEquiv_pathPullback (F := 𝟭 C) (G := G) (F' := G) (G' := 𝟭 D) (Iso.refl _)
    (fun _ hx => hx) hG hG (fun _ hx => hx) h h (fun _ _ hA => hA) (.of_isIso (𝟙 _))
  exact ⟨e⟩
