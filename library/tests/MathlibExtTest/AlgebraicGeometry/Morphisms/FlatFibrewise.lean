/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Morphisms.FlatFibrewise

/-! Tests for `MathlibExt.AlgebraicGeometry.Morphisms.FlatFibrewise`. -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

namespace FlatFibrewiseTest

/-- A morphism over a locally Noetherian base whose source is flat is flat as soon as its
restrictions to the fibres are flat. -/
example {X Y S : Scheme} (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (w : f ≫ q = p)
    [IsLocallyNoetherian S] [LocallyOfFiniteType p] [LocallyOfFiniteType q] [Flat p]
    (H : ∀ s : S, Flat (pullback.map p (S.fromSpecResidueField s) q
      (S.fromSpecResidueField s) f (𝟙 _) (𝟙 _) (by simp [w]) (by simp))) :
    Flat f := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := LocallyOfFiniteType.isLocallyNoetherian q
  exact (Flat.iff_forall_flat_fiberMap f p q w).mpr H

/-- The restriction of a flat morphism to the fibres over a point of the base is flat. -/
example {X Y S : Scheme} (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (w : f ≫ q = p)
    [IsLocallyNoetherian S] [LocallyOfFiniteType p] [LocallyOfFiniteType q] [Flat p] [Flat f]
    (s : S) :
    Flat (pullback.map p (S.fromSpecResidueField s) q (S.fromSpecResidueField s) f (𝟙 _) (𝟙 _)
      (by simp [w]) (by simp)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := LocallyOfFiniteType.isLocallyNoetherian q
  exact (Flat.iff_forall_flat_fiberMap f p q w).mp inferInstance s

/-- The local ring of a fibre at a point is the quotient of the local ring of the source by the
image of the maximal ideal of the base. -/
example {Z S : Scheme} (g : Z ⟶ S) (z : Z) (z' : g.fiber (g z)) (hz : g.fiberι (g z) z' = z) :
    RingHom.ker ((Z.presheaf.stalkCongr (.of_eq hz.symm)).hom ≫
        (g.fiberι (g z)).stalkMap z').hom =
      Ideal.map (g.stalkMap z).hom (maximalIdeal (S.presheaf.stalk (g z))) :=
  FiberStalk.ker_stalkMap_fiberι_eq g (g z) z rfl z' hz

end FlatFibrewiseTest
