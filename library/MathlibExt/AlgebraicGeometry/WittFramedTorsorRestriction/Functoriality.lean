/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Diagram
public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Map

/-!
# Functoriality of Witt-disc restrictions

Let `p` be prime, `k` a commutative ring, `B` a commutative `W(k)`-algebra with an element `π`,
and `G` a group object over `Spec B`. For framed `G`-torsors on the corresponding Witt discs,
restriction along the identity of a perfect `k`-algebra is isomorphic to the identity functor.
For maps `R → S → T` of perfect `k`-algebras, the successive restrictions are naturally
isomorphic to restriction along the composite.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite RelativeWittLoopTests

variable {B : Type} [CommRing B] (G : Over (Spec (.of B))) [GrpObj G]
  {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [Algebra (WittVector p k) B] (pi : B)

/-- The identity comparison for the actual Witt-disc functor. -/
def discId (R : PerfectAlgebra p k) : discFunctor pi G (𝟙 R) ≅ 𝟭 _ :=
  framedIdOfEq G (localization p k B pi R) (discSquare pi (𝟙 R))
    ((integralTests p k B ⋙ yoneda).map_id (op R)) ((rationalTests p k B pi ⋙ yoneda).map_id (op R))

/-- The composition comparison for the actual Witt-disc functors. -/
def discComp {R S T : PerfectAlgebra p k} (f : R ⟶ S) (g : S ⟶ T) :
    discFunctor pi G f ⋙ discFunctor pi G g ≅ discFunctor pi G (f ≫ g) :=
  framedCompOfEq G (localization p k B pi R) (localization p k B pi S) (localization p k B pi T)
    (discSquare pi f) (discSquare pi g) (discSquare pi (f ≫ g))
    ((integralTests p k B ⋙ yoneda).map_comp g.op f.op)
    ((rationalTests p k B pi ⋙ yoneda).map_comp g.op f.op)

/-- The complete restriction data require only the functorial coefficient rings and the group. -/
def discData : WittFramingComparisonModels.RestrictionData p k B pi G where
  square f := discActionSquare pi f G
  regular f := discRegular pi f G
  map f := discFramedMap pi G f
  identity R := eqToIso (discFramedMap_functor pi G (𝟙 R)) ≪≫ discId G pi R
  composition f g :=
    eqToIso (congrArg₂ (fun F H ↦ F ⋙ H) (discFramedMap_functor pi G f)
      (discFramedMap_functor pi G g)) ≪≫ discComp G pi f g ≪≫
        (eqToIso (discFramedMap_functor pi G (f ≫ g))).symm

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
