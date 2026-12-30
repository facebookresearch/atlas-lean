/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Fibre
public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Projections

/-!
# The infinite-root stack of a supplied finite tower

We glue compatible families in the finite stack fibres, then transport them across the
normalizations of the finite root models. Evaluation in stack coordinates is a native stack
morphism; in root coordinates its compatibility isomorphism is the family's given comparison.
Fine saturation supplies the power denominator systems. Once their tower is given, forming
compatible families and proving descent require no further monoid hypotheses.

## References

* [M. Talpo and A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes* (Definition 2.2 and Proposition 3.5)][TalpoVistoliInfiniteRoots] (not read; unverified).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves
open MathlibExt.AlgebraicGeometry.DenominatorRootStacks
open MathlibExt.AlgebraicGeometry.FiniteRootTowers
open MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots

variable {X : Scheme.{u}} [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  {I : NativeDFImages.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} {D : Structure A}
  {R : FiniteModels I D} (K : GlobalTower I D R)

/-- Pullback in the prescribed root groupoids is pullback in the family stack expressed
through the fibre equivalences. -/
def rootReindex {T V : Over X} (f : V ⟶ T) :=
  (fibreEquivalence K T).inverse ⋙ (baseChange K f.op.toLoc).mapFamily ⋙
    (fibreEquivalence K V).functor

/-- In each degree, root pullback is the supplied finite reindexing functor. -/
def rootReindexComponent {T V : Over X} (f : V ⟶ T) (n : Exponent) :
    rootReindex K f ⋙ evaluation I D (K.tower V) n ≅
      evaluation I D (K.tower T) n ⋙ ((R n).reindexing f).functor :=
  isoWhiskerLeft ((fibreEquivalence K T).inverse ⋙ FamilyDiagram.eval n) ((R n).mapComparison f) ≪≫
    isoWhiskerRight (fibreEquivalence K T).counitIso
      (evaluation I D (K.tower T) n ⋙ ((R n).reindexing f).functor)

end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots

set_option linter.unusedVariables false in
/-- The infinite-root stack has the actual compatible-root fibres and native projections. -/
def infiniteRootStack
    [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
    (I : NativeDFImages.{u}) (X : Scheme.{u})
    (A : DeligneFaltingsSheaves.MonoidSheaf X) (D : Structure A)
    (hA : FiniteRootTowers.IsFineSaturated A)
    (R : FiniteModels I D) (K : GlobalTower I D R) : InfiniteModel I D K := by
  refine {
    stack := familyStack K
    fibre := fibreEquivalence K
    reindex := rootReindex K
    reindex_components := rootReindexComponent K
    mapComparison := fun {T V} f ↦ isoWhiskerRight (fibreEquivalence K T).unitIso
      ((baseChange K f.op.toLoc).mapFamily ⋙ (fibreEquivalence K V).functor)
    projection := familyProjection K
    projection_normalization := fun _ _ ↦ Iso.refl _
    projectionCompatibility := fun _ _ h ↦ familyCompatibility K h
    projection_compatibility_normalization := ?_ }
  intro n m h T P
  let F := ((K.tower T).transition n m h).functor
  let a := ((R n).fibre T).functor.map (P.link h)
  let b := (K.normalization n m h T).hom.app (P.obj m)
  change a ≫ b ≫ F.map (𝟙 _) = 𝟙 _ ≫ a ≫ b
  erw [F.map_id, Category.comp_id, Category.id_comp]

attribute [nolint unusedArguments] infiniteRootStack
