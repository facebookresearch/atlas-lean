/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveLocalizationNaturality
public import MathlibExtTest.Algebra.Category.ModuleCat.ThreeLocalizationDerivedCoefficients

/-!
# The original three-torsion coefficient diagram after localization

The two parallel coefficient maps are multiplication by three and identity on
the actual identity functor of integer modules. The new diagram comparison
commutes with the original multiplication-by-three map in every derived degree.
At the original module `ZMod 3`, this coefficient map is zero on a nonzero
zeroth-derived object and cannot be invertible. After the native exact
localization functor it is invertible and its object is zero.

Thus the comparison retains the coefficient square while exhibiting the
failure of reflection of invertibility by this exact, nonfaithful functor.
Nonflatness of the original coefficient module is proved in the retained client.
This client uses the native localization functor and postcomposition comparison;
it does not assert an unconstructed localization adjunction or full restriction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ThreeLocalizationDerivedCoefficients

/-- The original coefficient diagram, with distinct scalar-three and identity
maps between the actual identity coefficient functors. -/
def coefficientPair : WalkingParallelPair ⥤ (C ⥤ C) :=
  parallelPair α (𝟙 F)

local instance coefficientPair_additive : ∀ j, (coefficientPair.obj j).Additive := by
  intro j
  cases j <;> change F.Additive <;> infer_instance

/-- The comparison of complete coefficient diagrams preserves the same
scalar-three square, at every original input module and derived degree. -/
theorem coefficientPair_postcomposition_square (n : ℕ) (M : C) :
    (((coefficientPair ⋙ (whiskeringRight C C (ModuleCat.{0} A)).obj G).
        rightDerivedMappedDiagram (𝟭 (ModuleCat.{0} A)) n).
        map WalkingParallelPairHom.left).app M ≫
      ((coefficientPair.rightDerivedMappedDiagramPostcompositionIso G n).hom.app
        WalkingParallelPair.one).app M =
    ((coefficientPair.rightDerivedMappedDiagramPostcompositionIso G n).hom.app
        WalkingParallelPair.zero).app M ≫
      ((coefficientPair.rightDerivedMappedDiagram G n).
        map WalkingParallelPairHom.left).app M :=
  NatTrans.congr_app
    ((coefficientPair.rightDerivedMappedDiagramPostcompositionIso G n).hom.naturality
      WalkingParallelPairHom.left) M

/-- The same diagram has a nonzero original degree-zero node and a zero
scalar-three map that is not invertible; localization kills the node and makes
that mapped coefficient morphism invertible. The coefficient is genuinely nonflat. -/
theorem coefficientPair_nonflat_original_and_localized_behavior :
    ¬ Module.Flat ℤ (ZMod 3) ∧
      ¬ IsZero (((coefficientPair.rightDerivedMappedDiagram (𝟭 C) 0).obj
        WalkingParallelPair.zero).obj torsion) ∧
      ((coefficientPair.rightDerivedMappedDiagram (𝟭 C) 0).
        map WalkingParallelPairHom.left).app torsion = 0 ∧
      ¬ IsIso (((coefficientPair.rightDerivedMappedDiagram (𝟭 C) 0).
        map WalkingParallelPairHom.left).app torsion) ∧
      IsIso (((coefficientPair.rightDerivedMappedDiagram G 0).
        map WalkingParallelPairHom.left).app torsion) ∧
      IsZero (((coefficientPair.rightDerivedMappedDiagram G 0).obj
        WalkingParallelPair.zero).obj torsion) := by
  change ¬ Module.Flat ℤ (ZMod 3) ∧
    ¬ IsZero ((F.rightDerived 0).obj torsion) ∧
    (NatTrans.rightDerived α 0).app torsion = 0 ∧
    ¬ IsIso ((NatTrans.rightDerived α 0).app torsion) ∧
    IsIso (G.map ((NatTrans.rightDerived α 0).app torsion)) ∧
    IsZero (G.obj ((F.rightDerived 0).obj torsion))
  refine ⟨torsion_not_flat, original_cohomology_not_isZero, ?_,
    original_rightDerived_three_not_isIso, ?_, localized_cohomology_isZero⟩
  · apply (cancel_epi (F.toRightDerivedZero.app torsion)).mp
    rw [NatTrans.rightDerived_toRightDerivedZero, torsion_scalar_three_zero,
      zero_comp, comp_zero]
  · exact localized_rightDerived_three_isIso 0 torsion

end MathlibExtTest.ThreeLocalizationDerivedCoefficients
