/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.TensorResolution
public import MathlibExt.Algebra.Homology.KoszulComplex.TensorCoordinates
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ExactPrecomposition

/-!
# Direct image of the tensor resolution

Push a tensor resolution along a second closed immersion. Its
augmentation still resolves the direct image of the unit. On
stalks at image points the tensor differential and exterior
projection have the coordinates used by the Koszul comparison.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.TensorPresentation

open CategoryTheory _root_.AlgebraicGeometry Scheme.Modules KoszulComplex

universe u

variable {X S Y : Scheme.{u}} {r : X ⟶ S} {L : S.Modules}
    {l : L ⟶ SheafOfModules.unit S.ringCatSheaf}
    (h : TensorPresentation r l) (j : S ⟶ Y)

/-- Termwise direct image along `j` of the tensor complex of the presentation. -/
abbrev directComplex :=
  ((pushforward j).mapHomologicalComplex (ComplexShape.down ℕ)).obj h.complex

/-- The direct images of the exterior powers as a chain complex
with zero differential. -/
def exteriorComplex (L : S.Modules) : ChainComplex Y.Modules ℕ :=
  ChainComplex.of (fun n => (pushforward j).obj ((exteriorPower S n).obj L))
    (fun _ => 0) (fun _ => Limits.zero_comp)

/-- The degreewise projection after direct image, with no
assertion that it commutes with differentials. -/
def directProjection (n : ℕ) : (h.directComplex j).X n ⟶ (exteriorComplex j L).X n :=
  (pushforward j).map (tensorProjection L n)

variable [IsClosedImmersion r]

/-- For the first map a closed immersion, the augmentation of
the tensor resolution after direct image along the second map. -/
def directAugmentation : h.directComplex j ⟶ (ChainComplex.single₀ Y.Modules).obj
    ((pushforward (r ≫ j)).obj (SheafOfModules.unit X.ringCatSheaf)) :=
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  Functor.mapChainAugmentation (pushforward j) h.augmentation ≫
    (ChainComplex.single₀ Y.Modules).map ((pushforwardComp r j).hom.app M)

variable [IsClosedImmersion j]

/-- For two closed immersions the direct image augmentation is
a quasi-isomorphism, by `quasiIso_augmentation` and
`Functor.mapChainAugmentation_quasiIso` for exact direct image. -/
theorem quasiIso_directAugmentation : QuasiIso (h.directAugmentation j) := by
  have := h.quasiIso_augmentation
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let v := (ChainComplex.single₀ Y.Modules).mapIso ((pushforwardComp r j).app M)
  exact (quasiIso_iff_comp_right _ v.hom).mpr
    (Functor.mapChainAugmentation_quasiIso (pushforward j) h.augmentation)

variable (s : S)

omit [IsClosedImmersion r] in
/-- At an image point of a closed immersion, the direct image
of the tensor complex of a presentation and its graded projection
have tensor and exterior coordinates over the source stalk. Use
`pushforwardStalk`, `tensorContract_stalk` and `tensorProjection_stalk`. -/
def coordinates : TensorCoordinates
    (P := ((stalk (j s)).mapHomologicalComplex _).obj (h.directComplex j))
    (W := fun n => (stalk (j s)).obj ((exteriorComplex j L).X n))
    (j.stalkMap s).hom (stalkForm s l)
    (fun n => (stalk (j s)).map (h.directProjection j n)) where
  t n := (pushforwardStalk s j).app (tensorSheaf L n) ≪≫
    (ModuleCat.restrictScalars (j.stalkMap s).hom).mapIso (tensorSheafStalk L n s).symm.toModuleIso
  w n := (pushforwardStalk s j).app ((exteriorPower S n).obj L) ≪≫
    (ModuleCat.restrictScalars (j.stalkMap s).hom).mapIso
      (exteriorSheafStalk L n s).symm.toModuleIso
  d n a := by
    let y := (pushforwardStalk s j).hom.app (tensorSheaf L (n + 1)) a
    change (tensorSheafStalk L n s).symm
      ((pushforwardStalk s j).hom.app (tensorSheaf L n)
        ((stalk (j s)).map ((pushforward j).map (h.complex.d (n + 1) n)) a)) =
      TensorPower.contract _ _ ((tensorSheafStalk L (n + 1) s).symm y)
    rw [h.complex_d]
    apply (tensorSheafStalk L n s).injective
    erw [LinearEquiv.apply_symm_apply, ← tensorContract_stalk, LinearEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom ((pushforwardStalk s j).hom.naturality
      (tensorContract n l)) a
  proj n a := by
    let y := (pushforwardStalk s j).hom.app (tensorSheaf L n) a
    change (exteriorSheafStalk L n s).symm
      ((pushforwardStalk s j).hom.app ((exteriorPower S n).obj L)
        ((stalk (j s)).map ((pushforward j).map (tensorProjection L n)) a)) =
      TensorPower.exteriorProjection _ _ _ ((tensorSheafStalk L n s).symm y)
    apply (exteriorSheafStalk L n s).injective
    erw [LinearEquiv.apply_symm_apply, ← tensorProjection_stalk, LinearEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom ((pushforwardStalk s j).hom.naturality
      (tensorProjection L n)) a

/-- At any point of the final scheme, for successive closed
immersions the direct image complex is exact in every positive
degree. Apply `exactAt_iff_of_quasiIsoAt`
to the direct image augmentation and take stalks. -/
theorem exact_directComplex (y : Y) (n : ℕ) :
    (((stalk y).mapHomologicalComplex _).obj (h.directComplex j)).ExactAt (n + 1) := by
  have := h.quasiIso_directAugmentation j
  have he : (h.directComplex j).ExactAt (n + 1) :=
    (exactAt_iff_of_quasiIsoAt (h.directAugmentation j) (n + 1)).mpr
      (ChainComplex.exactAt_succ_single_obj _ n)
  exact he.map (stalk y)

/-- After two closed immersions the differential of the direct
image complex vanishes on extension of scalars from the ambient
stalk to the original stalk. Use the image calculation
`KoszulComplex.TensorCoordinates.range_d`. -/
theorem differential_zero (n : ℕ) (x : X) :
    (ModuleCat.extendScalars ((r ≫ j).stalkMap x).hom).map
      ((stalk ((r ≫ j) x)).map ((h.directComplex j).d (n + 1) n)) = 0 := by
  apply ModuleCat.extendScalars_map_zero _ ((r ≫ j).stalkMap_surjective x)
  exact le_of_eq (((h.coordinates j (r x)).range_d (j.stalkMap_surjective (r x)) n).trans (by
    rw [h.image, Scheme.Hom.stalkMap_comp]
    rfl))

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.TensorPresentation
