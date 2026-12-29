/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.TensorSheaf
public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.StalkCriterion
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Resolving the unit of a closed subscheme by tensor powers

Let a closed immersion be surjective on points. Suppose a module
with free stalks maps to the structure sheaf with image the defining
ideal and kernel the multiples by this ideal, stalkwise. Its tensor
powers, with contraction of the first factor, resolve the direct
image of the unit module.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

open CategoryTheory _root_.AlgebraicGeometry Scheme.Modules TensorPower

universe u

variable {X S : Scheme.{u}} {r : X ⟶ S} {L : S.Modules}
  {l : L ⟶ SheafOfModules.unit S.ringCatSheaf}

/-- Stalkwise presentation of the ideal of a morphism surjective on points.
The stalks of the presenting sheaf are free and the kernel consists of
multiples by the ideal. -/
structure TensorPresentation (r : X ⟶ S) (l : L ⟶ SheafOfModules.unit S.ringCatSheaf) : Prop where
  /-- Every point of the ambient scheme is hit. -/
  onto : Function.Surjective r
  /-- The presenting module has free stalks. -/
  free (x : X) : Module.Free (S.presheaf.stalk (r x)) ((stalk (r x)).obj L)
  /-- The form has image the kernel ideal. -/
  image (x : X) : LinearMap.range (stalkForm (r x) l) = RingHom.ker (r.stalkMap x).hom
  /-- The form has kernel the multiples by the kernel ideal. -/
  ker (x : X) : LinearMap.ker (stalkForm (r x) l) = RingHom.ker (r.stalkMap x).hom • ⊤

namespace TensorPresentation

variable (h : TensorPresentation r l)

include h in
/-- Consecutive contractions are exact on stalks under the
presentation hypotheses. Transfer `TensorPower.ker_contract` and
`TensorPower.range_contract` by `Function.Exact.of_ladder_linearEquiv_of_exact`. -/
theorem exact_stalk (n : ℕ) (s : S) :
    Function.Exact ((stalk s).map (tensorContract (n + 1) l)).hom
      ((stalk s).map (tensorContract n l)).hom := by
  obtain ⟨x, rfl⟩ := h.onto s
  have := h.free x
  let f := stalkForm (r x) l
  refine Function.Exact.of_ladder_linearEquiv_of_exact (f₁₂ := contract f (n + 1))
    (f₂₃ := contract f n) (e₁ := tensorSheafStalk L (n + 2) (r x))
    (e₂ := tensorSheafStalk L (n + 1) (r x)) (e₃ := tensorSheafStalk L n (r x))
    (LinearMap.ext (tensorContract_stalk _ _ l)) (LinearMap.ext (tensorContract_stalk _ _ l)) ?_
  rw [LinearMap.exact_iff, range_contract, ker_contract f n]
  exact (h.ker x).trans (by rw [h.image])

include h in
/-- Under the presentation hypotheses, consecutive contractions compose to
zero by stalkwise exactness. -/
theorem comp_zero (n : ℕ) : tensorContract (n + 1) l ≫ tensorContract n l = 0 := by
  apply eq_zero_of_stalk
  intro s
  rw [Functor.map_comp]
  exact ModuleCat.hom_ext (LinearMap.ext (h.exact_stalk n s).apply_apply_eq_zero)

/-- The chain complex of tensor powers with contraction differential
for a stalkwise presentation. -/
def complex (h : TensorPresentation r l) : ChainComplex S.Modules ℕ :=
  ChainComplex.of (tensorSheaf L) (fun n => tensorContract n l) h.comp_zero

/-- The successive differential of the tensor complex, by `ChainComplex.of_d`. -/
theorem complex_d (n : ℕ) :
    h.complex.d (n + 1) n = tensorContract n l :=
  ChainComplex.of_d (tensorSheaf L) (fun i => tensorContract i l) n

/-- The degree-zero map for any morphism, from the zeroth tensor power to the
direct image of the unit via the map of structure sheaves. -/
def aug (r : X ⟶ S) (L : S.Modules) :
    tensorSheaf L 0 ⟶ (pushforward r).obj (SheafOfModules.unit X.ringCatSheaf) :=
  tensorAug L ≫ SheafOfModules.unitToPushforwardObjUnit r.toRingCatSheafHom

variable [IsClosedImmersion r] (x : X)

/-- In the tensor and direct image coordinates the augmentation is
the stalk map of the closed immersion, by `tensorAug_stalk`
and `unitStalk_pushforward`. -/
theorem aug_stalk (z : TensorPower (S.presheaf.stalk (r x)) 0 ((stalk (r x)).obj L)) :
    (pushforwardStalk x r).hom.app (SheafOfModules.unit X.ringCatSheaf)
      ((stalk (r x)).map (aug r L) (tensorSheafStalk L 0 (r x) z)) =
      unitStalkEquiv x ((r.stalkMap x) (zeroEquiv _ _ z)) := by
  let g := SheafOfModules.unitToPushforwardObjUnit r.toRingCatSheafHom
  refine Eq.trans ?_ (unitStalk_pushforward x r (zeroEquiv _ _ z))
  apply congrArg ((pushforwardStalk x r).hom.app (SheafOfModules.unit X.ringCatSheaf))
  refine Eq.trans ?_ (congrArg ((stalk (r x)).map g) (tensorAug_stalk L (r x) z))
  exact ConcreteCategory.congr_hom ((stalk (r x)).map_comp (tensorAug L) g) _

/-- The augmentation for a closed immersion is surjective
at image points, by `aug_stalk` and `Scheme.Hom.stalkMap_surjective`. -/
theorem aug_surjective (L : S.Modules) :
    Function.Surjective ((stalk (r x)).map (aug r L)) := by
  let e := (pushforwardStalk x r).hom.app (SheafOfModules.unit X.ringCatSheaf)
  have : IsIso e :=
    ((pushforwardStalk x r).app (SheafOfModules.unit X.ringCatSheaf)).isIso_hom
  intro m
  obtain ⟨a, ha⟩ := (unitStalkEquiv x).surjective (e m)
  obtain ⟨b, rfl⟩ := r.stalkMap_surjective x a
  obtain ⟨z, rfl⟩ := (zeroEquiv (S.presheaf.stalk (r x)) ((stalk (r x)).obj L)).surjective b
  exact ⟨tensorSheafStalk L 0 (r x) z, (ConcreteCategory.bijective_of_isIso e).1
    ((aug_stalk x z).trans ha)⟩

include h in
/-- For a presentation of the ideal of a closed immersion, the
augmentation is exact on stalks at degree zero. The boundary maps
onto the kernel ideal in local ring coordinates. -/
theorem exact_zero :
    Function.Exact ((stalk (r x)).map (tensorContract 0 l)).hom
      ((stalk (r x)).map (aug r L)).hom := by
  let D := S.presheaf.stalk (r x)
  let M := (stalk (r x)).obj L
  let g := (r.stalkMap x).hom
  let e := zeroEquiv D M
  let v := (pushforwardStalk x r).hom.app (SheafOfModules.unit X.ringCatSheaf)
  let t := contract (stalkForm (r x) l) 0
  have he : (e.toLinearMap.comp t).range = RingHom.ker g := by
    rw [LinearMap.range_comp, range_contract, h.image, Submodule.map_smul'',
      Submodule.map_top, LinearEquiv.range, Ideal.smul_eq_mul, Ideal.mul_top]
  intro a
  obtain ⟨z, rfl⟩ := (tensorSheafStalk L 0 (r x)).surjective a
  change (stalk (r x)).map (aug r L) (tensorSheafStalk L 0 (r x) z) = 0 ↔ _
  have : IsIso v :=
    ((pushforwardStalk x r).app (SheafOfModules.unit X.ringCatSheaf)).isIso_hom
  have hv := (ConcreteCategory.bijective_of_isIso v).1
  rw [← hv.eq_iff, aug_stalk x z]
  have hz : v 0 = 0 := map_zero v.hom
  erw [hz, map_eq_zero_iff _ (unitStalkEquiv x).injective]
  change e z ∈ RingHom.ker g ↔ _
  rw [← he]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨tensorSheafStalk L 1 (r x) b, (tensorContract_stalk 0 (r x) l b).trans ?_⟩
    exact congrArg _ (e.injective hb)
  · rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := (tensorSheafStalk L 1 (r x)).surjective b
    exact ⟨c, congrArg e ((tensorSheafStalk L 0 (r x)).injective
      ((tensorContract_stalk 0 (r x) l c).symm.trans hb))⟩

/-- The chain map from the tensor complex of a presentation for a
closed immersion to the direct image of the unit placed in degree zero. -/
def augmentation (h : TensorPresentation r l) :
    h.complex ⟶ (ChainComplex.single₀ S.Modules).obj
      ((pushforward r).obj (SheafOfModules.unit X.ringCatSheaf)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨aug r L, by
    rw [h.complex_d 0]
    apply eq_zero_of_stalk
    intro s
    obtain ⟨y, rfl⟩ := h.onto s
    erw [Functor.map_comp]
    exact ModuleCat.hom_ext (LinearMap.ext (h.exact_zero y).apply_apply_eq_zero)⟩

/-- For a closed immersion and a presentation, the tensor augmentation
is a quasi-isomorphism. Check the criterion in degree zero and exactness
in positive degrees on stalks. -/
theorem quasiIso_augmentation : QuasiIso h.augmentation := by
  apply quasiIso_of_stalk
  intro s
  obtain ⟨y, rfl⟩ := h.onto s
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker, ModuleCat.epi_iff_surjective]
      change LinearMap.range ((stalk (r y)).map (h.complex.d 1 0)).hom =
        LinearMap.ker ((stalk (r y)).map (h.augmentation.f 0)).hom ∧
          Function.Surjective ((stalk (r y)).map (h.augmentation.f 0))
      erw [h.complex_d 0, augmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
      exact ⟨(LinearMap.exact_iff.mp (h.exact_zero y)).symm, aug_surjective y L⟩
    all_goals exact (stalk (r y)).map_zero _ _
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n
        ((ComplexShape.down ℕ).prev_eq' (by rfl)) ((ComplexShape.down ℕ).next_eq' (by rfl)),
        ShortComplex.moduleCat_exact_iff_range_eq_ker]
      change LinearMap.range ((stalk (r y)).map (h.complex.d (n + 2) (n + 1))).hom =
        LinearMap.ker ((stalk (r y)).map (h.complex.d (n + 1) n)).hom
      rw [h.complex_d (n + 1), h.complex_d n]
      exact (LinearMap.exact_iff.mp (h.exact_stalk n (r y))).symm
    · exact (ChainComplex.exactAt_succ_single_obj
        ((pushforward r).obj (SheafOfModules.unit X.ringCatSheaf)) n).map (stalk (r y))

end TensorPresentation

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
