/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.IntegralSplitRowOrderedActionControls
public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowCommutatorCoefficientMaps
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Tensoring makes two noncommuting invertible integral row actions commute

Use the integral row and the reflection-translation and translation-three
actions of the preceding client. Let T=ℤ/6, and use the actual additive
functor H=-⊗ℤ T. The native left unitor identifies H(ℤ) with T, where
six annihilates every element. Thus H sends the original nonzero ordered
defect difference to zero. The mapped actions commute and remain invertible,
while the original actions do not commute and the original last identity
point has no commuting lift.

Both rows remain split short exact. Separately, the coefficient module T
is proved nonflat over ℤ using regularity of six and its nonzero torsion
element one. No exactness of H, faithful tensor reader, expected comparison
isomorphism or desired commutation premise is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ShortComplex.Splitting
open MathlibExtTest.IntegralSplitRowOrderedActionControls

namespace MathlibExtTest.TensorSixSplitRowCommutationControls

/-- The actual coefficient is the integral module \(T=\mathbb Z/6\).

Source: derived here. -/
abbrev coefficient : C := ModuleCat.of ℤ (ZMod 6)

/-- The coefficient functor is the native right tensor functor \(H=-\otimes_{\mathbb Z}T\).

Source: derived here. -/
abbrev tensorSix : C ⥤ C := tensorRight coefficient

/-- The native left unitor gives the actual coefficient chart \(H(\mathbb Z)\cong T\).

Source: derived here. -/
abbrev coefficientChart : tensorSix.obj V ≅ coefficient := λ_ coefficient

/-- Scalar six annihilates the whole actual tensor target, through its native unitor.
\(6\,1_{H(V)}=0\), because \(6y=0\) for every \(y\in\mathbb Z/6\).

Source: derived here. -/
theorem tensor_target_six_zero : (6 : ℤ) • 𝟙 (tensorSix.obj V) = 0 := by
  apply (cancel_mono coefficientChart.hom).mp
  rw [Preadditive.zsmul_comp, Category.id_comp, Limits.zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (6 : ℤ) • coefficientChart.hom.hom x = 0
  rw [zsmul_eq_mul]
  have hs : (6 : ZMod 6) = 0 := by norm_num
  rw [hs, zero_mul]

/-- The functor kills the specific original nonzero scalar-six morphism.
\(H(m_6)=0\), although \(m_6\ne0\) over the original integers.

Source: derived here. -/
theorem tensorSix_integerScalar_six_zero : tensorSix.map (integerScalar 6) = 0 := by
  rw [integerScalar, tensorSix.map_zsmul, tensorSix.map_id, tensor_target_six_zero]

/-- The actual coefficient functor kills the ordered defect difference of the original actions.
\(H(d_{fg}-d_{gf})=0\).

Source: derived here. -/
theorem mapped_ordered_defect_zero :
    tensorSix.map (sourceDefect standard standard (reflectionTranslation ≫ translationThree) -
      sourceDefect standard standard (translationThree ≫ reflectionTranslation)) = 0 := by
  rw [ordered_defect_difference, tensorSix_integerScalar_six_zero]

/-- The two mapped row actions commute, by all three actual coordinate images.
The endpoint commutators were already zero; the nonzero defect commutator becomes zero.

Source: derived here. -/
theorem mapped_actions_commute :
    tensorSix.mapShortComplex.map reflectionTranslation ≫
        tensorSix.mapShortComplex.map translationThree =
      tensorSix.mapShortComplex.map translationThree ≫
        tensorSix.mapShortComplex.map reflectionTranslation := by
  apply (mapped_endomorphisms_commute_iff_coordinates tensorSix standard
    reflectionTranslation translationThree).2
  refine ⟨?_, ?_, mapped_ordered_defect_zero⟩
  · rw [first_endpoints_commute, sub_self]
    exact tensorSix.map_zero _ _
  · rw [last_endpoints_commute, sub_self]
    exact tensorSix.map_zero _ _

/-- The first mapped action remains an isomorphism under the actual functor.
It is not made commuting by replacing it with a zero map.

Source: derived here. -/
theorem mapped_reflectionTranslation_isIso :
    IsIso (tensorSix.mapShortComplex.map reflectionTranslation) := by
  letI := reflectionTranslation_isIso
  infer_instance

/-- The second mapped action also remains an actual isomorphism.

Source: derived here. -/
theorem mapped_translationThree_isIso :
    IsIso (tensorSix.mapShortComplex.map translationThree) := by
  letI := translationThree_isIso
  infer_instance

/-- The original integral row is split short exact.
This exactness is supplied by the actual biproduct splitting.

Source: derived here. -/
theorem original_row_shortExact : row.ShortExact := standard.shortExact

/-- The coefficient image remains split short exact despite nonflat coefficients.
Its exactness follows from \(s.\operatorname{map}(H)\), without general exactness of H.

Source: derived here. -/
theorem mapped_row_shortExact : (row.map tensorSix).ShortExact :=
  (standard.map tensorSix).shortExact

/-- The coefficient image of the original nonzero obstruction is zero.
\(\bar H_V(\omega_V(1_V))=0\), using the actual native quotient map.

Source: derived here. -/
theorem mapped_original_obstruction_zero :
    commutingObstructionCoefficientMap tensorSix reflectionTranslation translationThree V
      (commutingLiftObstruction standard reflectionTranslation translationThree V (𝟙 V)) = 0 := by
  change ((tensorSix.map ((𝟙 V) ≫
    (sourceDefect standard standard (reflectionTranslation ≫ translationThree) -
      sourceDefect standard standard (translationThree ≫ reflectionTranslation)))) :
      (tensorSix.obj V ⟶ tensorSix.obj V) ⧸
        (Preadditive.rightComp (tensorSix.obj V)
          (tensorSix.map reflectionTranslation.τ₁ ≫ tensorSix.map translationThree.τ₁ -
            tensorSix.map translationThree.τ₁ ≫
              tensorSix.map reflectionTranslation.τ₁)).range) = 0
  rw [Category.id_comp, mapped_ordered_defect_zero]
  exact map_zero (QuotientAddGroup.mk' _)

/-- The mapped last identity point has a commuting middle lift.
The original identity point has no such lift, so coefficient transport loses a real obstruction.

Source: derived here. -/
theorem mapped_identity_has_commuting_lift :
    ∃ x : commutingPointSubgroup
      (tensorSix.mapShortComplex.map reflectionTranslation)
      (tensorSix.mapShortComplex.map translationThree) (tensorSix.obj V),
      commutingPointLastMap (tensorSix.mapShortComplex.map reflectionTranslation)
        (tensorSix.mapShortComplex.map translationThree) (tensorSix.obj V) x =
          𝟙 (tensorSix.obj V) := by
  refine ⟨⟨tensorSix.map standard.s, ?_⟩, ?_⟩
  · apply (mem_commutingPointSubgroup_iff _ _ _ _).2
    have hm := congrArg (fun k : row.map tensorSix ⟶ row.map tensorSix => k.τ₂)
      mapped_actions_commute
    simpa only [Category.assoc] using
      congrArg (fun k => tensorSix.map standard.s ≫ k) hm
  · change tensorSix.map standard.s ≫ tensorSix.map row.g = 𝟙 _
    rw [← tensorSix.map_comp, standard.s_g, tensorSix.map_id]

/-- The coefficient module is genuinely nonflat over the original integers.
Regular scalar six acts noninjectively on \(T\): it kills both one and zero, which differ.

Source: derived here. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 6) := by
  intro hflat
  letI : Module.Flat ℤ (ZMod 6) := hflat
  have hr : IsRegular (6 : ℤ) := isRegular_iff_ne_zero.mpr (by norm_num)
  have hinj : Function.Injective (fun x : ZMod 6 => (6 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have hx : (6 : ℤ) • (1 : ZMod 6) = (6 : ℤ) • (0 : ZMod 6) := by
    simp only [zsmul_eq_mul]
    norm_num
  have h : (1 : ZMod 6) = 0 := hinj hx
  norm_num at h

end MathlibExtTest.TensorSixSplitRowCommutationControls
