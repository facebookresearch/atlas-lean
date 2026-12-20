/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.RightExactComposition
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.RightExactFaces
public import MathlibExtTest.Algebra.Homology.CofiberOctahedralIntegerEightReadout
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Tactic

/-!
# Right-exact cofiber charts with nonflat integer tensor coefficients

Tensoring with ℤ/2 preserves the incoming cokernel in degree zero. The
right-exact chart is therefore an isomorphism for the original doubling and
triple-doubling cofibers. The triple first-face map has nonzero modulo-eight
readout four, but its coefficient image is zero. In degree one the original
doubling cofiber is acyclic and its mapped cofiber has nonzero homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.CofiberOctahedralRightExactTensorLoss

open CategoryTheory Limits HomologicalComplex
open HomologicalComplex.CofiberComposition HomologicalComplex.CofiberCoefficients
open HomologicalComplex.CofiberOctahedral CofiberIntegerTensorLocalLoss

local notation "FH" => H.mapHomologicalComplex (.down ℤ)

/-- Native tensor coefficients preserve finite colimits through their closed adjunction. -/
local instance coefficient_rightExact : PreservesFiniteColimits H := inferInstance

private lemma down_next_zero : (ComplexShape.down ℤ).next 0 = -1 :=
  (ComplexShape.down ℤ).next_eq' (by simp [ComplexShape.down_Rel])

/-- Every cofiber of an original degree-zero single arrow has zero term in degree minus one. -/
theorem cofiber_minus_one_zero (φ : K ⟶ K) : IsZero ((homotopyCofiber φ).X (-1)) := by
  apply homotopyCofiber.isZero_X φ (-1)
  · exact isZero_single_obj_X (.down ℤ) 0 Z (-1) (by decide)
  · intro j hj
    apply isZero_single_obj_X (.down ℤ) 0 Z j
    intro h
    subst j
    norm_num [ComplexShape.down_Rel] at hj

/-- The actual outgoing degree-zero differential of these cofibers is zero. -/
theorem cofiber_zero_outgoing (φ : K ⟶ K) :
    (homotopyCofiber φ).d 0 ((ComplexShape.down ℤ).next 0) = 0 := by
  rw [down_next_zero]
  exact (cofiber_minus_one_zero φ).eq_zero_of_tgt _

private lemma single_zero_outgoing : K.d 0 ((ComplexShape.down ℤ).next 0) = 0 := by
  simp [K]

/-- The degree-zero comparison is the actual right-exact native cofiber isomorphism. -/
def bottomIso (φ : K ⟶ K) : H.obj ((homotopyCofiber φ).homology 0) ≅
    (homotopyCofiber (FH.map φ)).homology 0 :=
  cofiberRightExactIso H φ 0 (cofiber_zero_outgoing φ)

/-- The same chart computes the original target-unit map after coefficients. -/
theorem bottomIso_inr (φ : K ⟶ K) :
    H.map (homologyMap (homotopyCofiber.inr φ) 0) ≫ (bottomIso φ).hom =
      (rightExactAtIso H K 0 single_zero_outgoing).hom ≫
        homologyMap (homotopyCofiber.inr (FH.map φ)) 0 :=
  cofiberRightExactIso_inr H φ 0 single_zero_outgoing (cofiber_zero_outgoing φ)

/-- The original homology doubling map has zero tensor image. -/
theorem tensor_homology_doubling_zero : H.map (homologyMap arrow 0) = 0 := by
  apply (cancel_mono (H.map sourceHomologyIso.hom)).1
  rw [← H.map_comp, arrow_homology_zero_chart, H.map_comp, mapped_two_zero,
    Limits.comp_zero, Limits.zero_comp]

/-- The first-face class map into the triple-doubling cofiber is the original map. -/
def classMap : K.homology 0 ⟶ (homotopyCofiber (arrow ≫ (arrow ≫ arrow))).homology 0 :=
  homologyMap (homotopyCofiber.inr arrow ≫ first arrow (arrow ≫ arrow)) 0

/-- The class map factors through the original two subsequent doubling maps. -/
theorem classMap_factor : classMap =
    homologyMap (arrow ≫ arrow) 0 ≫
      homologyMap (homotopyCofiber.inr (arrow ≫ (arrow ≫ arrow))) 0 := by
  unfold classMap
  rw [inr_first, homologyMap_comp]

/-- The modulo-eight readout of the original unit makes this actual class map nonzero. -/
theorem classMap_nonzero : classMap ≠ 0 := by
  intro h
  have hv : MathlibExtTest.CofiberOctahedralIntegerEightReadout.directClass = 0 := by
    change classMap MathlibExtTest.CofiberOctahedralIntegerEightReadout.unitClass = 0
    rw [h]
    rfl
  exact MathlibExtTest.CofiberOctahedralIntegerEightReadout.directClass_nonzero hv

/-- Tensoring kills that same original nonzero first-face map. -/
theorem tensor_classMap_zero : H.map classMap = 0 := by
  simp only [classMap_factor, homologyMap_comp, H.map_comp,
    tensor_homology_doubling_zero, Limits.zero_comp]

/-- The computed right-exact chart carries its coefficient image to zero in the mapped cofiber. -/
theorem tensor_classMap_native_zero :
    H.map classMap ≫ (bottomIso (arrow ≫ (arrow ≫ arrow))).hom = 0 := by
  rw [tensor_classMap_zero, Limits.zero_comp]

/-- The two original first maps and native associator have the same coefficient readout. -/
theorem tensor_iterated_classMap_zero :
    H.map (homologyMap (homotopyCofiber.inr arrow ≫ first arrow arrow ≫
      first (arrow ≫ arrow) arrow ≫ (associatorIso arrow arrow arrow).hom) 0) ≫
        (bottomIso (arrow ≫ (arrow ≫ arrow))).hom = 0 := by
  rw [first_face]
  exact tensor_classMap_native_zero

/-- The local coefficient map is an isomorphism even though its original class map is nonzero
and its image vanishes. -/
theorem native_local_iso_and_class_loss :
    Nonempty (H.obj ((homotopyCofiber (arrow ≫ (arrow ≫ arrow))).homology 0) ≅
      (homotopyCofiber (FH.map (arrow ≫ (arrow ≫ arrow)))).homology 0) ∧
      classMap ≠ 0 ∧ H.map classMap = 0 :=
  ⟨⟨bottomIso (arrow ≫ (arrow ≫ arrow))⟩, classMap_nonzero, tensor_classMap_zero⟩

/-- The original first-second row remains exact through the computed degree-zero charts. -/
theorem native_tensor_first_second_exact :
    ((ShortComplex.mk (homologyMap (first arrow arrow) 0)
      (homologyMap (second arrow arrow) 0)
      (first_second_homology_zero arrow arrow 0)).map H).Exact :=
  mapped_first_second_exact arrow arrow H 0 (cofiber_zero_outgoing arrow)
    (cofiber_zero_outgoing (arrow ≫ arrow)) (cofiber_zero_outgoing arrow)

/-- The original degree-one vanishing and mapped degree-one nonvanishing accompany the
actual degree-zero comparison. -/
theorem rightExact_bottom_and_nonflat_degree_one :
    Nonempty (H.obj ((homotopyCofiber arrow).homology 0) ≅
      (homotopyCofiber (FH.map arrow)).homology 0) ∧
      IsZero ((homotopyCofiber arrow).homology 1) ∧
      ¬ IsZero ((homotopyCofiber (FH.map arrow)).homology 1) :=
  ⟨⟨bottomIso arrow⟩, original_cofiber_homology_one_zero,
    mapped_cofiber_homology_one_not_isZero⟩

/-- This same tensor functor fails the global left-homology comparison at the next degree. -/
theorem rightExact_bottom_and_failed_higher_comparison :
    Nonempty (H.obj ((homotopyCofiber arrow).homology 0) ≅
      (homotopyCofiber (FH.map arrow)).homology 0) ∧
      ¬ H.PreservesLeftHomologyOf ((homotopyCofiber arrow).sc 1) :=
  ⟨⟨bottomIso arrow⟩, not_preserves_cofiber_degree_one⟩

end MathlibExtTest.CofiberOctahedralRightExactTensorLoss
