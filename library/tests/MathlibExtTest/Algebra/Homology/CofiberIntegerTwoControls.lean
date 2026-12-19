/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.SingleArrow
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Integer doubling and a nonsplit cofiber sequence

The map \(2:\mathbb Z\to\mathbb Z\) is monic and not epi. Its
single-complex cofiber has zero degree-one homology, but its degree-zero
class of one is nonzero, detected by parity. The target inclusion in its
cofiber sequence has no chain retraction, despite degreewise split terms.
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace MathlibExtTest.CofiberIntegerTwoControls

/-- The integer coefficient point. -/
abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- Integer doubling is the sum of two identity morphisms. -/
def doubling : Z ⟶ Z := 𝟙 Z + 𝟙 Z

/-- The degree-zero single integer complex. -/
abbrev integerSingle : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj Z

/-- The chain map induced by integer doubling. -/
def singleDoubling : integerSingle ⟶ integerSingle :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).map doubling

/-- The integer doubling map is injective. -/
instance doubling_mono : Mono doubling := by
  apply (ModuleCat.mono_iff_injective doubling).mpr
  intro x y h
  change x + x = y + y at h
  omega

/-- The integer doubling map cannot reach one. -/
lemma doubling_not_epi : ¬ Epi doubling := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective doubling).mp h (1 : ℤ)
  change x + x = 1 at hx
  omega

/-- Doubling is not the zero morphism. -/
lemma doubling_ne_zero : doubling ≠ 0 := by
  intro h
  have h' := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) h
  change (1 : ℤ) + 1 = 0 at h'
  omega

/-- The actual kernel of integer doubling is zero. -/
lemma doubling_kernel_isZero : IsZero (kernel doubling) := isZero_kernel_of_mono doubling

/-- The actual cokernel of integer doubling is nonzero. -/
lemma doubling_cokernel_not_isZero : ¬ IsZero (cokernel doubling) := by
  intro h
  exact doubling_not_epi (Abelian.epi_of_cokernel_π_eq_zero doubling (h.eq_of_tgt _ _))

/-- Integer doubling has no degree-one cofiber homology. -/
lemma cofiber_homology_one_isZero : IsZero ((homotopyCofiber singleDoubling).homology 1) :=
  cofiberSingle_isZero_one_of_mono doubling

/-- The degree-zero cofiber homology object is genuinely nonzero. -/
lemma cofiber_homology_zero_not_isZero :
    ¬ IsZero ((homotopyCofiber singleDoubling).homology 0) :=
  cofiberSingle_not_isZero_zero_of_cokernel doubling doubling_cokernel_not_isZero

/-- Reduction modulo two is a morphism of integer modules. -/
def parity : Z ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- Parity kills integer doubling. -/
lemma doubling_parity : doubling ≫ parity = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((x + x : ℤ) : ZMod 2) = 0
  have hz : ∀ z : ZMod 2, z + z = 0 := by decide
  simpa only [Int.cast_add] using hz (x : ZMod 2)

/-- The homology functional induced by parity kills the single doubling map. -/
lemma homology_doubling_parity :
    homologyMap singleDoubling 0 ≫
      ((singleObjHomologySelfIso (ComplexShape.down ℤ) 0 Z).hom ≫ parity) = 0 := by
  rw [← Category.assoc, singleObjHomologySelfIso_hom_naturality]
  simp only [Category.assoc, doubling_parity, comp_zero]

/-- Parity descends through the homology cokernel of the single doubling map. -/
def homologyCokernelParity :
    cokernel (homologyMap singleDoubling 0) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  cokernel.desc (homologyMap singleDoubling 0)
    ((singleObjHomologySelfIso (ComplexShape.down ℤ) 0 Z).hom ≫ parity)
    homology_doubling_parity

/-- The cokernel inclusion is invertible because preceding single homology is zero. -/
instance cokernelInclusion_isIso :
    IsIso (cofiberHomologyCokernelInclusion singleDoubling 0) := by
  have hA := isZero_single_obj_homology (ComplexShape.down ℤ) 0 Z (-1) (by decide)
  haveI : IsIso (homologyMap singleDoubling (-1)) := hA.isIso hA _
  exact cofiberHomologyCokernelInclusion_isIso_of_mono singleDoubling 0

/-- The actual cofiber homology parity functional is computed through its cokernel chart. -/
def cofiberParity : (homotopyCofiber singleDoubling).homology 0 ⟶
    ModuleCat.of ℤ (ZMod 2) :=
  inv (cofiberHomologyCokernelInclusion singleDoubling 0) ≫ homologyCokernelParity

/-- Target homology followed by cofiber parity is ordinary parity. -/
lemma cofiberParity_fac :
    homologyMap (cofiberInr singleDoubling) 0 ≫ cofiberParity =
      (singleObjHomologySelfIso (ComplexShape.down ℤ) 0 Z).hom ≫ parity := by
  rw [← cofiberHomologyCokernelInclusion_fac]
  simp only [cofiberParity, Category.assoc, IsIso.hom_inv_id_assoc,
    homologyCokernelParity, cokernel.π_desc]

/-- The cycle class of one uses target inclusion into actual cofiber homology. -/
def classOne : (homotopyCofiber singleDoubling).homology 0 :=
  ((singleObjHomologySelfIso (ComplexShape.down ℤ) 0 Z).inv ≫
    homologyMap (cofiberInr singleDoubling) 0) (1 : ℤ)

/-- The nonzero class is detected by the value one of parity. -/
lemma cofiberParity_classOne : cofiberParity classOne = (1 : ZMod 2) := by
  have h : ((singleObjHomologySelfIso (ComplexShape.down ℤ) 0 Z).inv ≫
      homologyMap (cofiberInr singleDoubling) 0) ≫ cofiberParity = parity := by
    rw [Category.assoc, cofiberParity_fac, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  change (((singleObjHomologySelfIso (ComplexShape.down ℤ) 0 Z).inv ≫
    homologyMap (cofiberInr singleDoubling) 0) ≫ cofiberParity) (1 : ℤ) = (1 : ZMod 2)
  rw [h]
  rfl

/-- The degree-zero class of one is not merely a nonzero abstract object. -/
lemma classOne_ne_zero : classOne ≠ 0 := by
  intro h
  have h' := congrArg cofiberParity h
  rw [cofiberParity_classOne] at h'
  have hz : cofiberParity (0 : (homotopyCofiber singleDoubling).homology 0) = 0 := map_zero _
  rw [hz] at h'
  exact (by decide : (1 : ZMod 2) ≠ 0) h'

/-- No chain map retracts target inclusion, although the cofiber sequence splits degreewise. -/
lemma no_target_chain_retraction
    (r : homotopyCofiber singleDoubling ⟶ integerSingle) :
    cofiberInr singleDoubling ≫ r ≠ 𝟙 integerSingle := by
  intro hr
  have hc : (singleDoubling ≫ homotopyCofiber.inr singleDoubling) ≫ r = singleDoubling := by
    rw [Category.assoc]
    change singleDoubling ≫ (cofiberInr singleDoubling ≫ r) = singleDoubling
    rw [hr, Category.comp_id]
  let h := (homotopyCofiber.inrCompHomotopy singleDoubling
    (by intro j; exact ⟨j + 1, by simp only [ComplexShape.down_Rel]⟩)).compRight r
  have he := h.comm (0 : ℤ)
  rw [hc] at he
  have hz : singleDoubling.f 0 = 0 := by
    simpa only [HomologicalComplex.dNext, HomologicalComplex.prevD,
      integerSingle, HomologicalComplex.single_obj_d, zero_comp, comp_zero,
      HomologicalComplex.zero_f, zero_add, add_zero] using he
  have hd : doubling = 0 := by
    simpa [singleDoubling, single_map_f_self, singleObjXSelf] using hz
  exact doubling_ne_zero hd

/-- The full cofiber sequence is short exact even though its target inclusion cannot split. -/
lemma cofiber_sequence_shortExact : (cofiberSequence singleDoubling).ShortExact :=
  cofiberSequence_shortExact singleDoubling

/-- The integer cofiber sequence has no splitting in the category of chain complexes. -/
lemma cofiber_sequence_not_split : ¬ Nonempty (cofiberSequence singleDoubling).Splitting := by
  rintro ⟨s⟩
  exact no_target_chain_retraction s.r s.f_r

end MathlibExtTest.CofiberIntegerTwoControls
