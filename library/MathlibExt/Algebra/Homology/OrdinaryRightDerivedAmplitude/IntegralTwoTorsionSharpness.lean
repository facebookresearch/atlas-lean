/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.IntegralTwoTorsion
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# The integral dimension-one amplitude bound is necessary

The actual injective resolution of the integral rank-one object gives a
short exact sequence of complexes: its two-torsion kernel, the resolution,
and multiplication by two. If the first mapped cohomology vanished, the
native homology sequence would make multiplication by two surjective on
degree-zero integral cohomology. The original augmentation identifies that
object with ℤ, where `2y = 1` is impossible.
This yields nonzero ordinary R¹ and an actual injective complex attaining
the upper bound, without assuming a model cohomology outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex
open HomologicalComplex.HomologySequence
open CategoryTheory.Functor.OrdinaryRightDerivedDimension

namespace ModuleCat.OrdinaryRightDerivedAmplitude

private lemma coefficientComplex_multiplyTwo (J : CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    (coefficientComplexSequence (ShortComplex.kernelSequence multiplyTwo) J).g =
      (2 : ℤ) • 𝟙 (((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj J) := by
  apply HomologicalComplex.hom_ext
  intro n
  change multiplyTwo.app (J.X n) = (2 : ℤ) • 𝟙 (J.X n)
  rfl

/-- Every actual injective resolution of ℤ detects a nonzero first
cohomology class after the two-torsion coefficient functor is applied. -/
lemma twoTorsion_resolution_homology_one_not_isZero
    (I : InjectiveResolution (ModuleCat.of ℤ ℤ)) :
    ¬ IsZero (((twoTorsion.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex).homology 1) := by
  intro h₁
  let S := coefficientComplexSequence (ShortComplex.kernelSequence multiplyTwo) I.cocomplex
  have hS : S.ShortExact := coefficientComplexSequence_shortExact
    (ShortComplex.kernelSequence multiplyTwo)
    (Functor.kernelCoefficient_sequence_shortExact multiplyTwo multiplyTwo_epi_injective)
    I.cocomplex
  have hδ : hS.δ 0 1 rfl = 0 := h₁.eq_of_tgt _ _
  let T : ShortComplex (ModuleCat.{0} ℤ) :=
    ShortComplex.mk (homologyMap S.g 0) (hS.δ 0 1 rfl) (hS.comp_δ 0 1 rfl)
  have hT : T.Exact := hS.homology_exact₃ 0 1 rfl
  have hEpi : Epi (homologyMap S.g 0) := (ShortComplex.exact_iff_epi (S := T) hδ).1 hT
  have hg : homologyMap S.g 0 = (2 : ℤ) • 𝟙 (S.X₂.homology 0) := by
    rw [coefficientComplex_multiplyTwo]
    change (homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 0).map
      ((2 : ℤ) • 𝟙 S.X₂) = _
    rw [Functor.map_zsmul, Functor.map_id]
  rw [hg] at hEpi
  letI : Epi ((2 : ℤ) • 𝟙 (S.X₂.homology 0)) := hEpi
  let e : ModuleCat.of ℤ ℤ ≅ S.X₂.homology 0 :=
    (singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (ModuleCat.of ℤ ℤ)).symm ≪≫
      asIso (homologyMap I.ι 0) ≪≫
        (homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 0).mapIso
          ((Functor.mapHomologicalComplexIdIso (ModuleCat.{0} ℤ)
            (ComplexShape.up ℕ)).app I.cocomplex).symm
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
    ((2 : ℤ) • 𝟙 (S.X₂.homology 0))).1 inferInstance (e.hom (1 : ℤ))
  change (2 : ℤ) • y = e.hom (1 : ℤ) at hy
  have hodd : (2 : ℤ) * e.inv y = 1 := by
    calc
      _ = e.inv ((2 : ℤ) • y) := by
        simpa only [zsmul_eq_mul] using (e.inv.hom.map_smul (2 : ℤ) y).symm
      _ = e.inv (e.hom (1 : ℤ)) := by rw [hy]
      _ = 1 := by
        have h := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f 1)
          e.hom_inv_id
        simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using h
  omega

/-- The native ordinary first right-derived functor of integral
two-torsion is nonzero on the rank-one integral object. -/
lemma twoTorsion_rightDerived_one_integer_not_isZero :
    ¬ IsZero ((twoTorsion.rightDerived 1).obj (ModuleCat.of ℤ ℤ)) := by
  intro h
  let I : InjectiveResolution (ModuleCat.of ℤ ℤ) :=
    Classical.choice (HasInjectiveResolution.out (Z := ModuleCat.of ℤ ℤ))
  exact twoTorsion_resolution_homology_one_not_isZero I
    (h.of_iso (I.isoRightDerivedObj twoTorsion 1).symm)

/-- Ordinary dimension zero is false for the same concrete coefficient
whose dimension-one upper bound was proved from the actual kernel sequence. -/
lemma twoTorsion_not_dimensionLE_zero :
    ¬ twoTorsion.HasOrdinaryRightDerivedDimensionLE 0 := by
  intro h
  exact twoTorsion_rightDerived_one_integer_not_isZero (h.next_isZero (ModuleCat.of ℤ ℤ))

/-- The actual integer extension of an injective resolution is bounded
in cohomology above zero and has mapped cohomology zero above degree one. -/
lemma twoTorsion_integerInjectiveModel_upper
    (I : InjectiveResolution (ModuleCat.of ℤ ℤ)) (n : ℤ) (hn : 1 < n) :
    IsZero (((twoTorsion.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      I.cochainComplex).homology n) := by
  apply twoTorsion.mappedInjectiveComplex_upper_isZero twoTorsion_dimensionLE_one
    I.cochainComplex 0 _ n
  · intro j hj
    exact CochainComplex.isZero_of_isLE (K := I.cochainComplex) 0 j hj
  · simpa using hn

/-- The preceding actual integer injective model attains the bound:
its first mapped cohomology is nonzero. -/
lemma twoTorsion_integerInjectiveModel_one_not_isZero
    (I : InjectiveResolution (ModuleCat.of ℤ ℤ)) :
    ¬ IsZero (((twoTorsion.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      I.cochainComplex).homology 1) := by
  intro h₁
  let J := I.cochainComplex
  have hJ : ∀ j : ℤ, 0 < j → IsZero (J.homology j) :=
    fun j hj => CochainComplex.isZero_of_isLE (K := J) 0 j hj
  have hzero : J.d (-1) 0 = 0 :=
    (CochainComplex.isZero_of_isStrictlyGE (K := J) 0 (-1) (by omega)).eq_of_src _ _
  let e : J.cycles 0 ≅ ModuleCat.of ℤ ℤ :=
    J.isoHomologyπ (-1) 0 (by simp) hzero ≪≫
      (asIso (homologyMap I.ι' 0)).symm ≪≫
      singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)
  have h := h₁.of_iso
    (CochainComplex.OrdinaryRightDerivedAmplitude.rightDerivedCycleTailIso
      twoTorsion J 0 hJ 0 le_rfl 0)
  exact twoTorsion_rightDerived_one_integer_not_isZero
    (h.of_iso ((twoTorsion.rightDerived 1).mapIso e).symm)

end ModuleCat.OrdinaryRightDerivedAmplitude
