/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.WittLatticeBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.FieldTheory.Finite.Basic

/-!
# A shifted rank-one Witt lattice

Extend `2 W(𝔽₂)` along the diagonal `𝔽₂ → 𝔽₂ × 𝔽₂`. The coordinate span is the entire
lower one-step lattice over the product, not just the image of the diagonal.
-/

noncomputable section

open CategoryTheory MathlibExt.AlgebraicGeometry.WittLatticeFamilies
open MathlibExt.LinearAlgebra.LocalizedLattices
open WantedExt.AlgebraicGeometry.WittLatticeGrassmannian

private abbrev k := ZMod 2
private abbrev sourceRing : PerfectAlgebra 2 :=
  ⟨CommAlgCat.of k k, PerfectRing.bijective_frobenius⟩
private abbrev targetRing : PerfectAlgebra 2 :=
  ⟨CommAlgCat.of k (k × k), PerfectRing.bijective_frobenius⟩
private def diagonal : sourceRing ⟶ targetRing :=
  ObjectProperty.homMk (CommAlgCat.ofHom (Algebra.ofId k (k × k)))

private abbrev A := WittVector 2 k
private abbrev K := Localization.Away (2 : A)
private abbrev B := WittVector 2 (k × k)

private def doubling : (Fin 1 → K) ≃ₗ[K] (Fin 1 → K) :=
  LinearEquiv.smulOfUnit (IsLocalization.Away.algebraMap_isUnit (S := K) (2 : A)).unit

private def doubled := (doubling.restrictScalars A).toLinearMap.comp (standardMap A 2 1)

private lemma doubled_apply (x : Fin 1 → A) (i : Fin 1) :
    doubled x i = algebraMap A K 2 * algebraMap A K (x i) := rfl

private lemma doubled_range : LinearMap.range doubled = lower A 2 1 1 := by
  rw [doubled, LinearMap.range_comp]
  simp only [lower, pow_one, standard]
  rfl

private lemma doubled_upper : LinearMap.range doubled ≤ upper A 2 1 1 := by
  rintro _ ⟨x, rfl⟩
  refine ⟨_, ⟨fun i ↦ (2 : A) * (2 * x i), rfl⟩, ?_⟩
  funext i
  change IsLocalization.Away.invSelf (2 : A) ^ 1 * algebraMap A K (2 * (2 * x i)) = _
  rw [pow_one, map_mul, ← mul_assoc, mul_comm _ (algebraMap A K 2),
    IsLocalization.Away.mul_invSelf, one_mul, map_mul, doubled_apply]

private def shifted : WittLattice 2 sourceRing 1 := by
  have inj : Function.Injective (algebraMap A K) := IsLocalization.injective K
    (powers_le_nonZeroDivisors_of_noZeroDivisors (WittVector.p_ne_zero 2 k))
  let e := LinearEquiv.ofInjective doubled (doubling.injective.comp inj.comp_left)
  let basis := (Pi.basisFun A (Fin 1)).map e
  have hb : IsBaseChange K (standardMap A 2 1) := (IsBaseChange.linearMap A K).finitePow (Fin 1)
  refine { module := LinearMap.range doubled
           finite := Module.Finite.equiv e
           projective := Module.Projective.of_equiv' e
           rank := ?_
           full := ?_
           bounded := ⟨1, doubled_range.ge, doubled_upper⟩ }
  · intro x
    let b := basis.baseChange (Localization.AtPrime x.asIdeal)
    exact ⟨Module.Free.of_basis b, by simpa using Module.finrank_eq_card_basis b⟩
  · have hfull : IsBaseChange K (LinearMap.range doubled).subtype :=
      (IsBaseChange.iff_of_equiv_comm e doubling rfl).mp hb
    exact hfull.equiv.bijective

-- The lower inclusion needs arbitrary target scalars; the upper inclusion computes the images
-- of the source generators and rules out an erroneous enlargement to the standard lattice.
private lemma diagonal_image : ((wittLatticeBaseChange 2 1).map diagonal shifted).module =
    lower B 2 1 1 := by
  let changeBase := wittLatticeBaseChange 2 1
  apply le_antisymm
  · rw [changeBase.image]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (show x.val ∈ LinearMap.range doubled from x.property)
    refine ⟨_, ⟨fun i ↦ WittVector.map diagonal.hom.hom.toRingHom (v i), rfl⟩, ?_⟩
    funext i
    rw [← hv]
    change algebraMap B _ 2 ^ 1 * algebraMap B _ (WittVector.map diagonal.hom.hom.toRingHom (v i)) =
      fractionMap 2 diagonal (doubled v i)
    simp only [pow_one, doubled_apply, map_mul, map_ofNat]
    congr 1
    symm
    unfold fractionMap Localization.awayLift
    apply IsLocalization.Away.lift_eq
  · exact (changeBase.bounded diagonal shifted 1 ⟨doubled_range.ge, doubled_upper⟩).1

example : (fun _ : Fin 1 ↦ 1) ∉ ((wittLatticeBaseChange 2 1).map diagonal shifted).module := by
  rw [diagonal_image]
  rintro ⟨_, ⟨v, rfl⟩, hv⟩
  let D := Localization.Away (2 : B)
  have hp : (2 : B) ∈ nonZeroDivisors B :=
    mem_nonZeroDivisors_iff_right.mpr (WittVector.eq_zero_of_p_mul_eq_zero (p := 2))
  have inj := IsLocalization.injective D (Submonoid.powers_le.mpr hp)
  have h : (2 : B) * v 0 = 1 := inj (by
    have h₀ := congrFun hv 0
    change algebraMap B D 2 ^ 1 * algebraMap B D (v 0) = 1 at h₀
    simpa only [map_mul, map_one, pow_one] using h₀)
  have hc := congrArg (WittVector.constantCoeff : B →+* k × k) h
  simp only [map_mul, map_ofNat, map_one, show (2 : k × k) = 0 from CharP.cast_eq_zero _ 2,
    zero_mul, zero_ne_one] at hc
