/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarCokernelActions
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Ordered algebra actions on a two-coordinate integral boundary

The scalar cokernel row for three times the identity on the integer pair has a
positive connecting class represented by the first unit vector. The two matrix
units act in different orders: upper times lower preserves this class, while
lower times upper kills it. A modulo-three two-coordinate detector proves the
surviving class is nonzero. All actions are the native cokernel and kernel maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.ScalarCokernelTwoCoordinateActions

abbrev PairModule : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)
abbrev ResiduePair : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 3 × ZMod 3)

def triplePair : PairModule ⟶ PairModule := (3 : ℤ) • 𝟙 PairModule

lemma triplePair_apply (x : ℤ × ℤ) : triplePair x = (3 * x.1, 3 * x.2) := by
  simp [triplePair, ModuleCat.hom_zsmul, ModuleCat.hom_id,
    LinearMap.zsmul_apply, zsmul_eq_mul]

instance triplePair_mono : Mono triplePair := by
  apply (ModuleCat.mono_iff_injective triplePair).2
  intro x y h
  rw [triplePair_apply, triplePair_apply] at h
  apply Prod.ext
  · have h₁ := congrArg Prod.fst h
    omega
  · have h₂ := congrArg Prod.snd h
    omega

def upperLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.2, 0)
  map_add' x y := by apply Prod.ext <;> rfl
  map_smul' r x := by apply Prod.ext <;> simp

def lowerLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (0, x.1)
  map_add' x y := by apply Prod.ext <;> rfl
  map_smul' r x := by apply Prod.ext <;> simp

def upper : End PairModule := End.of (ModuleCat.ofHom upperLinear)
def lower : End PairModule := End.of (ModuleCat.ofHom lowerLinear)

def unitFirst : PairModule := (1, 0)

lemma upper_lower_unit : (upper * lower).asHom unitFirst = unitFirst := by
  rw [End.mul_asHom]
  rfl

lemma lower_upper_unit : (lower * upper).asHom unitFirst = 0 := by
  rw [End.mul_asHom]
  rfl

abbrev quotientProjection : PairModule ⟶ cokernel triplePair := cokernel.π triplePair

abbrev residueLinear : ℤ →ₗ[ℤ] ZMod 3 := (Int.castAddHom (ZMod 3)).toIntLinearMap

def pairReduction : PairModule ⟶ ResiduePair :=
  ModuleCat.ofHom
    ((residueLinear.comp (LinearMap.fst ℤ ℤ ℤ)).prod
      (residueLinear.comp (LinearMap.snd ℤ ℤ ℤ)))

lemma pairReduction_condition : triplePair ≫ pairReduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change pairReduction (triplePair x) = 0
  rw [triplePair_apply]
  apply Prod.ext <;> simp [pairReduction, residueLinear]

def quotientDetector : cokernel triplePair ⟶ ResiduePair :=
  cokernel.desc triplePair pairReduction pairReduction_condition

lemma quotientDetector_projection (x : PairModule) :
    quotientDetector (quotientProjection x) = pairReduction x :=
  congrArg (fun a : PairModule ⟶ ResiduePair => a x)
    (cokernel.π_desc triplePair pairReduction pairReduction_condition)

lemma quotient_unit_detected : quotientDetector (quotientProjection unitFirst) = (1, 0) := by
  rw [quotientDetector_projection]
  rfl

lemma quotient_unit_ne_zero : quotientProjection unitFirst ≠ 0 := by
  intro h
  have hd := quotient_unit_detected
  rw [h, map_zero] at hd
  exact (by decide : (0 : ZMod 3 × ZMod 3) ≠ (1, 0)) hd

abbrev quotientAction (r : End PairModule) : cokernel triplePair ⟶ cokernel triplePair :=
  (scalarCokernelEndRingHom PairModule 3 r).asHom.τ₃

lemma quotientAction_projection (r : End PairModule) (x : PairModule) :
    quotientAction r (quotientProjection x) = quotientProjection (r.asHom x) :=
  congrArg (fun a : PairModule ⟶ cokernel triplePair => a x)
    (scalarCokernelCoefficient_π PairModule 3 r)

lemma upper_lower_quotient_unit :
    quotientAction (upper * lower) (quotientProjection unitFirst) =
      quotientProjection unitFirst := by
  rw [quotientAction_projection, upper_lower_unit]

lemma lower_upper_quotient_unit :
    quotientAction (lower * upper) (quotientProjection unitFirst) = 0 := by
  rw [quotientAction_projection, lower_upper_unit, map_zero]

lemma quotient_actions_noncommuting :
    quotientAction (upper * lower) ≠ quotientAction (lower * upper) := by
  intro h
  have hv := congrArg (fun a : cokernel triplePair ⟶ cokernel triplePair =>
    a (quotientProjection unitFirst)) h
  rw [upper_lower_quotient_unit, lower_upper_quotient_unit] at hv
  exact quotient_unit_ne_zero hv

abbrev kernelUnit := cokernelSelfSnakeLift triplePair unitFirst
abbrev boundary := cokernelSelfSnakeBoundary triplePair

lemma boundary_unit : boundary kernelUnit = quotientProjection unitFirst :=
  congrArg (fun a : PairModule ⟶ cokernel triplePair => a unitFirst)
    (cokernelSelfSnakeLift_boundary triplePair)

lemma boundary_unit_nonzero : boundary kernelUnit ≠ 0 := by
  rw [boundary_unit]
  exact quotient_unit_ne_zero

/-- The original noncommutative action distinguishes the two ordered boundary readouts. -/
theorem ordered_boundary_readouts :
    quotientAction (upper * lower) (boundary kernelUnit) = quotientProjection unitFirst ∧
      quotientAction (lower * upper) (boundary kernelUnit) = 0 ∧
        quotientProjection unitFirst ≠ 0 := by
  rw [boundary_unit]
  exact ⟨upper_lower_quotient_unit, lower_upper_quotient_unit, quotient_unit_ne_zero⟩

end MathlibExtTest.ScalarCokernelTwoCoordinateActions
