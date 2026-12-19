/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.ModuleClasses
public import Mathlib.Tactic

/-!
# Integral matrix realizations and nonzero representative obstructions

On the free integer module of rank two, use the Jordan-type matrix
[[2,1],[0,2]], twice the identity, and the identity. Each map is injective
over the integers, so the original joint kernel is zero. Their actual
mixed realizations still have nonzero representative-obstruction classes.
The basis vectors provide concrete controls for coefficient-unit loss.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MixedComplex.EndomorphismRealization.IntegralMatrices

/-- The rank-two free integer module. -/
abbrev V : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)

/-- The first basis vector. -/
def first : V := (1, 0)

/-- The second basis vector. -/
def second : V := (0, 1)

/-- The integral matrix [[2,1],[0,2]]. -/
def jordan : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (2 * x.1 + x.2, 2 * x.2)
    map_add' := by
      rintro ⟨x, y⟩ ⟨x', y'⟩
      apply Prod.ext
      · change 2 * (x + x') + (y + y') = (2 * x + y) + (2 * x' + y')
        ring
      · change 2 * (y + y') = 2 * y + 2 * y'
        ring
    map_smul' := by
      intro r x
      apply Prod.ext
      · change 2 * (r * x.1) + r * x.2 = r * (2 * x.1 + x.2)
        ring
      · change 2 * (r * x.2) = r * (2 * x.2)
        ring }

/-- The matrix2I as the sum of two identity maps. -/
def twice : V ⟶ V := 𝟙 V + 𝟙 V

/-- The identity matrix. -/
def identity : V ⟶ V := 𝟙 V

/-- The Jordan map has its stated coordinate formula. -/
@[simp]
lemma jordan_apply (x : V) : jordan x = (2 * x.1 + x.2, 2 * x.2) :=
  rfl

/-- Twice the identity doubles each coordinate. -/
@[simp]
lemma twice_apply (x : V) : twice x = (x.1 + x.1, x.2 + x.2) :=
  rfl

/-- The identity matrix fixes each vector. -/
@[simp]
lemma identity_apply (x : V) : identity x = x :=
  rfl

/-- The Jordan matrix is injective over the integers. -/
lemma jordan_injective : Function.Injective jordan := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h₂ := congrArg Prod.snd h
  change 2 * y = 2 * y' at h₂
  have hy : y = y' := by omega
  have h₁ := congrArg Prod.fst h
  change 2 * x + y = 2 * x' + y' at h₁
  apply Prod.ext
  · change x = x'
    omega
  · exact hy

/-- Twice the identity is injective over the integers. -/
lemma twice_injective : Function.Injective twice := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change x + x = x' + x' at h₁
  change y + y = y' + y' at h₂
  apply Prod.ext <;> omega

/-- The original Jordan morphism is monic. -/
instance jordan_mono : Mono jordan :=
  (ModuleCat.mono_iff_injective jordan).mpr jordan_injective

/-- The original doubled identity is monic. -/
instance twice_mono : Mono twice :=
  (ModuleCat.mono_iff_injective twice).mpr twice_injective

/-- The original identity matrix is monic. -/
instance identity_mono : Mono identity := by
  change Mono (𝟙 V)
  infer_instance

/-- The first Jordan image is the nonzero vector(2,0). -/
@[simp]
lemma jordan_first : jordan first = (2, 0) := by
  norm_num [first, jordan_apply]

/-- The second Jordan image is the nonzero vector(1,2). -/
@[simp]
lemma jordan_second : jordan second = (1, 2) := by
  norm_num [second, jordan_apply]

/-- The first doubled-identity image is(2,0). -/
@[simp]
lemma twice_first : twice first = (2, 0) := by
  norm_num [first, twice_apply]

/-- The second doubled-identity image is(0,2). -/
@[simp]
lemma twice_second : twice second = (0, 2) := by
  norm_num [second, twice_apply]

/-- The first vector has a nonzero Jordan image. -/
lemma jordan_first_ne_zero : jordan first ≠ 0 := by
  rw [jordan_first]
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁

/-- The second vector has a nonzero Jordan image. -/
lemma jordan_second_ne_zero : jordan second ≠ 0 := by
  rw [jordan_second]
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁

/-- The first vector has a nonzero doubled-identity image. -/
lemma twice_first_ne_zero : twice first ≠ 0 := by
  rw [twice_first]
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁

/-- Both Jordan basis classes have genuine nonzero representative obstructions. -/
lemma jordan_obstruction_first_ne_zero : obstructionClass V jordan first ≠ 0 := by
  intro h
  exact jordan_first_ne_zero ((obstructionClass_eq_zero_iff V jordan first).mp h)

/-- The second Jordan class also has a nonzero representative obstruction. -/
lemma jordan_obstruction_second_ne_zero : obstructionClass V jordan second ≠ 0 := by
  intro h
  exact jordan_second_ne_zero ((obstructionClass_eq_zero_iff V jordan second).mp h)

/-- The doubled-identity first class has a genuine nonzero representative obstruction. -/
lemma twice_obstruction_first_ne_zero : obstructionClass V twice first ≠ 0 := by
  intro h
  exact twice_first_ne_zero ((obstructionClass_eq_zero_iff V twice first).mp h)

/-- The first Jordan class has no jointly closed representative. -/
lemma jordan_first_not_representable :
    ¬ JointlyRepresentable (mixed V jordan) 0 (representativeClass V jordan first) := by
  intro h
  exact jordan_first_ne_zero ((representativeClass_iff V jordan first).mp h)

/-- The second Jordan class has no jointly closed representative. -/
lemma jordan_second_not_representable :
    ¬ JointlyRepresentable (mixed V jordan) 0 (representativeClass V jordan second) := by
  intro h
  exact jordan_second_ne_zero ((representativeClass_iff V jordan second).mp h)

/-- A monic original endomorphism has zero native kernel inclusion. -/
lemma kernel_ι_eq_zero_of_mono {X : ModuleCat ℤ} (d : X ⟶ X) [Mono d] :
    kernel.ι d = 0 := by
  apply (cancel_mono d).1
  rw [kernel.condition, zero_comp]

/-- Hence the actual original Jordan joint-cycle inclusion is zero. -/
lemma jordan_joint_inclusion_zero : kernel.ι (jointCyclesArrow (mixed V jordan) 0) = 0 := by
  rw [← jointKernelZeroIso_hom_ι, kernel_ι_eq_zero_of_mono, comp_zero]

/-- The actual original doubled-identity joint-cycle inclusion is zero. -/
lemma twice_joint_inclusion_zero : kernel.ι (jointCyclesArrow (mixed V twice) 0) = 0 := by
  rw [← jointKernelZeroIso_hom_ι, kernel_ι_eq_zero_of_mono, comp_zero]

end MixedComplex.EndomorphismRealization.IntegralMatrices
