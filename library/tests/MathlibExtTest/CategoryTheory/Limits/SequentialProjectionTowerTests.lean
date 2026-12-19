/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialConstantImage
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A residue projection tower with a nonzero discarded summand

Every term is the direct sum of the groups of orders three and two.
The bonding map retains the first summand and kills the second. The
constant-image construction computes the original limit and proves
vanishing of its first derived limit, although the bonding maps are
neither zero nor identities, monomorphisms, or epimorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace SequentialProjectionTowerTests

abbrev retained : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 3)

abbrev discarded : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

def projection : retained ⊞ discarded ⟶ retained ⊞ discarded :=
  biprod.fst ≫ biprod.inl

def tower : ℕᵒᵖ ⥤ ModuleCat ℤ :=
  Functor.ofOpSequence (X := fun _ => retained ⊞ discarded) (fun _ => projection)

def coaugmentation : (Functor.const ℕᵒᵖ).obj retained ⟶ tower :=
  NatTrans.ofOpSequence (fun _ => biprod.inl) (fun n => by
    simp [tower, projection, ← Category.assoc, biprod.inl_fst])

theorem coaugmentation_mono (n : ℕ) : Mono (coaugmentation.app (op n)) := by
  change Mono (biprod.inl : retained ⟶ retained ⊞ discarded)
  infer_instance

theorem bonding_cokernel_zero (n : ℕ) :
    tower.map (homOfLE (Nat.le_succ n)).op ≫
      cokernel.π (coaugmentation.app (op n)) = 0 := by
  change tower.map (homOfLE (Nat.le_succ n)).op ≫
    cokernel.π (biprod.inl : retained ⟶ retained ⊞ discarded) = 0
  simp only [tower, Functor.ofOpSequence_map_homOfLE_succ]
  rw [projection, Category.assoc, cokernel.condition, comp_zero]

theorem original_factor (n : ℕ) :
    constantImageFactor coaugmentation coaugmentation_mono bonding_cokernel_zero n =
      (biprod.fst : retained ⊞ discarded ⟶ retained) := by
  letI := coaugmentation_mono n
  apply (cancel_mono (coaugmentation.app (op n))).1
  rw [constantImageFactor_comp]
  change tower.map (homOfLE (Nat.le_succ n)).op =
    (biprod.fst : retained ⊞ discarded ⟶ retained) ≫ biprod.inl
  simp [tower, projection]

def originalLimit : IsLimit (Cone.mk retained coaugmentation) :=
  isLimit_of_constantImage coaugmentation coaugmentation_mono bonding_cokernel_zero

theorem original_limOne_zero : IsZero (sequentialLimOne tower) :=
  isZero_sequentialLimOne_of_constantImage
    coaugmentation coaugmentation_mono bonding_cokernel_zero

theorem original_difference_split :
    constantImageDifferenceSection coaugmentation coaugmentation_mono bonding_cokernel_zero ≫
      sequentialDifference tower = 𝟙 _ :=
  constantImageDifferenceSection_comp_difference
    coaugmentation coaugmentation_mono bonding_cokernel_zero

theorem retained_identity_ne_zero : (𝟙 retained : retained ⟶ retained) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : retained ⟶ retained => f.hom (1 : ZMod 3)) h
  change (1 : ZMod 3) = 0 at h1
  norm_num at h1

theorem discarded_identity_ne_zero : (𝟙 discarded : discarded ⟶ discarded) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : discarded ⟶ discarded => f.hom (1 : ZMod 2)) h
  change (1 : ZMod 2) = 0 at h1
  norm_num at h1

theorem projection_ne_zero : projection ≠ 0 := by
  intro h
  apply retained_identity_ne_zero
  have hc := congrArg
    (fun f => (biprod.inl : retained ⟶ retained ⊞ discarded) ≫ f ≫ biprod.fst) h
  simpa [projection, ← Category.assoc, biprod.inl_fst] using hc

theorem projection_ne_identity : projection ≠ 𝟙 (retained ⊞ discarded) := by
  intro h
  apply discarded_identity_ne_zero
  have hc := congrArg
    (fun f => (biprod.inr : discarded ⟶ retained ⊞ discarded) ≫ f ≫ biprod.snd) h
  simpa [projection, ← Category.assoc, biprod.inr_fst, biprod.inr_snd] using hc.symm

theorem projection_not_mono : ¬ Mono projection := by
  intro h
  letI := h
  have hzero : (biprod.inr : discarded ⟶ retained ⊞ discarded) = 0 := by
    apply (cancel_mono projection).1
    simp [projection, ← Category.assoc, biprod.inr_fst]
  apply discarded_identity_ne_zero
  have hc := congrArg (fun f => f ≫ (biprod.snd : retained ⊞ discarded ⟶ discarded)) hzero
  simpa [biprod.inr_snd] using hc

theorem projection_not_epi : ¬ Epi projection := by
  intro h
  letI := h
  have hzero : (biprod.snd : retained ⊞ discarded ⟶ discarded) = 0 := by
    apply (cancel_epi projection).1
    simp [projection, Category.assoc, biprod.inl_snd]
  apply discarded_identity_ne_zero
  have hc := congrArg (fun f => (biprod.inr : discarded ⟶ retained ⊞ discarded) ≫ f) hzero
  simpa [biprod.inr_snd] using hc

end SequentialProjectionTowerTests
