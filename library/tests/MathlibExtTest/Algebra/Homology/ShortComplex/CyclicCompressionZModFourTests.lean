/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompressionExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic

/-!
# A torsion cyclic compression under the integer-module forgetful functor

Multiplication by two on ZMod 4 gives three consecutive exact pairs.
The compression has a nonzero quotient class represented by one, whose
image is two. Multiplication by three on the middle object preserves the
identity maps on the endomorphism object. Its compressed comparison is
invertible by the short five lemma and sends one to three.

The native forgetful equivalence from integer modules to abelian groups
transports this sequence, its quotient class and its middle comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.CyclicCompressionFunctor

abbrev M := ModuleCat.of ℤ (ZMod 4)
def two : M ⟶ M := (2 : ℕ) • 𝟙 M
def three : M ⟶ M := (3 : ℕ) • 𝟙 M

theorem two_apply (x : ZMod 4) : two x = (2 : ZMod 4) * x := by
  change (2 : ℕ) • x = _
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

theorem three_apply (x : ZMod 4) : three x = (3 : ZMod 4) * x := by
  change (3 : ℕ) • x = _
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

private theorem two_hom_apply (x : M) : (two.hom x : ZMod 4) = (2 : ZMod 4) * x :=
  two_apply x

private theorem three_hom_apply (x : M) : (three.hom x : ZMod 4) = (3 : ZMod 4) * x :=
  three_apply x

theorem two_sq : two ≫ two = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let a : ZMod 4 := x
  change (two.hom (two.hom a) : ZMod 4) = 0
  have h : (2 : ZMod 4) * 2 = 0 := by decide
  calc
    (two.hom (two.hom a) : ZMod 4) = 2 * (two.hom a : ZMod 4) :=
      two_hom_apply (two.hom a)
    _ = 2 * (2 * a) := congrArg (fun b : ZMod 4 => 2 * b) (two_hom_apply a)
    _ = 0 := by rw [← mul_assoc, h, zero_mul]

theorem two_exact : (ShortComplex.mk two two two_sq).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  apply Submodule.ext
  intro x
  let a : ZMod 4 := x
  change (∃ b : ZMod 4, (two.hom b : ZMod 4) = a) ↔ (two.hom a : ZMod 4) = 0
  have h := (by decide : ∀ a : ZMod 4, (∃ b : ZMod 4, 2 * b = a) ↔ 2 * a = 0) a
  constructor
  · rintro ⟨b, hb⟩
    exact (two_hom_apply a).trans (h.mp ⟨b, (two_hom_apply b).symm.trans hb⟩)
  · intro ha
    obtain ⟨b, hb⟩ := h.mpr ((two_hom_apply a).symm.trans ha)
    exact ⟨b, (two_hom_apply b).trans hb⟩

theorem two_three : two ≫ three = two := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let a : ZMod 4 := x
  change (three.hom (two.hom a) : ZMod 4) = (two.hom a : ZMod 4)
  have h : (3 : ZMod 4) * 2 = 2 := by decide
  calc
    (three.hom (two.hom a) : ZMod 4) = 3 * (two.hom a : ZMod 4) :=
      three_hom_apply (two.hom a)
    _ = 3 * (2 * a) := congrArg (fun b : ZMod 4 => 3 * b) (two_hom_apply a)
    _ = 2 * a := by rw [← mul_assoc, h]
    _ = (two.hom a : ZMod 4) := (two_hom_apply a).symm

theorem three_two : three ≫ two = two := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let a : ZMod 4 := x
  change (two.hom (three.hom a) : ZMod 4) = (two.hom a : ZMod 4)
  have h : (2 : ZMod 4) * 3 = 2 := by decide
  calc
    (two.hom (three.hom a) : ZMod 4) = 2 * (three.hom a : ZMod 4) :=
      two_hom_apply (three.hom a)
    _ = 2 * (3 * a) := congrArg (fun b : ZMod 4 => 2 * b) (three_hom_apply a)
    _ = 2 * a := by rw [← mul_assoc, h]
    _ = (two.hom a : ZMod 4) := (two_hom_apply a).symm

abbrev S := CyclicCompression.compressed two two two two_sq two_sq two_sq
def leftClass : S.X₁ := cokernel.π two (1 : ZMod 4)

theorem leftClass_read : S.f leftClass = (2 : ZMod 4) := by
  let π : M ⟶ S.X₁ := cokernel.π two
  let f : S.X₁ ⟶ M := S.f
  change f.hom (π.hom (1 : ZMod 4)) = (2 : ZMod 4)
  have hcomp : (π ≫ f).hom (1 : ZMod 4) = f.hom (π.hom (1 : ZMod 4)) :=
    ModuleCat.comp_apply π f (1 : ZMod 4)
  have hread : (π ≫ f).hom (1 : ZMod 4) = two.hom (1 : ZMod 4) :=
    congrArg (fun f : M ⟶ M => f.hom (1 : ZMod 4))
      (CyclicCompression.π_comp_f two two two two_sq two_sq two_sq)
  have htwo : two.hom (1 : ZMod 4) = (2 : ZMod 4) := by
    rw [two_hom_apply, mul_one]
  exact Eq.trans (Eq.symm hcomp) (Eq.trans hread htwo)

theorem leftClass_ne_zero : leftClass ≠ 0 := by
  intro h
  have e := leftClass_read
  rw [h, map_zero] at e
  exact (by decide : (0 : ZMod 4) ≠ 2) e

abbrev U : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} :=
  forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
local instance : U.Additive := inferInstance
local instance : PreservesFiniteLimits U := by
  have : U.IsRightAdjoint := U.asEquivalence.symm.toAdjunction.isRightAdjoint
  infer_instance
local instance : PreservesFiniteColimits U := by
  have : U.IsLeftAdjoint := U.asEquivalence.toAdjunction.isLeftAdjoint
  infer_instance

abbrev T := CyclicCompression.compressed (U.map two) (U.map two) (U.map two)
  (by rw [← U.map_comp, two_sq, U.map_zero])
  (by rw [← U.map_comp, two_sq, U.map_zero])
  (by rw [← U.map_comp, two_sq, U.map_zero])
def comparison : S.map U ≅ T :=
  CyclicCompression.mapFunctorIso U two two two two_sq two_sq two_sq
/-- The canonical comparison fixes the original middle value one. -/
theorem comparison_middle_read : comparison.hom.τ₂ (1 : ZMod 4) = (1 : ZMod 4) :=
  congrArg (fun f : U.obj M ⟶ U.obj M => f (1 : ZMod 4))
    (CyclicCompression.mapFunctorIso_middle U two two two two_sq two_sq two_sq)

def targetClass : T.X₁ :=
  comparison.hom.τ₁ (U.map (cokernel.π two) (1 : ZMod 4))

theorem targetClass_read : T.f targetClass = (2 : ZMod 4) := by
  have h := congrArg (fun f : U.obj S.X₁ ⟶ U.obj M =>
    f (U.map (cokernel.π two) (1 : ZMod 4))) comparison.hom.comm₁₂
  change T.f targetClass = S.f leftClass at h
  exact h.trans leftClass_read

theorem targetClass_ne_zero : targetClass ≠ 0 := by
  intro h
  have e := targetClass_read
  rw [h, map_zero] at e
  exact (by decide : (0 : ZMod 4) ≠ 2) e

def rightClass : S.X₃ := S.g (1 : ZMod 4)
theorem rightClass_read : kernel.ι two rightClass = (2 : ZMod 4) := by
  let g : M ⟶ S.X₃ := S.g
  let ι : S.X₃ ⟶ M := kernel.ι two
  change ι.hom (g.hom (1 : ZMod 4)) = (2 : ZMod 4)
  have hcomp : (g ≫ ι).hom (1 : ZMod 4) = ι.hom (g.hom (1 : ZMod 4)) :=
    ModuleCat.comp_apply g ι (1 : ZMod 4)
  have hread : (g ≫ ι).hom (1 : ZMod 4) = two.hom (1 : ZMod 4) :=
    congrArg (fun f : M ⟶ M => f.hom (1 : ZMod 4))
      (CyclicCompression.g_comp_ι two two two two_sq two_sq two_sq)
  have htwo : two.hom (1 : ZMod 4) = (2 : ZMod 4) := by
    rw [two_hom_apply, mul_one]
  exact Eq.trans (Eq.symm hcomp) (Eq.trans hread htwo)

def targetRightClass : T.X₃ := comparison.hom.τ₃ rightClass
theorem targetRightClass_read :
    kernel.ι (U.map two) targetRightClass = (2 : ZMod 4) := by
  have h := congrArg (fun f : U.obj S.X₃ ⟶ U.obj M => f rightClass)
    (CyclicCompression.mapFunctorIso_ι U two two two two_sq two_sq two_sq)
  change kernel.ι (U.map two) targetRightClass = kernel.ι two rightClass at h
  exact h.trans rightClass_read

theorem targetRightClass_ne_zero : targetRightClass ≠ 0 := by
  intro h
  have e := targetRightClass_read
  rw [h, map_zero] at e
  exact (by decide : (0 : ZMod 4) ≠ 2) e

def scalarMap : S ⟶ S :=
  CyclicCompression.map two two two two_sq two_sq two_sq
    two two two two_sq two_sq two_sq (𝟙 M) three
    (by simp only [Category.comp_id, Category.id_comp])
    (by rw [two_three, Category.id_comp])
    (by rw [three_two, Category.comp_id])
def targetScalarMap : T ⟶ T :=
  CyclicCompression.mapFunctorMap U two two two two_sq two_sq two_sq
    two two two two_sq two_sq two_sq (𝟙 M) three
    (by simp only [Category.comp_id, Category.id_comp])
    (by rw [two_three, Category.id_comp])
    (by rw [three_two, Category.comp_id])

theorem transport_square :
    U.mapShortComplex.map scalarMap ≫ comparison.hom =
      comparison.hom ≫ targetScalarMap :=
  CyclicCompression.mapFunctorIso_naturality U two two two two_sq two_sq two_sq
    two two two two_sq two_sq two_sq (𝟙 M) three
    (by simp only [Category.comp_id, Category.id_comp])
    (by rw [two_three, Category.id_comp])
    (by rw [three_two, Category.comp_id])

theorem targetScalarMap_read : targetScalarMap.τ₂ (1 : ZMod 4) = (3 : ZMod 4) := by
  change three (1 : ZMod 4) = 3
  rw [three_apply, mul_one]

theorem targetScalarMap_ne_comparison_middle :
    targetScalarMap.τ₂ (1 : ZMod 4) ≠ comparison.hom.τ₂ (1 : ZMod 4) := by
  intro e
  have h : (3 : ZMod 4) = (1 : ZMod 4) :=
    Eq.trans (Eq.symm targetScalarMap_read) (Eq.trans e comparison_middle_read)
  exact (by decide : (3 : ZMod 4) ≠ 1) h

theorem targetScalarMap_ne_identity : targetScalarMap ≠ 𝟙 T := by
  intro h
  have e := congrArg (fun f : T ⟶ T => f.τ₂ (1 : ZMod 4)) h
  have hid : (𝟙 T : T ⟶ T).τ₂ (1 : ZMod 4) = (1 : ZMod 4) :=
    Eq.trans
      (congrArg (fun f : T.X₂ ⟶ T.X₂ => f (1 : ZMod 4))
        (ShortComplex.id_τ₂ (S := T)))
      (AddCommGrpCat.id_apply T.X₂ (1 : ZMod 4))
  have h31 : (3 : ZMod 4) = (1 : ZMod 4) :=
    Eq.trans (Eq.symm targetScalarMap_read) (Eq.trans e hid)
  exact (by decide : (3 : ZMod 4) ≠ 1) h31

theorem targetScalarMap_middle_isIso : IsIso targetScalarMap.τ₂ := by
  have hT : T.ShortExact :=
    CyclicCompression.shortExact_mapped U two two two two_sq two_sq two_sq
      two_exact two_exact two_exact
  have hcomm : U.map two ≫ U.map (𝟙 M) = U.map (𝟙 M) ≫ U.map two := by
    rw [U.map_id, Category.comp_id, Category.id_comp]
  have : IsIso (U.map (𝟙 M)) := inferInstance
  have : IsIso targetScalarMap.τ₁ := by
    change IsIso (cokernel.map (U.map two) (U.map two) (U.map (𝟙 M)) (U.map (𝟙 M)) hcomm)
    infer_instance
  have : IsIso targetScalarMap.τ₃ := by
    change IsIso (kernel.map (U.map two) (U.map two) (U.map (𝟙 M)) (U.map (𝟙 M)) hcomm)
    infer_instance
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ targetScalarMap hT hT

end MathlibExtTest.CyclicCompressionFunctor
