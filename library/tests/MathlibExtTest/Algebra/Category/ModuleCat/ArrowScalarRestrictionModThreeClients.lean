/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowQuotientScalarRestriction
public import Mathlib.Data.ZMod.Basic

/-!
# Noninvertible scalar restriction on original mod-three arrow classes

The ring homomorphism Z → ZMod 3 is not injective. On the original
ZMod 3 module, multiplication by two gives an actual arrow whose quotient
chart reads two on the preformed class of one. The earned scalar-restriction
comparison preserves that target reader.

The nonidentity scalar-two arrow square doubles the original source class.
Its restricted target reader is one rather than two or zero, and the
coefficient comparison gives the same value along its other naturality route.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace MathlibExtTest.ModuleArrowScalarRestriction

abbrev S := ZMod 3
def σ : ℤ →+* S := Int.castRingHom S
abbrev M : ModuleCat.{0} S := ModuleCat.of S S
abbrev F : ModuleCat.{0} S ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars σ

def fMorph : M ⟶ M := (2 : ℕ) • 𝟙 M
def f : Arrow (ModuleCat.{0} S) := Arrow.mk fMorph
def α : f ⟶ f := Arrow.homMk fMorph fMorph (by rfl)

def originalClass :
    (ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj (F.mapArrow.obj f) :=
  (F.map fMorph).hom.ker.mkQ 1

def targetClassReader :
    F.obj ((ModuleCat.actualArrowKernelQuotientFunctor S).obj f) ⟶ F.obj M :=
  F.map ((ModuleCat.actualArrowKernelQuotientRangeIso S).app f).hom ≫
    F.map ((ModuleCat.actualArrowRangeInclusion S).app f)

def restrictedTargetReader :
    (ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj (F.mapArrow.obj f) ⟶ F.obj M :=
  ((ModuleCat.actualArrowKernelQuotientRestrictScalarsIso σ).app f).hom ≫ targetClassReader

/-- **The scalar-restriction map is genuinely noninvertible.**
For $\sigma:\mathbb Z\to\mathbb Z/3$, one has $\sigma(3)=\sigma(0)$
with $3\ne0$, so the native restriction comparison uses a noninjective ring map.

Source: derived here.
-/
theorem sigma_not_injective : ¬ Function.Injective σ := by
  intro h
  have he : σ 3 = σ 0 := by decide
  exact (by decide : (3 : ℤ) ≠ 0) (h he)

/-- **The original restricted quotient reader is the actual arrow value on every class.**
For the original arrow $f(x)=2x$ on $\mathbb Z/3$, viewed over $\mathbb Z$
through $\sigma$, the earned quotient comparison and native target reader
send $[x]$ to the actual $(Ff)(x)$.

Source: derived here.
-/
theorem restrictedTargetReader_mk (x : F.obj M) :
    restrictedTargetReader.hom ((F.map fMorph).hom.ker.mkQ x) =
      (F.map fMorph).hom x := by
  rw [restrictedTargetReader, targetClassReader,
    ModuleCat.actualArrowKernelQuotientRestrictScalarsIso_hom_target_reader]
  change (((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app
    (F.mapArrow.obj f)).hom.hom ((F.map fMorph).hom.ker.mkQ x) : F.obj M) = _
  exact ModuleCat.actualArrowKernelQuotientRangeIso_hom_mk_coe ℤ (F.mapArrow.obj f) x

/-- **The native scalar-restriction quotient comparison reads the original nonzero value two.**
The class of $1$ is formed before the comparison. Its actual target reader
has value $2\in\mathbb Z/3$, so the comparison is tested on nonzero data.

Source: derived here.
-/
theorem restricted_original_one_value :
    restrictedTargetReader.hom originalClass = (2 : S) := by
  rw [originalClass, restrictedTargetReader_mk]
  rw [ModuleCat.restrictScalars.map_apply]
  simp only [fMorph, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.nsmul_apply, LinearMap.id_apply]
  decide

/-- **The preformed original quotient class is nonzero.**
For the actual restricted arrow $Ff$, the original class $[1]$ cannot be zero,
because its derived native target reader has nonzero value $2\in\mathbb Z/3$.

Source: derived here.
-/
theorem restricted_original_class_nonzero : originalClass ≠ 0 := by
  intro hz
  have he := restricted_original_one_value
  rw [hz, map_zero] at he
  exact (by decide : (0 : S) ≠ 2) he

/-- **The nonidentity actual arrow square changes the target value from two to one.**
Let $\alpha:f\to f$ have source and target maps $x\mapsto2x$ over $\mathbb Z/3$.
Its restricted quotient transport sends the original class to a class whose
actual target reader is $2(2\cdot1)=1$, distinguishing it from zero and the original value.

Source: derived here.
-/
theorem restricted_coefficient_two_value :
    restrictedTargetReader.hom
      (((ModuleCat.actualArrowKernelQuotientFunctor ℤ).map (F.mapArrow.map α)).hom
        originalClass) = (1 : S) := by
  rw [originalClass, ModuleCat.actualArrowKernelQuotientFunctor_map_mk,
    restrictedTargetReader_mk]
  change (F.map fMorph).hom ((F.map fMorph).hom (1 : F.obj M)) = (1 : S)
  rw [ModuleCat.restrictScalars.map_apply, ModuleCat.restrictScalars.map_apply]
  simp only [fMorph, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.nsmul_apply, LinearMap.id_apply]
  decide

/-- **Both actual scalar-restriction coefficient routes read one on the original class.**
For the same nonidentity $\alpha$ and preformed class $[1]$, first applying the
native quotient comparison and then $F$ of the original quotient coefficient map
has the same target-reader value $1$ as the restricted quotient transport route.
The equality is derived from naturality of the earned comparison.

Source: derived here.
-/
theorem other_coefficient_route_value :
    targetClassReader.hom
      ((F.map ((ModuleCat.actualArrowKernelQuotientFunctor S).map α)).hom
        (((ModuleCat.actualArrowKernelQuotientRestrictScalarsIso σ).app f).hom.hom
          originalClass)) = (1 : S) := by
  have hs := ModuleCat.actualArrowKernelQuotientRestrictScalarsIso_naturality σ α
  have hv := congrArg
    (fun q : (ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj (F.mapArrow.obj f) ⟶
      F.obj ((ModuleCat.actualArrowKernelQuotientFunctor S).obj f) =>
        targetClassReader.hom (q.hom originalClass)) hs
  change restrictedTargetReader.hom
      (((ModuleCat.actualArrowKernelQuotientFunctor ℤ).map (F.mapArrow.map α)).hom
        originalClass) = _ at hv
  exact hv.symm.trans restricted_coefficient_two_value

end MathlibExtTest.ModuleArrowScalarRestriction
