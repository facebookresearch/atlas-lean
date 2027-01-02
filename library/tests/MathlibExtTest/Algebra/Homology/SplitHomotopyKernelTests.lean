/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.SplitHomotopyKernel
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic

/-!
# The kernel of a split homotopy equivalence over ZMod 6

The projection from the two-term disk to the zero complex has a section
and an ambient contraction. The actual kernel contains a nonzero unit
element. Its contraction expresses that element as a boundary, and all
its homology objects vanish.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace SplitHomotopyKernelTests

private abbrev R := ZMod 6
private abbrev U := ULift.{1} R
private abbrev C := ModuleCat.{1} R
private abbrev shape := ComplexShape.down ℕ
private abbrev coefficient : C := ModuleCat.of R U

namespace KernelDisk

open scoped ZeroObject

private def diskTerm : ℕ → C
  | 0 => coefficient
  | 1 => coefficient
  | _ => 0

private def diskDifferential : ∀ n : ℕ, diskTerm (n + 1) ⟶ diskTerm n
  | 0 => 𝟙 coefficient
  | _ => 0

private lemma disk_squared (n : ℕ) :
    diskDifferential (n + 1) ≫ diskDifferential n = 0 := by
  change (0 : diskTerm ((n + 1) + 1) ⟶ diskTerm (n + 1)) ≫ diskDifferential n = 0
  exact zero_comp

private abbrev disk := ChainComplex.of diskTerm diskDifferential disk_squared

private lemma disk_d_zero : disk.d 1 0 = 𝟙 coefficient :=
  ChainComplex.of_d diskTerm diskDifferential 0

private lemma disk_d_succ (n : ℕ) : disk.d (n + 2) (n + 1) = 0 :=
  ChainComplex.of_d diskTerm diskDifferential (n + 1)

private def diskSplit : Splitting disk := Splitting.ofEdgewise (by
  intro i j hij
  change j + 1 = i at hij
  subst i
  cases j with
  | zero =>
    refine ⟨𝟙 coefficient, ?_⟩
    rw [disk_d_zero] <;>
      exact (Category.id_comp (𝟙 coefficient ≫ 𝟙 coefficient)).trans
        (Category.id_comp (𝟙 coefficient))
  | succ j =>
    refine ⟨0, ?_⟩
    rw [disk_d_succ] <;> exact zero_comp)

private theorem disk_acyclic : disk.Acyclic := by
  have d_apply (x : coefficient) : (disk.d 1 0).hom x = x :=
    (congrArg (fun d : coefficient ⟶ coefficient => d.hom x) disk_d_zero).trans
      (ModuleCat.id_apply coefficient x)
  intro n
  cases n with
  | zero =>
    apply (disk.exactAt_iff' (i := 1) (j := 0) (k := 0) (by simp) (by simp)).mpr
    apply (disk.sc' 1 0 0).moduleCat_exact_iff.mpr
    intro x _
    refine ⟨x, ?_⟩
    change (disk.d 1 0).hom x = x
    exact d_apply x
  | succ n =>
    cases n with
    | zero =>
      apply (disk.exactAt_iff' (i := 2) (j := 1) (k := 0) (by simp) (by simp)).mpr
      apply (disk.sc' 2 1 0).moduleCat_exact_iff.mpr
      intro x hx
      change (disk.d 1 0).hom x = 0 at hx
      have hx₀ : x = 0 := (d_apply x).symm.trans hx
      refine ⟨0, ?_⟩
      change (disk.d 2 1).hom 0 = x
      exact (disk.d 2 1).hom.map_zero.trans hx₀.symm
    | succ n =>
      apply HomologicalComplex.ExactAt.of_isZero
      change IsZero (0 : C)
      exact isZero_zero C

private abbrev zeroComplex : ChainComplex C ℕ := 0
private def projection : disk ⟶ zeroComplex := 0
private def sectionMap : zeroComplex ⟶ disk := 0
private lemma section_projection : sectionMap ≫ projection = 𝟙 zeroComplex := by
  have hz : IsZero zeroComplex := isZero_zero (ChainComplex C ℕ)
  exact hz.eq_of_tgt (sectionMap ≫ projection) (𝟙 zeroComplex)

private def ambientHomotopy : Homotopy (projection ≫ sectionMap) (𝟙 disk) :=
  (Homotopy.ofEq (by simp only [projection, sectionMap, zero_comp])).trans
    (diskSplit.contractingHomotopy disk_acyclic).symm

private abbrev actualKernel := kernel projection
private abbrev retract := splitHomotopyKernelRetraction projection sectionMap section_projection
private abbrev actualContraction :=
  splitHomotopyKernelContraction projection sectionMap section_projection ambientHomotopy

private def kernelPoint : actualKernel.X 0 := (retract.f 0).hom (ULift.up (1 : R) : U)

private lemma kernelPoint_value :
    ((kernel.ι projection).f 0).hom kernelPoint = (ULift.up (1 : R) : U) := by
  have h : retract ≫ kernel.ι projection = 𝟙 disk := by
    rw [splitHomotopyKernelRetraction_ι]
    simp only [projection, sectionMap, zero_comp, sub_zero]
  have h0 := HomologicalComplex.congr_hom h 0
  change retract.f 0 ≫ (kernel.ι projection).f 0 = 𝟙 (disk.X 0) at h0
  exact ConcreteCategory.congr_hom h0 (ULift.up (1 : R) : U)

private lemma kernelPoint_ne_zero : kernelPoint ≠ 0 := by
  intro h
  have hv := kernelPoint_value
  rw [h, map_zero] at hv
  exact (by decide : (1 : R) ≠ 0) (congrArg ULift.down hv.symm)

private lemma contraction_boundary :
    (actualKernel.d 1 0).hom ((actualContraction.hom 0 1).hom kernelPoint) = kernelPoint := by
  have h := actualContraction.comm 0
  change 𝟙 (actualKernel.X 0) =
    actualKernel.d 0 (shape.next 0) ≫ actualContraction.hom (shape.next 0) 0 +
      actualContraction.hom 0 (shape.prev 0) ≫ actualKernel.d (shape.prev 0) 0 + 0 at h
  rw [show shape.next 0 = 0 by simp, show shape.prev 0 = 1 by simp,
    actualKernel.shape 0 0 (by decide), zero_comp, zero_add, add_zero] at h
  exact (ConcreteCategory.congr_hom h kernelPoint).symm

example : ((kernel.ι projection).f 0).hom kernelPoint = (ULift.up (1 : R) : U) :=
  kernelPoint_value

example : kernelPoint ≠ 0 := kernelPoint_ne_zero

example : (actualKernel.d 1 0).hom ((actualContraction.hom 0 1).hom kernelPoint) =
    kernelPoint ∧ kernelPoint ≠ 0 := ⟨contraction_boundary, kernelPoint_ne_zero⟩

example : Nonempty (Homotopy (𝟙 actualKernel) 0) :=
  splitHomotopyKernel_contractible projection sectionMap section_projection ambientHomotopy

example : actualKernel.Acyclic :=
  splitHomotopyKernel_acyclic projection sectionMap section_projection ambientHomotopy

example (n : ℕ) : IsZero (actualKernel.homology n) := by
  have hn : actualKernel.ExactAt n :=
    splitHomotopyKernel_acyclic projection sectionMap section_projection ambientHomotopy n
  exact hn.isZero_homology

end KernelDisk

end SplitHomotopyKernelTests
