/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.ClosedRepresentativeDefect
public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesZero
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A B-closed class without a jointly closed representative

Every degree is ZMod 4. The only nonzero chain differential is b from degree
two to degree one, and the only nonzero mixed operator is B from degree zero
to degree one; both are multiplication by two. B is zero on degree-zero
chain homology, since its image consists of boundaries. The class of one
nevertheless has no representative killed by B.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MixedComplex

namespace MixedJointCyclesModFour

/-- The coefficient module ZMod 4 over the integers. -/
abbrev V : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 4)

/-- Multiplication by two on ZMod 4. -/
def twice : V ⟶ V := (𝟙 V) + (𝟙 V)

/-- The value of the doubling map. -/
@[simp]
lemma twice_apply (x : ZMod 4) : twice x = x + x :=
  rfl

/-- The chain differential is nonzero only from degree two to degree one. -/
def differential (n : ℕ) : V ⟶ V := if n = 1 then twice else 0

/-- Consecutive chain differentials compose to zero. -/
lemma differential_sq (n : ℕ) : differential (n + 1) ≫ differential n = 0 := by
  by_cases hn : n = 1
  · subst n
    simp only [differential, show (1 + 1 : ℕ) ≠ 1 by decide,
      if_false, if_true, zero_comp]
  · simp only [differential, if_neg hn, comp_zero]

/-- The chain complex with constant objects and the specified differential. -/
def underlying : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => V) differential differential_sq

/-- The mixed operator is doubling in degree zero and zero in the other degrees. -/
def mixedOperator (n : ℕ) : underlying.X n ⟶ underlying.X (n + 1) :=
  if n = 0 then twice else 0

/-- The concrete mixed complex of ZMod 4 modules. -/
def mixed : MixedComplex (ModuleCat ℤ) where
  underlying := underlying
  B := mixedOperator
  B_sq n := by
    by_cases hn : n = 0
    · subst n
      simp only [mixedOperator, if_true, show (0 + 1 : ℕ) ≠ 0 by decide,
        if_false, comp_zero]
    · simp only [mixedOperator, if_neg hn, zero_comp]
  B_b_zero := by
    simp only [mixedOperator, if_true, underlying, ChainComplex.of_d,
      differential, show (0 : ℕ) ≠ 1 by decide, if_false, comp_zero]
  anticomm n := by
    by_cases hn : n = 0
    · subst n
      simp only [mixedOperator, show (0 + 1 : ℕ) ≠ 0 by decide, if_false,
        if_true, underlying, ChainComplex.of_d, differential,
        show (0 : ℕ) ≠ 1 by decide, zero_comp, comp_zero, zero_add]
    · simp only [mixedOperator, if_neg hn,
        show n + 1 ≠ 0 by omega, if_false, zero_comp, comp_zero, zero_add]

/-- The chain map into degree zero is zero. -/
lemma underlying_d_one_zero : mixed.underlying.d 1 0 = 0 := by
  simp only [mixed, underlying, ChainComplex.of_d, differential,
    show (0 : ℕ) ≠ 1 by decide, if_false]

/-- The chain map from degree two is doubling. -/
lemma underlying_d_two_one : mixed.underlying.d 2 1 = twice := by
  simp only [mixed, underlying, ChainComplex.of_d, differential, if_true]

/-- The degree-zero mixed operator is doubling. -/
lemma mixed_B_zero : mixed.B 0 = twice := by
  simp only [mixed, mixedOperator, if_true]

/-- The induced B map on cycles is the incoming chain boundary in degree one. -/
lemma cyclesB_zero_eq_boundary :
    mixed.cyclesB 0 =
      mixed.underlying.iCycles 0 ≫ mixed.underlying.toCycles 2 1 := by
  apply (cancel_mono (mixed.underlying.iCycles 1)).1
  rw [mixed.cyclesB_iCycles, Category.assoc,
    HomologicalComplex.toCycles_i, underlying_d_two_one, mixed_B_zero]

/-- The mixed operator is zero on degree-zero chain homology. -/
lemma homologyB_zero : mixed.homologyB 0 = 0 := by
  apply (cancel_epi (mixed.underlying.homologyπ 0)).1
  rw [mixed.homologyπ_homologyB, cyclesB_zero_eq_boundary, Category.assoc,
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero, comp_zero]

/-- Degree-zero chain cycles identify with degree-zero homology. -/
def cyclesHomologyZeroIso :
    mixed.underlying.cycles 0 ≅ mixed.underlying.homology 0 :=
  mixed.underlying.isoHomologyπ 1 0 (by simp) underlying_d_one_zero

/-- The degree-zero homology class of one. -/
def oneClass : mixed.underlying.homology 0 :=
  cyclesHomologyZeroIso.hom ((mixed.underlying.cycles₀Iso).inv (1 : ZMod 4))

/-- A B-closed homology class whose underlying class is one. -/
def closedOneClass : homologyBKernel mixed 0 :=
  (kernel.lift (mixed.homologyB 0) (𝟙 _) (by
    rw [homologyB_zero, comp_zero])) oneClass

/-- The chosen kernel point projects to the class of one. -/
lemma closedOneClass_inclusion :
    kernel.ι (mixed.homologyB 0) closedOneClass = oneClass := by
  have h := congrArg (fun f => f oneClass)
    (kernel.lift_ι (mixed.homologyB 0) (𝟙 _) (by
      rw [homologyB_zero, comp_zero]))
  exact h

/-- The class of one admits no jointly b- and B-closed representative. -/
lemma closedOneClass_not_representable :
    ¬ ∃ z : jointCycles mixed 0, jointToHomologyBKernel mixed 0 z = closedOneClass := by
  rintro ⟨z, hz⟩
  have h := congrArg (fun x => kernel.ι (mixed.homologyB 0) x) hz
  have hi := congrArg (fun f => f z) (jointToHomologyBKernel_ι mixed 0)
  change kernel.ι (mixed.homologyB 0) (jointToHomologyBKernel mixed 0 z) =
    mixed.underlying.homologyπ 0 (jointToCycles mixed 0 z) at hi
  rw [hi, closedOneClass_inclusion] at h
  letI : IsIso (mixed.underlying.homologyπ 0) :=
    mixed.underlying.isIso_homologyπ 1 0 (by simp) underlying_d_one_zero
  have injective : Function.Injective (mixed.underlying.homologyπ 0) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hzCycle : jointToCycles mixed 0 z =
      (mixed.underlying.cycles₀Iso).inv (1 : ZMod 4) :=
    injective h
  have hι := congrArg (fun f => f z) (jointToCycles_iCycles mixed 0)
  change mixed.underlying.iCycles 0 (jointToCycles mixed 0 z) =
    kernel.ι (jointCyclesArrow mixed 0) z at hι
  rw [hzCycle] at hι
  have he := congrArg (fun f => f (1 : ZMod 4))
    (mixed.underlying.cycles₀Iso).inv_hom_id
  change mixed.underlying.iCycles 0
    ((mixed.underlying.cycles₀Iso).inv (1 : ZMod 4)) = 1 at he
  have hzValue : kernel.ι (jointCyclesArrow mixed 0) z = (1 : ZMod 4) := by
    exact hι.symm.trans he
  have hB := congrArg (fun f => f z) (jointCycles_ι_B mixed 0)
  change twice (kernel.ι (jointCyclesArrow mixed 0) z) = 0 at hB
  rw [hzValue, twice_apply] at hB
  norm_num at hB

/-- The unrepresentable B-closed class is nonzero. -/
lemma closedOneClass_ne_zero : closedOneClass ≠ 0 := by
  intro h
  apply closedOneClass_not_representable
  refine ⟨0, ?_⟩
  rw [h]
  exact map_zero _

/-- The representative obstruction contains a nonzero class. -/
lemma representative_obstruction_nonzero :
    cokernel.π (jointToHomologyBKernel mixed 0) closedOneClass ≠ 0 := by
  intro h
  have exactRow := closedRepresentativeSequence_exact mixed 0
  have hLift := (ShortComplex.moduleCat_exact_iff _).mp exactRow closedOneClass h
  exact closedOneClass_not_representable hLift

/-- A nonzero point of the kernel of doubling. -/
def twoKernelPoint : kernel (mixed.B 0) :=
  (ModuleCat.kernelIsoKer (mixed.B 0)).inv
    ⟨(2 : ZMod 4), by
      change twice (2 : ZMod 4) = 0
      decide⟩

/-- The corresponding jointly closed point. -/
def twoJointPoint : jointCycles mixed 0 :=
  (zeroJointKernelIso mixed).hom twoKernelPoint

/-- The jointly closed point has value two in the underlying module. -/
lemma twoJointPoint_value :
    kernel.ι (jointCyclesArrow mixed 0) twoJointPoint = (2 : ZMod 4) := by
  have h := congrArg (fun f => f twoKernelPoint) (zeroJointKernelIso_hom_ι mixed)
  have hk := congrArg
    (fun f => f (⟨(2 : ZMod 4), by
      change twice (2 : ZMod 4) = 0
      decide⟩ : (mixed.B 0).hom.ker))
    (ModuleCat.kernelIsoKer_inv_kernel_ι (mixed.B 0))
  exact h.trans hk

/-- Joint cycles are nonzero despite the representative obstruction. -/
lemma twoJointPoint_ne_zero : twoJointPoint ≠ 0 := by
  intro h
  have hvalue := twoJointPoint_value
  rw [h, map_zero] at hvalue
  norm_num at hvalue

end MixedJointCyclesModFour
