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
    have h : differential (1 + 1) = (0 : V ⟶ V) :=
      ite_eq_right (show (1 + 1 : ℕ) ≠ 1 by decide)
    exact (congrArg (fun g : V ⟶ V => g ≫ differential 1) h).trans zero_comp
  · have h : differential n = (0 : V ⟶ V) := ite_eq_right hn
    exact (congrArg (fun g : V ⟶ V => differential (n + 1) ≫ g) h).trans comp_zero

/-- The chain complex with constant objects and the specified differential. -/
def underlying : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => V) differential differential_sq

private lemma underlying_d10 : (underlying.d 1 0 : V ⟶ V) = 0 :=
  (ChainComplex.of_d (fun _ : ℕ => V) differential 0).trans
    (ite_eq_right (show (0 : ℕ) ≠ 1 by decide))

/-- The mixed operator is doubling in degree zero and zero in the other degrees. -/
def mixedOperator (n : ℕ) : underlying.X n ⟶ underlying.X (n + 1) :=
  if n = 0 then twice else 0

private lemma mixedOperator_succ (n : ℕ) : (mixedOperator (n + 1) : V ⟶ V) = 0 := by
  change (if n + 1 = 0 then twice else (0 : V ⟶ V)) = 0
  exact ite_eq_right (Nat.succ_ne_zero n)

/-- The concrete mixed complex of ZMod 4 modules. -/
def mixed : MixedComplex (ModuleCat ℤ) where
  underlying := underlying
  B := mixedOperator
  B_sq n := by
    change (mixedOperator n : V ⟶ V) ≫ (mixedOperator (n + 1) : V ⟶ V) = 0
    exact (congrArg (fun g : V ⟶ V => (mixedOperator n : V ⟶ V) ≫ g)
      (mixedOperator_succ n)).trans comp_zero
  B_b_zero := by
    change (mixedOperator 0 : V ⟶ V) ≫ (underlying.d 1 0 : V ⟶ V) = 0
    exact (congrArg (fun g : V ⟶ V => (mixedOperator 0 : V ⟶ V) ≫ g)
      underlying_d10).trans comp_zero
  anticomm n := by
    change (mixedOperator (n + 1) : V ⟶ V) ≫ (underlying.d (n + 2) (n + 1) : V ⟶ V) +
      (underlying.d (n + 1) n : V ⟶ V) ≫ (mixedOperator n : V ⟶ V) = 0
    have hleft : (mixedOperator (n + 1) : V ⟶ V) ≫
        (underlying.d (n + 2) (n + 1) : V ⟶ V) = 0 :=
      (congrArg (fun g : V ⟶ V => g ≫ (underlying.d (n + 2) (n + 1) : V ⟶ V))
        (mixedOperator_succ n)).trans zero_comp
    have hright : (underlying.d (n + 1) n : V ⟶ V) ≫ (mixedOperator n : V ⟶ V) = 0 := by
      by_cases hn : n = 0
      · subst n
        exact (congrArg (fun g : V ⟶ V => g ≫ (mixedOperator 0 : V ⟶ V))
          underlying_d10).trans zero_comp
      · have hb : (mixedOperator n : V ⟶ V) = 0 := ite_eq_right hn
        exact (congrArg (fun g : V ⟶ V => (underlying.d (n + 1) n : V ⟶ V) ≫ g)
          hb).trans comp_zero
    exact (congrArg₂ (· + ·) hleft hright).trans (zero_add _)

/-- The chain map into degree zero is zero. -/
lemma underlying_d_one_zero : mixed.underlying.d 1 0 = 0 := by
  exact underlying_d10

/-- The chain map from degree two is doubling. -/
lemma underlying_d_two_one : mixed.underlying.d 2 1 = twice := by
  change (underlying.d 2 1 : V ⟶ V) = twice
  exact (ChainComplex.of_d (fun _ : ℕ => V) differential 1).trans (ite_eq_left rfl)

/-- The degree-zero mixed operator is doubling. -/
lemma mixed_B_zero : mixed.B 0 = twice := by
  change (if (0 : ℕ) = 0 then twice else (0 : V ⟶ V)) = twice
  exact ite_eq_left rfl

/-- The induced B map on cycles is the incoming chain boundary in degree one. -/
lemma cyclesB_zero_eq_boundary :
    mixed.cyclesB 0 =
      mixed.underlying.iCycles 0 ≫ mixed.underlying.toCycles 2 1 := by
  let i₀ : mixed.underlying.cycles 0 ⟶ V := mixed.underlying.iCycles 0
  let i₁ : mixed.underlying.cycles 1 ⟶ V := mixed.underlying.iCycles 1
  let b : V ⟶ mixed.underlying.cycles 1 := mixed.underlying.toCycles 2 1
  have hb : b ≫ i₁ = twice :=
    (mixed.underlying.toCycles_i 2 1).trans underlying_d_two_one
  apply (cancel_mono (mixed.underlying.iCycles 1)).1
  change mixed.cyclesB 0 ≫ i₁ = (i₀ ≫ b) ≫ i₁
  have hcycles : mixed.cyclesB 0 ≫ i₁ = i₀ ≫ (mixed.B 0 : V ⟶ V) :=
    mixed.cyclesB_iCycles 0
  have hB : (mixed.B 0 : V ⟶ V) = twice := mixed_B_zero
  have hdoubled : i₀ ≫ (mixed.B 0 : V ⟶ V) = i₀ ≫ twice :=
    congrArg (fun g : V ⟶ V => i₀ ≫ g) hB
  have hboundary : i₀ ≫ twice = i₀ ≫ (b ≫ i₁) :=
    congrArg (fun g : V ⟶ V => i₀ ≫ g) hb.symm
  exact Eq.trans hcycles (Eq.trans hdoubled (Eq.trans hboundary (Category.assoc i₀ b i₁).symm))

/-- The mixed operator is zero on degree-zero chain homology. -/
lemma homologyB_zero : mixed.homologyB 0 = 0 := by
  let i₀ : mixed.underlying.cycles 0 ⟶ V := mixed.underlying.iCycles 0
  let b : V ⟶ mixed.underlying.cycles 1 := mixed.underlying.toCycles 2 1
  let π₁ := mixed.underlying.homologyπ 1
  have hb : b ≫ π₁ = 0 := mixed.underlying.toCycles_comp_homologyπ 2 1
  apply (cancel_epi (mixed.underlying.homologyπ 0)).1
  calc
    _ = mixed.cyclesB 0 ≫ π₁ := mixed.homologyπ_homologyB 0
    _ = (i₀ ≫ b) ≫ π₁ :=
      congrArg (fun g : mixed.underlying.cycles 0 ⟶ mixed.underlying.cycles 1 => g ≫ π₁)
        cyclesB_zero_eq_boundary
    _ = i₀ ≫ (b ≫ π₁) := Category.assoc i₀ b π₁
    _ = i₀ ≫ (0 : V ⟶ mixed.underlying.homology 1) :=
      congrArg (fun g : V ⟶ mixed.underlying.homology 1 => i₀ ≫ g) hb
    _ = 0 := comp_zero
    _ = _ := (comp_zero : mixed.underlying.homologyπ 0 ≫
      (0 : mixed.underlying.homology 0 ⟶ mixed.underlying.homology 1) = 0).symm

/-- Degree-zero chain cycles identify with degree-zero homology. -/
def cyclesHomologyZeroIso :
    mixed.underlying.cycles 0 ≅ mixed.underlying.homology 0 :=
  mixed.underlying.isoHomologyπ 1 0 (by simp) underlying_d_one_zero

/-- The degree-zero homology class of one. -/
def oneClass : mixed.underlying.homology 0 :=
  cyclesHomologyZeroIso.hom ((mixed.underlying.cycles₀Iso).inv (1 : ZMod 4))

/-- A B-closed homology class whose underlying class is one. -/
def closedOneClass : ↥(homologyBKernel (C := ModuleCat.{0} ℤ) mixed 0) :=
  (kernel.lift (mixed.homologyB 0) (𝟙 _) (by
    rw [homologyB_zero, comp_zero])) oneClass

/-- The chosen kernel point projects to the class of one. -/
lemma closedOneClass_inclusion :
    kernel.ι (mixed.homologyB 0) closedOneClass = oneClass := by
  exact congrArg
    (fun f : mixed.underlying.homology 0 ⟶ mixed.underlying.homology 0 => f oneClass)
    (kernel.lift_ι (mixed.homologyB 0) (𝟙 _) (by
      rw [homologyB_zero, comp_zero]))

/-- The class of one admits no jointly b- and B-closed representative. -/
lemma closedOneClass_not_representable :
    ¬ ∃ z : ↥(jointCycles (C := ModuleCat.{0} ℤ) mixed 0),
      jointToHomologyBKernel mixed 0 z = closedOneClass := by
  rintro ⟨z, hz⟩
  have h := congrArg (fun x : ↥(homologyBKernel (C := ModuleCat.{0} ℤ) mixed 0) =>
    kernel.ι (mixed.homologyB 0) x) hz
  have hi : kernel.ι (mixed.homologyB 0) (jointToHomologyBKernel mixed 0 z) =
      mixed.underlying.homologyπ 0 (jointToCycles mixed 0 z) :=
    congrArg (fun f : jointCycles (C := ModuleCat.{0} ℤ) mixed 0 ⟶ mixed.underlying.homology 0 =>
      f z) (jointToHomologyBKernel_ι mixed 0)
  have hπ : mixed.underlying.homologyπ 0 (jointToCycles mixed 0 z) = oneClass :=
    hi.symm.trans (h.trans closedOneClass_inclusion)
  letI : IsIso (mixed.underlying.homologyπ 0) :=
    mixed.underlying.isIso_homologyπ 1 0 (by simp) underlying_d_one_zero
  have injective : Function.Injective (mixed.underlying.homologyπ 0) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hzCycle : jointToCycles mixed 0 z =
      (mixed.underlying.cycles₀Iso).inv (1 : ZMod 4) :=
    injective hπ
  have hι : mixed.underlying.iCycles 0 (jointToCycles mixed 0 z) =
      kernel.ι (jointCyclesArrow mixed 0) z :=
    congrArg (fun f : jointCycles (C := ModuleCat.{0} ℤ) mixed 0 ⟶ V => f z)
      (jointToCycles_iCycles mixed 0)
  have he : mixed.underlying.iCycles 0
      ((mixed.underlying.cycles₀Iso).inv (1 : ZMod 4)) = (1 : ZMod 4) :=
    congrArg (fun f : V ⟶ V => f (1 : ZMod 4)) (mixed.underlying.cycles₀Iso).inv_hom_id
  have hzValue : kernel.ι (jointCyclesArrow mixed 0) z = (1 : ZMod 4) :=
    hι.symm.trans ((congrArg (fun x => mixed.underlying.iCycles 0 x) hzCycle).trans he)
  have hB : (mixed.B 0 : V ⟶ V) (kernel.ι (jointCyclesArrow mixed 0) z) = (0 : ZMod 4) :=
    congrArg (fun f : jointCycles (C := ModuleCat.{0} ℤ) mixed 0 ⟶ V => f z)
      (jointCycles_ι_B mixed 0)
  have htwice : twice (kernel.ι (jointCyclesArrow mixed 0) z) = (0 : ZMod 4) :=
    (congrArg (fun f : V ⟶ V => f (kernel.ι (jointCyclesArrow mixed 0) z)) mixed_B_zero).symm.trans hB
  have h1 : twice (1 : ZMod 4) = 0 := (congrArg (fun x : ZMod 4 => twice x) hzValue).symm.trans htwice
  rw [twice_apply] at h1
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) h1

/-- The unrepresentable B-closed class is nonzero. -/
lemma closedOneClass_ne_zero : closedOneClass ≠ 0 := by
  intro h
  apply closedOneClass_not_representable
  exact ⟨0, ((jointToHomologyBKernel mixed 0).hom.map_zero).trans h.symm⟩

/-- The representative obstruction contains a nonzero class. -/
lemma representative_obstruction_nonzero :
    cokernel.π (jointToHomologyBKernel mixed 0) closedOneClass ≠ 0 := by
  intro h
  have exactRow := closedRepresentativeSequence_exact mixed 0
  have hLift := (ShortComplex.moduleCat_exact_iff _).mp exactRow closedOneClass h
  exact closedOneClass_not_representable hLift

private lemma mixed_B_two_zero : (mixed.B 0 : V ⟶ V) (2 : ZMod 4) = 0 := by
  have h₂ : (2 : ZMod 4) + 2 = (0 : ZMod 4) := by decide
  exact (congrArg (fun g : V ⟶ V => g (2 : ZMod 4)) mixed_B_zero).trans
    ((twice_apply (2 : ZMod 4)).trans h₂)

/-- A nonzero point of the kernel of doubling. -/
def twoKernelPoint : ↥(kernel (C := ModuleCat.{0} ℤ) (mixed.B 0)) :=
  (ModuleCat.kernelIsoKer (mixed.B 0)).inv
    ⟨(2 : ZMod 4), by
      change (mixed.B 0 : V ⟶ V) (2 : ZMod 4) = (0 : ZMod 4)
      have h₂ : (2 : ZMod 4) + 2 = (0 : ZMod 4) := by decide
      exact (congrArg (fun g : V ⟶ V => g (2 : ZMod 4)) mixed_B_zero).trans
        ((twice_apply (2 : ZMod 4)).trans h₂)⟩

/-- The corresponding jointly closed point. -/
def twoJointPoint : ↥(jointCycles (C := ModuleCat.{0} ℤ) mixed 0) :=
  (zeroJointKernelIso mixed).hom twoKernelPoint

/-- The jointly closed point has value two in the underlying module. -/
lemma twoJointPoint_value :
    kernel.ι (jointCyclesArrow mixed 0) twoJointPoint = (2 : ZMod 4) := by
  have h := congrArg (fun f : kernel (C := ModuleCat.{0} ℤ) (mixed.B 0) ⟶ V =>
    f twoKernelPoint) (zeroJointKernelIso_hom_ι mixed)
  have hk := congrArg
    (fun f : ModuleCat.of ℤ (mixed.B 0).hom.ker ⟶ V =>
      f (⟨(2 : ZMod 4), mixed_B_two_zero⟩ : (mixed.B 0).hom.ker))
    (ModuleCat.kernelIsoKer_inv_kernel_ι (mixed.B 0))
  exact h.trans hk

/-- Joint cycles are nonzero despite the representative obstruction. -/
lemma twoJointPoint_ne_zero : twoJointPoint ≠ 0 := by
  intro h
  have hzero : kernel.ι (jointCyclesArrow mixed 0) twoJointPoint = (0 : ZMod 4) :=
    (congrArg (fun z : ↥(jointCycles (C := ModuleCat.{0} ℤ) mixed 0) =>
      kernel.ι (jointCyclesArrow mixed 0) z) h).trans
      (kernel.ι (jointCyclesArrow mixed 0)).hom.map_zero
  exact (by decide : (0 : ZMod 4) ≠ 2) (hzero.symm.trans twoJointPoint_value)

end MixedJointCyclesModFour
