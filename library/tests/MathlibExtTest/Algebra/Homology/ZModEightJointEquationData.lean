/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointModuleCharts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.FinCases

/-!
# Original noncommuting Z8 operators still have useful joint equations

On the actual two-coordinate module over Z8, the two matrices 2E01 and
2E10 fail to commute and fail to preserve one another's kernels. Their
joint zero equations and annihilated images remain meaningful. The
original nonidentity coefficient is scalar two, with all carrier values
retained instead of replaced by abstract outcome assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ZModEightJointEquations

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations

/-- The original coefficient ring is Z8, with its actual finite ring operations. -/
abbrev R := ZMod 8

/-- The original two-coordinate carrier is the native R-module of functions on Fin2. -/
abbrev V := Fin 2 → R

/-- The original native module object retains both independent coordinates. -/
abbrev U := ModuleCat.of R V

/-- The first actual operator is the matrix 2E01 on the original column carrier. -/
def b : U ⟶ U := ModuleCat.ofHom
  { toFun := fun x => ![2 * x 1, 0]
    map_add' := by
      intro x y
      apply funext
      intro i
      fin_cases i <;> simp [mul_add]
    map_smul' := by
      intro r x
      apply funext
      intro i
      fin_cases i <;> simp [mul_assoc, mul_left_comm] }

/-- The second actual operator is 2E10, with the original opposite off-diagonal support. -/
def c : U ⟶ U := ModuleCat.ofHom
  { toFun := fun x => ![0, 2 * x 0]
    map_add' := by
      intro x y
      apply funext
      intro i
      fin_cases i <;> simp [mul_add]
    map_smul' := by
      intro r x
      apply funext
      intro i
      fin_cases i <;> simp [mul_assoc, mul_left_comm] }

/-- The original first coordinate vector is used in the kernel-stability and quotient controls. -/
def e0 : V := ![1, 0]

/-- The original nonzero vector four in the first coordinate satisfies both zero equations. -/
def k4 : V := ![4, 0]

/-- The two actual categorical operators are noncommuting, detected on the original e0. -/
theorem operators_noncommute : b ≫ c ≠ c ≫ b := by
  intro h
  have hv := congrArg (fun f : U ⟶ U => f e0) h
  exact (by decide : (b ≫ c) e0 ≠ (c ≫ b) e0) hv

/-- The second operator fails to preserve the actual first linear kernel. -/
theorem second_not_first_kernel_stable :
    ∃ x : V, x ∈ b.hom.ker ∧ c x ∉ b.hom.ker := by
  exact ⟨e0, by decide, by decide⟩

/-- The original four vector is nonzero and satisfies both actual kernel equations. -/
theorem k4_values : k4 ≠ 0 ∧ k4 ∈ b.hom.ker ⊓ c.hom.ker := by decide

/-- The original coefficient is the nonidentity native integer scalar-two map. -/
def u : U ⟶ U := (2 : ℤ) • 𝟙 U

/-- The actual scalar-two coefficient intertwines both noncommuting original operators. -/
theorem coefficient_squares : b ≫ u = u ≫ b ∧ c ≫ u = u ≫ c := by
  constructor <;>
    simp only [u, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

/-- The nonidentity coefficient has a genuine nonzero value and kills the original k4. -/
theorem coefficient_values : u e0 ≠ 0 ∧ u k4 = 0 := by decide

/-- The actual common-target detector reads four times the first original coordinate. -/
def detector : U ⟶ ModuleCat.of R R := ModuleCat.ofHom
  { toFun := fun x => 4 * x 0
    map_add' := fun x y => mul_add _ _ _
    map_smul' := by
      intro r x
      change (4 : R) * (r * x 0) = r * (4 * x 0)
      rw [mul_left_comm] }

/-- Both actual image operators are annihilated by the original detector. -/
theorem detector_annihilates : b ≫ detector = 0 ∧ c ≫ detector = 0 := by
  constructor
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (4 : R) * (2 * x 1) = 0
    rw [← mul_assoc]
    have h : (4 : R) * 2 = 0 := by decide
    rw [h, zero_mul]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (4 : R) * 0 = 0
    exact mul_zero _

/-- The actual joint-image detector has a retained nonzero original quotient value. -/
theorem detector_e0 : detector e0 = 4 := by decide

end MathlibExtTest.ZModEightJointEquations
