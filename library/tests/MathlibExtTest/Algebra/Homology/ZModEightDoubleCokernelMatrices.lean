/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.ZModEightDoubleOperatorData
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Noncommuting original matrix coefficients on actual joint coinvariants

The original block unit is not in the sum of the two operator ranges.
Its actual double-cokernel class is therefore nonzero by the earned module
chart. The within-block matrix maps remain noncommuting on that class.
The argument uses original coordinate parity, not a supplied quotient model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ZModEightDoubleOperator

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CommutingOperators

/-- The original first block unit has its actual double-cokernel class. -/
def q0 : Q := doubleCokernelπ b c operators_commute e0

/-- The within-block companion has its actual double-cokernel class. -/
def q1 : Q := doubleCokernelπ b c operators_commute e1

/-- The first original unit is outside the joint operator range, by its odd coordinate. -/
theorem e0_not_joint_range : e0 ∉ b.hom.range ⊔ c.hom.range := by
  intro hm
  rcases Submodule.mem_sup.mp hm with ⟨x, hx, y, hy, hxy⟩
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨d, rfl⟩
  have hc := congrFun (congrFun hxy 0) 0
  have h2 : (2 : ℤ) • a 0 0 = (1 : ZMod 8) := by
    simpa [b, c, block0, block1, e0] using hc
  generalize hz : a 0 0 = z at h2
  fin_cases z <;> norm_num at h2

/-- The actual native joint-coinvariant class of the original unit is nonzero. -/
theorem q0_nonzero : q0 ≠ 0 := by
  intro hz
  have hp := congrArg (fun f : V ⟶ ModuleCat.of ℤ (V ⧸ (b.hom.range ⊔ c.hom.range)) =>
    f e0) (moduleDoubleCokernelIso_π_hom V b c operators_commute)
  change (moduleDoubleCokernelIso V b c operators_commute).hom q0 =
    (b.hom.range ⊔ c.hom.range).mkQ e0 at hp
  rw [hz, map_zero] at hp
  exact e0_not_joint_range (Submodule.Quotient.mk_eq_zero.mp hp.symm)

/-- The first original matrix gives the earned native joint-coinvariant map. -/
def cokernelUpper : Q ⟶ Q :=
  doubleCokernelMap b c operators_commute b c operators_commute u01 upper_first upper_second

/-- The second original matrix gives the earned native joint-coinvariant map. -/
def cokernelLower : Q ⟶ Q :=
  doubleCokernelMap b c operators_commute b c operators_commute u10 lower_first lower_second

/-- The upper joint-coinvariant map keeps the original projected coefficient value. -/
theorem cokernelUpper_projection (x : V) :
    cokernelUpper (doubleCokernelπ b c operators_commute x) =
      doubleCokernelπ b c operators_commute (u01 x) :=
  congrArg (fun f : V ⟶ Q => f x)
    (doubleCokernelπ_map b c operators_commute b c operators_commute
      u01 upper_first upper_second)

/-- The lower joint-coinvariant map keeps the original projected coefficient value. -/
theorem cokernelLower_projection (x : V) :
    cokernelLower (doubleCokernelπ b c operators_commute x) =
      doubleCokernelπ b c operators_commute (u10 x) :=
  congrArg (fun f : V ⟶ Q => f x)
    (doubleCokernelπ_map b c operators_commute b c operators_commute
      u10 lower_first lower_second)

/-- The original lower matrix carries the first actual class to its companion. -/
theorem cokernelLower_q0 : cokernelLower q0 = q1 := by
  change cokernelLower (doubleCokernelπ b c operators_commute e0) = _
  rw [cokernelLower_projection]
  have he : u10 e0 = e1 := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  rfl

/-- The original upper matrix carries the companion class back to the first class. -/
theorem cokernelUpper_q1 : cokernelUpper q1 = q0 := by
  change cokernelUpper (doubleCokernelπ b c operators_commute e1) = _
  rw [cokernelUpper_projection]
  have he : u01 e1 = e0 := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  rfl

/-- The original upper matrix kills the first actual joint-coinvariant class. -/
theorem cokernelUpper_q0 : cokernelUpper q0 = 0 := by
  change cokernelUpper (doubleCokernelπ b c operators_commute e0) = _
  rw [cokernelUpper_projection]
  have he : u01 e0 = 0 := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, map_zero]

/-- Noncommutative matrix order survives in the original native double-cokernel maps. -/
theorem doubleCokernel_matrix_order_noncommutes :
    cokernelLower ≫ cokernelUpper ≠ cokernelUpper ≫ cokernelLower := by
  intro h
  have hx := congrArg (fun f : Q ⟶ Q => f q0) h
  change cokernelUpper (cokernelLower q0) = cokernelLower (cokernelUpper q0) at hx
  rw [cokernelLower_q0, cokernelUpper_q1, cokernelUpper_q0, map_zero] at hx
  exact q0_nonzero hx

end MathlibExtTest.ZModEightDoubleOperator
