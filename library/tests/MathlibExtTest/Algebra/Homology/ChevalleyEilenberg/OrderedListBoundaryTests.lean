/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.BracketBoundaryList
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basis
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# Ordered matrix tuples in the CE list boundary

The noncommuting matrix units X=E01,Y=E10 have bracket E00-E11. The actual two-entry list
formula gives minus that bracket generator. The three-entry formula has signs minus/plus/minus
and retains the unremoved factor in its original position. Deleting indices 2 then 0 from a
four-entry tuple keeps Y and the fourth entry; reversing deletion keeps the wrong third entry.
The single-entry boundary is zero. No homology or projectivity outcome is assumed.
-/

@[expose] public section
noncomputable section

open ChevalleyEilenberg
open scoped BigOperators

namespace MathlibExtTest.OrderedCEListBoundary

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev M := Matrix (Fin 2) (Fin 2) ℚ
private abbrev X : M := Matrix.single 0 1 1
private abbrev Y : M := Matrix.single 1 0 1
private abbrev H : M := Matrix.single 0 0 1
private abbrev Z : M := Matrix.single 0 0 1 - Matrix.single 1 1 1
private abbrev ι := ExteriorAlgebra.ι ℚ (M := M)

private theorem bracket_value : ⁅X, Y⁆ = Z := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

example : ⁅X, Y⁆ 0 0 = 1 := by
  rw [bracket_value]
  norm_num [Z, Matrix.single_apply]

example : (bracketBoundary ℚ M 1 ![X, Y] : ExteriorAlgebra ℚ M) = -ι Z := by
  have h := bracketBoundary_coe_eq_sum_pairs ℚ M 1 ![X, Y]
  simpa [Fin.sum_univ_two, bracket_value] using h

example : (bracketBoundary ℚ M 2 ![X, Y, H] : ExteriorAlgebra ℚ M) =
    -(ι ⁅X, Y⁆ * ι H) + (ι ⁅X, H⁆ * ι Y) - (ι ⁅Y, H⁆ * ι X) := by
  have h := bracketBoundary_coe_eq_sum_pairs ℚ M 2 ![X, Y, H]
  have hsign : (-1 : ℚ) ^ (3 : ℕ) = -1 := by norm_num
  simpa [Fin.sum_univ_succ, Fin.sum_univ_two, sub_eq_add_neg, add_assoc, hsign] using h

example : ((List.ofFn (![X, Y, H, (1 : M)] : Fin 4 → M)).eraseIdx 2).eraseIdx 0 =
    [Y, (1 : M)] := rfl
example : ((List.ofFn (![X, Y, H, (1 : M)] : Fin 4 → M)).eraseIdx 0).eraseIdx 2 =
    [Y, H] := rfl
example : [Y, H] ≠ [Y, (1 : M)] := by
  intro h
  have hm : H = (1 : M) := by simpa using congrArg (fun a : List M => a[1]!) h
  have hv := congrArg (fun m : M => m 1 1) hm
  norm_num [H, Matrix.single_apply] at hv
example : (bracketBoundary ℚ M 0 ![X] : ExteriorAlgebra ℚ M) = 0 := by
  have h := bracketBoundary_coe_eq_sum_pairs ℚ M 0 ![X]
  simpa using h

end MathlibExtTest.OrderedCEListBoundary
