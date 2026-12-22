/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Stationary populations after one-row rerouting

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random walks and stationary mass, pp. 35–37. Vadhan describes finite walks and stationary
distributions. The controlled rerouting experiment and its reconstruction formula are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.StationaryOriginReroutingInverse
open Matrix Finset
variable {I : Type*} [DecidableEq I]

/-- **Reroute mass from the origin's self-loop to one named destination.** Only
one row is changed. Choosing the origin itself as destination gives the baseline. For a
stochastic implementation the amount transferred cannot exceed the available self-loop.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random walks and stationary mass, pp. 35–37. Vadhan describes finite walk transitions and
loops. The one-row intervention is defined here. -/
def route (P : Matrix I I ℝ) (o r : I) (t : ℝ) (i j : I) := P i j+
  (if i=o then t*((if r=j then 1 else 0)-(if o=j then 1 else 0)) else 0)

/-- **Stationary responses to one-origin rerouting determine the whole transition table.**
On a finite state space, use one stationary row per destination, including the baseline.
Assume a common nonzero transfer, positive observed origin masses and unit transition row
sums. Normalize each observed row by its origin entry. Subtract the normalized baseline and
divide by the transfer in every nonbaseline row. The inverse of this contrast matrix gives
the columns of the transition defect outside the origin; the row totals give the last column.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random walks and stationary mass, pp. 35–37. Vadhan studies walks through transition
matrices. The single-origin stationary-response inversion is proved here. -/
theorem reconstruct [Fintype I] (P V : Matrix I I ℝ) (o : I) (t : ℝ) (nz : t ≠ 0)
    (mass : ∀ r, 0 < V r o) (rows : ∀ i, (∑ j, P i j) = 1)
    (stationary : ∀ r j, (∑ i, V r i * route P o r t i j) = V r j) :
    let W := fun r j ↦ V r j/V r o
    let A : Matrix I I ℝ := fun r i ↦ if r=o then W o i else (W r i-W o i)/t
    IsUnit A ∧ (∀ i j,j≠o → P i j=(1 : Matrix I I ℝ) i j-A⁻¹ i j) ∧
      ∀ i,P i o=1-∑ j ∈ univ.erase o,((1 : Matrix I I ℝ) i j-A⁻¹ i j) := by
  classical
  intro W A
  let D : Matrix I I ℝ := 1-P
  let M : Matrix I I ℝ := fun i j ↦ if j=o then (if i=o then 1 else 0) else D i j
  have response r j (jo : j≠o) : (∑ i,W r i*D i j)=t*(if r=j then 1 else 0) := by
    have h := stationary r j
    simp only [route,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,
      ite_eq_right (Ne.symm jo),sub_zero] at h
    dsimp only [W,D]; simp only [Matrix.sub_apply,Matrix.one_apply,mul_sub,sum_sub_distrib,
      mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    simp_rw [div_mul_eq_mul_div,← sum_div]; field_simp [(mass r).ne']; by_cases rj : r=j <;>
      simp [rj] at h ⊢ <;> linear_combination -h
  have rightInv : A*M=1 := by
    ext r j; rw [Matrix.mul_apply]; by_cases jo : j=o
    · subst j; simp [M,A,W,(mass r).ne',(mass o).ne',Matrix.one_apply]
    · simp only [M,ite_eq_right jo,Matrix.one_apply]; by_cases ro : r=o
      · subst r; simp only [A,ite_true]; rw [response _ _ jo,ite_eq_right (Ne.symm jo),mul_zero]
      · simp only [A,ite_eq_right ro,div_mul_eq_mul_div,← sum_div,sub_mul,sum_sub_distrib]
        rw [response _ _ jo,response _ _ jo,ite_eq_right (Ne.symm jo),mul_zero,sub_zero]; field_simp
  have inv := Matrix.inv_eq_right_inv rightInv
  have cols i j (jo : j≠o) : P i j=(1 : Matrix I I ℝ) i j-A⁻¹ i j := by
    rw [inv]; dsimp only [M,D]; rw [ite_eq_right jo,Matrix.sub_apply]; ring
  refine ⟨isUnit_of_mul_isUnit_left (show IsUnit (A*M) by rw [rightInv]; exact isUnit_one),cols,?_⟩
  intro i; have h := sum_erase_add univ (P i) (mem_univ o); rw [rows] at h
  have e := sum_congr (s₁ := univ.erase o) rfl (fun j hj ↦ cols i j (mem_erase.mp hj).1)
  rw [← e]; linarith

end MathlibExt.Probability.StationaryOriginReroutingInverse
