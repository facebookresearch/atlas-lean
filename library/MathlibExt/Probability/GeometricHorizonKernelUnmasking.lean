/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering a walk under a hidden geometric clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37. Vadhan represents finite walks by transition matrices.
The unknown geometric horizon and complete inverse classification are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.GeometricHorizonKernelUnmasking
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **First step at a geometric horizon of mean $u$.** For $u\ge0$, stop before
taking a step with chance $1/(1+u)$, otherwise make a transition and use a fresh stopping
decision at each restart.
The endpoint table records the destination for each possible starting state.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37. Vadhan describes walks by finite transition matrices.
This geometrically sampled observation is defined here. -/
def fits (u : ℝ) (P R : Matrix I I ℝ) := (1+u) • R=1+u • (P*R)

/-- **Complete feasible clock range for a stochastic endpoint table.** Given an
invertible row-normalized endpoint matrix, a positive proposed mean step count fixes the
candidate transition table. It is stochastic exactly when all off-diagonal inverse entries
are nonpositive and the mean is at least the largest inverse diagonal minus one. Requiring
at least one zero holding probability selects exactly that boundary, if it is positive.
On a finite nonempty state space, row normalization and invertibility suffice to run the
test; a stochastic zero-holding solution exists exactly when the inverse has nonpositive
off-diagonals and $u$ equals the positive boundary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37. Vadhan represents finite walks with transition matrices.
The unknown-clock feasibility range and zero-holding boundary are proved here. -/
theorem clocks [Nonempty I] (R : Matrix I I ℝ) (invert : IsUnit R.det) (row : R *ᵥ 1 = 1) :
    let A := R⁻¹; let d := univ.sup' univ_nonempty (fun i ↦ A i i-1)
    let off := ∀ i j,i≠j → A i j ≤ 0
    let prob := fun P : Matrix I I ℝ ↦ P *ᵥ 1=1 ∧ ∀ i j,0 ≤ P i j
    ∀ u : ℝ,0 < u → let C : Matrix I I ℝ := 1+u⁻¹ • (1-A)
      (∀ P,fits u P R ↔ P=C) ∧ ((∃ P,prob P ∧ fits u P R) ↔ off ∧ d ≤ u) ∧
        ((∃ P,prob P ∧ fits u P R ∧ ∃ i,P i i=0) ↔ off ∧ u=d) := by
  classical
  intro A d off prob u up C
  have li : A*R=1 := nonsing_inv_mul R invert; have ri : R*A=1 := mul_nonsing_inv R invert
  have ar : A *ᵥ 1=1 := by
    have e := congrArg (fun v ↦ A *ᵥ v) row; simpa only [mulVec_mulVec,li,one_mulVec] using e.symm
  have scaled : u • C=u • (1 : Matrix I I ℝ)+(1-A) := by
    dsimp only [C]; rw [smul_add,smul_smul,mul_inv_cancel₀ up.ne',one_smul]
  have eq (P : Matrix I I ℝ) : fits u P R ↔ P=C := by
    constructor
    · intro hit; have e := congrArg (fun M : Matrix I I ℝ ↦ M*A) hit
      change ((1+u) • R)*A=(1+u • (P*R))*A at e
      rw [add_mul,one_mul,Matrix.smul_mul,Matrix.smul_mul,mul_assoc,ri,mul_one,
        add_smul,one_smul] at e
      have s : u • P=u • C := by
        apply add_right_cancel (b := A)
        calc u • P+A=A+u • P := add_comm ..
             _ = 1+u • (1 : Matrix I I ℝ) := e.symm
             _ = u • C+A := by rw [scaled]; abel
      have z := congrArg (fun M : Matrix I I ℝ ↦ u⁻¹ • M) s
      simpa only [smul_smul,inv_mul_cancel₀ up.ne',one_smul] using z
    · rintro rfl; dsimp [fits]; rw [← Matrix.smul_mul,scaled,add_mul,sub_mul,li,one_mul,
        Matrix.smul_mul,one_mul,add_smul,one_smul]; abel
  have norm : C *ᵥ 1=1 := by
    dsimp only [C]
    rw [add_mulVec,Matrix.smul_mulVec,sub_mulVec,ar,one_mulVec,sub_self,smul_zero,add_zero]
  have diag i : u*C i i=u+1-A i i := by
    have e := congrArg (fun M : Matrix I I ℝ ↦ M i i) scaled
    simpa [smul_apply,smul_eq_mul,sub_eq_add_neg,add_assoc] using e
  have other i j (ne : i≠j) : u*C i j= -A i j := by
    have e := congrArg (fun M : Matrix I I ℝ ↦ M i j) scaled
    simpa [smul_apply,smul_eq_mul,one_apply_ne ne] using e
  have feasible : prob C ↔ off ∧ d ≤ u := by
    constructor
    · rintro ⟨_,h⟩; constructor
      · intro i j ne; linarith only [other i j ne,mul_nonneg up.le (h i j)]
      · apply sup'_le; intro i _; linarith only [diag i,mul_nonneg up.le (h i i)]
    · rintro ⟨o,lim⟩; refine ⟨norm,?_⟩; intro i j; apply nonneg_of_mul_nonneg_right _ up
      by_cases e : i=j
      · subst j; have z := (le_sup' (fun k ↦ A k k-1) (mem_univ i)).trans lim
        linarith only [z,diag i]
      · rw [other _ _ e]; exact neg_nonneg.mpr (o _ _ e)
  refine ⟨eq,by simp_rw [eq]; simpa using feasible,?_⟩
  constructor
  · rintro ⟨P,h,fit,i,hold⟩; rcases (eq _).mp fit with rfl; obtain ⟨o,lim⟩ := feasible.mp h
    have z := le_sup' (fun k ↦ A k k-1) (mem_univ i); change _ ≤ d at z
    have a := diag i; rw [hold,mul_zero] at a; exact ⟨o,by linarith only [z,a,lim]⟩
  · rintro ⟨o,edge⟩; obtain ⟨i,_,mx⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ A k k-1)
    refine ⟨C,feasible.mpr ⟨o,edge.ge⟩,(eq _).mpr rfl,i,?_⟩
    have z := diag i; change d=_ at mx; have same := edge.trans mx
    exact (mul_eq_zero.mp (by linarith only [same,z] : u*C i i=0)).resolve_left up.ne'

end MathlibExt.Probability.GeometricHorizonKernelUnmasking
