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
# A one-column completion of an orthogonal seed table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5, support of pairwise-independent families, p. 75. Vadhan uses orthogonal
contrasts to bound seed support. The explicit missing sign column and its two possible
orientations are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneMissingOrthogonalSeedColumn
open Matrix Finset

/-- **Candidate last sign at a row of an almost-square sign table.** Subtract the
inner product with a specified anchor row from the row count times their equality
indicator. The anchor entry is positive one under the one-missing-column hypotheses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5, support of pairwise-independent families, p. 75. Vadhan uses orthogonal signs
in a seed support bound. This explicit column obtained from the residual Gram matrix is defined
here. -/
noncomputable def missing {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    (M : Matrix R C ℝ) (o : R) := fun i ↦
  ((Fintype.card R : ℝ) • (1 : Matrix R R ℝ)-M*Mᵀ) i o

/-- **Every sign table with one fewer orthogonal column than rows has just two completions.**
The candidate determined by any anchor row is a sign column orthogonal to the supplied
columns. Every sign column orthogonal to them is this column or its negative. No balance
condition on the original columns is needed; if one supplied column is constant then
orthogonality makes both completions balanced. Row and column labels need not be ordered.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5, support of pairwise-independent families, p. 75. Vadhan bounds the seed size
using orthogonal contrasts. The explicit extension and uniqueness up to sign at deficiency one
are proved here. -/
theorem complete {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (M : Matrix R C ℝ) (o : R) (sizes : Fintype.card R = Fintype.card C + 1)
    (signs : ∀ i j, M i j = 1 ∨ M i j = -1) (ortho : Mᵀ * M = (Fintype.card R : ℝ) • 1) :
    let z := missing M o
    (∀ i,z i=1 ∨ z i= -1) ∧ Mᵀ *ᵥ z=0 ∧
      ∀ y : R → ℝ,(∀ i,y i=1 ∨ y i= -1) → Mᵀ *ᵥ y=0 → y=z ∨ y= -z := by
  classical
  intro z; let N : ℝ := Fintype.card R; let D := N • (1 : Matrix R R ℝ)-M*Mᵀ
  have pos : 0 < N := by dsimp [N]; rw [sizes]; positivity
  have sym : Dᵀ=D := by simp [D,transpose_sub,transpose_smul,transpose_mul]
  have flip i j : D i j=D j i := congrFun (congrFun sym j) i
  have diag i : D i i=1 := by
    have s : ∀ j,M i j*M i j=1 := fun j ↦ by rcases signs i j with h|h <;> rw [h] <;> norm_num
    simp [D,N,Matrix.mul_apply,transpose_apply,s,sizes]
  have annihil : Mᵀ*D=0 := by
    change Mᵀ*(N • 1-M*Mᵀ)=0
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,ortho,Matrix.smul_mul,
      Matrix.one_mul]; exact sub_self _
  have idem : D*D=N • D := by
    change (N • 1-M*Mᵀ)*D=N • D
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,
      annihil,Matrix.mul_zero,sub_zero]
  have dot i j : (∑ k,D i k*D j k)=N*D i j := by
    have h := congrFun (congrFun idem i) j; rw [Matrix.mul_apply] at h
    convert h using 1; apply sum_congr rfl; intro k _; rw [flip j k]
  have norm i : (∑ k,(D i k)^2)=N := by simpa only [sq,diag,mul_one] using dot i i
  have bound i j : (D i j)^2 ≤ 1 := by
    have sqsum (s : ℝ) : 0 ≤ N+2*s*(N*D i j)+s^2*N := by
      have h := sum_nonneg (s := univ) (fun k _ ↦ sq_nonneg (D i k+s*D j k))
      have eq k : (D i k+s*D j k)^2=(D i k)^2+2*s*(D i k*D j k)+s^2*(D j k)^2 := by ring
      simp_rw [eq] at h; rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,norm,norm,dot] at h
      exact h
    have h := sqsum (-D i j); apply (mul_le_mul_iff_right₀ pos).mp; nlinarith only [h]
  have unit i j : (D i j)^2=1 := by
    have h : ∑ k,(1-(D i k)^2)=0 := by rw [sum_sub_distrib,norm]; simp [N]
    have e := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ sub_nonneg.mpr (bound i k))).mp h j (mem_univ _)
    linarith
  have pm i : z i=1 ∨ z i= -1 := by
    change D i o=1 ∨ D i o= -1; have h : (D i o-1)*(D i o+1)=0 := by linear_combination unit i o
    exact (mul_eq_zero.mp h).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have gram i j : D i j=z i*z j := by
    have zz : ∑ k,(D i k-D i o*D o k)^2=0 := by
      have e k : (D i k-D i o*D o k)^2=(D i k)^2-2*D i o*(D i k*D o k)+(D i o)^2*(D o k)^2 := by
        ring
      simp_rw [e]; rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,norm,norm,dot]
      linear_combination -N*unit i o
    have h := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp zz j (mem_univ _)
    change D i j=D i o*D j o; rw [flip j o]; nlinarith only [h,sq_nonneg (D i j-D i o*D o j)]
  refine ⟨pm,?_,?_⟩
  · funext c; exact congrFun (congrFun annihil c) o
  · intro y sy hy
    have dy : D *ᵥ y=N • y := by
      dsimp only [D]
      rw [sub_mulVec,← mulVec_mulVec,hy,mulVec_zero,sub_zero,Matrix.smul_mulVec,one_mulVec]
    have eq i : N*y i=z i*(∑ k,z k*y k) := by
      have h := congrFun dy i; rw [mulVec,dotProduct] at h; simp_rw [gram,mul_assoc] at h
      rw [← mul_sum] at h; exact h.symm
    have zo : z o=1 := diag o; have atO := eq o; rw [zo,one_mul] at atO
    rcases sy o with h|h
    · left; funext i; apply mul_left_cancel₀ pos.ne'; rw [eq,← atO,h]; ring
    · right; funext i; apply mul_left_cancel₀ pos.ne'; rw [eq,← atO,h]; change _=N* -z i; ring

end MathlibExt.Probability.OneMissingOrthogonalSeedColumn
