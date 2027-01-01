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
# One and two detection attempts per visit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices of finite walks, pp. 35–37. Vadhan defines a transition matrix and
propagates row laws. The two next-record equations and unknown-efficiency inverse are developed
here.
-/

@[expose] public section
namespace MathlibExt.Probability.DoubledVisitNextRecordKernel
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **First-step equation for arrivals recorded by site-dependent detectors.** After
moving by $P$, an arrival at site $j$ is recorded with chance $d_j$. Otherwise start the
same next-record experiment at $j$. The matrix $K$ reports the destination, not the elapsed time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices of finite walks, pp. 35–37. Vadhan propagates row laws using a walk
matrix. The next-retained-arrival equation is defined here. -/
def fits (P K : Matrix I I ℝ) (d : I → ℝ) :=
  K = P * (diagonal d + (1 - diagonal d) * K)

private theorem formula (P K : Matrix I I ℝ) [Invertible P] [Invertible K] (d : I → ℝ)
    (h : fits P K d) : P⁻¹ = 1 + diagonal d * (K⁻¹ - 1) := by
  have e := congrArg (fun M : Matrix I I ℝ ↦ P⁻¹*M*K⁻¹) h
  change P⁻¹*K*K⁻¹=P⁻¹*(P*(diagonal d+(1-diagonal d)*K))*K⁻¹ at e
  rw [mul_assoc,Matrix.mul_inv_of_invertible,mul_one,← mul_assoc,Matrix.inv_mul_of_invertible,
    one_mul,add_mul,mul_assoc,Matrix.mul_inv_of_invertible,mul_one] at e
  rw [mul_sub,mul_one]; rw [e]; abel

/-- **Double detection reconstructs the walk even at detector-blind absorbing rows.**
Assume positive detection chances at most one and nonsingular transition and observed
matrices. One and two independent attempts give site chances $d$ and $d(2-d)$. At a nonzero
entry of the double-attempt inverse contrast, the ratio of the single to double contrasts
is $2-d$. Zero contrast rows are exactly absorbing rows of the walk. The choice of detector
chance on such a row drops out of the inverse formula. Thus the walk itself is identified.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices of finite walks, pp. 35–37. Vadhan gives the finite walk matrix. The
single- and double-attempt detector calibration from next-record destinations is proved here. -/
theorem identify (P K L : Matrix I I ℝ) [Invertible P] [Invertible K] [Invertible L]
    (d : I → ℝ) (ok : ∀ i, 0 < d i ∧ d i ≤ 1) (one : fits P K d)
    (two : fits P L (fun i ↦ d i * (2 - d i))) :
    let A := K⁻¹-1; let B := L⁻¹-1
    (∀ i j,B i j≠0 → d i=2-A i j/B i j) ∧
      (∀ i,(∀ j,B i j=0) ↔ ∀ j,P i j=(1 : Matrix I I ℝ) i j) ∧
      (∀ e : I → ℝ,(∀ i j,B i j≠0 → e i=2-A i j/B i j) →
        P=(1+diagonal e*A)⁻¹) := by
  intro A B
  have f := formula P K d one; have g := formula P L _ two
  have entry i j : d i*A i j=(d i*(2-d i))*B i j := by
    have z := congrArg (fun M : Matrix I I ℝ ↦ M i j) (f.symm.trans g)
    simpa only [Matrix.add_apply,Matrix.diagonal_mul,add_right_inj] using z
  have scale i j : A i j=(2-d i)*B i j := by
    apply mul_left_cancel₀ (ok i).1.ne'; rw [← mul_assoc]; exact entry i j
  have recover i j (nz : B i j≠0) : d i=2-A i j/B i j := by
    rw [scale,mul_div_cancel_right₀ _ nz]; ring
  have fixed (M N : Matrix I I ℝ) (inv : M*N=1) i (row : ∀ j,M i j=(1 : Matrix I I ℝ) i j) :
      ∀ j,N i j=(1 : Matrix I I ℝ) i j := by
    intro j; have z := congrArg (fun m : Matrix I I ℝ ↦ m i j) inv
    change (∑ k,M i k*N k j)=_ at z; simp_rw [row] at z
    change ((1 : Matrix I I ℝ)*N) i j=_ at z; simpa using z
  refine ⟨recover,?_,?_⟩
  · intro i; constructor
    · intro zero; apply fixed P⁻¹ P (Matrix.inv_mul_of_invertible P) i
      intro j; rw [g,Matrix.add_apply,Matrix.diagonal_mul]
      change _+_*B i j=_; rw [zero,mul_zero,add_zero]
    · intro row j; have v := fixed P P⁻¹ (Matrix.mul_inv_of_invertible P) i row j
      rw [g,Matrix.add_apply,Matrix.diagonal_mul] at v
      change _+d i*(2-d i)*B i j=_ at v
      have zero : d i*(2-d i)*B i j=0 := by linarith only [v]
      exact (mul_eq_zero.mp zero).resolve_left
        (mul_ne_zero (ok i).1.ne' (by linarith [(ok i).2]))
  · intro e read; have same : diagonal e*A=diagonal d*A := by
      ext i j; rw [Matrix.diagonal_mul,Matrix.diagonal_mul]; by_cases z : B i j=0
      · rw [scale,z,mul_zero,mul_zero,mul_zero]
      · rw [read i j z,← recover i j z]
    rw [same,← f,Matrix.inv_inv_of_invertible]

end MathlibExt.Probability.DoubledVisitNextRecordKernel
