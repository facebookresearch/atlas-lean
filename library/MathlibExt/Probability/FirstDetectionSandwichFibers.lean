/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Time-resolved endpoint masses for arrival-dependent detection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.2, restricting walks, pp. 96–97. Vadhan propagates
finite walks and restricts paths. The arrival detector, two-bin sufficiency and odds criterion are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstDetectionSandwichFibers
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **First-detection table after a specified number of missed arrivals.**
Given any past ending at $i$, the next site is drawn from the same Markov kernel $P$;
$A$ is the immediate arrival-and-detection table. At each arrival use fixed finite miss
odds $x_j$ against
detection conditional on the site $j$ and all prior history.
Each missed transition then has mass $A_{ij}x_j$. Start the report with zero prior misses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.2, restricting walks, pp. 96–97. Vadhan propagates
a law through finite transition matrices. The time-resolved arrival detector is defined here. -/
def bin (A : Matrix I I ℝ) (x : I → ℝ) (n : ℕ) := (A*diagonal x)^n*A

/-- **Two detection-time bins determine the whole series without matrix invertibility.**
Fix a finite nonnegative immediate table. For nonnegative candidate miss odds, the
underlying kernel is obtained by restoring missed mass column by column. It is stochastic
precisely when the restored row sums are one. The second bin tests a diagonal matrix
between two copies of the immediate table. An odds perturbation invisible in that test is
invisible after any number of misses. These conditions characterize every compatible
stochastic kernel, including for singular immediate tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.2, restricting walks, pp. 96–97. Vadhan composes
walk transitions and restricts intermediate paths. The odds parametrization and sufficiency of
just two time bins are proved here. -/
theorem fibers (A : Matrix I I ℝ) (nonneg : ∀ i j, 0 ≤ A i j) (B : Matrix I I ℝ) :
    let K : (I → ℝ) → Matrix I I ℝ := fun x i j ↦ A i j*(1+x j)
    (∀ x y : I → ℝ,(∀ n,bin A x n=bin A y n) ↔ A*diagonal (x-y)*A=0) ∧
      ∀ x : I → ℝ,(∀ j,0 ≤ x j) → ∀ P : Matrix I I ℝ,
        ((∀ i j,0 ≤ P i j ∧ P i j/(1+x j)=A i j) ∧ (∀ i,(∑ j,P i j)=1) ∧
          (P*diagonal (fun j ↦ x j/(1+x j)))*A=B) ↔
        (P=K x ∧ (∀ i,(∑ j,A i j*x j)=1-∑ j,A i j) ∧ bin A x 1=B) := by
  intro K
  have form (x : I → ℝ) n : bin A x n=A*(diagonal x*A)^n := by
    induction n with
    | zero => simp [bin]
    | succ n ih =>
      change (A*diagonal x)^(n+1)*A=_
      rw [pow_succ',Matrix.mul_assoc,show (A*diagonal x)^n*A=_ from ih,pow_succ']
      simp only [Matrix.mul_assoc]
  have first (x : I → ℝ) : bin A x 1=A*diagonal x*A := by simp [bin]
  constructor
  · intro x y; have delta : A*diagonal (x-y)*A=A*diagonal x*A-A*diagonal y*A := by
      rw [show diagonal (x-y)=diagonal x-diagonal y from (diagonal_sub ..).symm,mul_sub,sub_mul]
    rw [delta,sub_eq_zero]; constructor
    · intro h; simpa only [first] using h 1
    · intro h n; induction n with
      | zero => simp [bin]
      | succ n ih =>
        have nextBin (w : I → ℝ) : bin A w (n+1)=A*diagonal w*bin A w n := by
          dsimp only [bin]; rw [pow_succ',Matrix.mul_assoc]
        rw [nextBin,nextBin,ih,form y n,← Matrix.mul_assoc,← Matrix.mul_assoc,h]
  · intro x nx P; have nz j : 1+x j≠0 := by linarith [nx j]
    have ker : (∀ i j,0 ≤ P i j ∧ P i j/(1+x j)=A i j) ↔ P=K x := by
      constructor
      · intro h; ext i j; exact (div_eq_iff (nz j)).mp (h i j).2
      · rintro rfl; intro i j; dsimp [K]; refine ⟨mul_nonneg (nonneg i j) (by linarith [nx j]),?_⟩
        exact mul_div_cancel_right₀ _ (nz j)
    rw [ker]; by_cases eq : P=K x <;> simp only [eq,false_and]
    subst P
    have row i : (∑ j,K x i j)=(∑ j,A i j)+∑ j,A i j*x j := by
      dsimp [K]; simp_rw [mul_add,mul_one,sum_add_distrib]
    have missed : (K x : Matrix I I ℝ)*diagonal (fun j ↦ x j/(1+x j))=A*diagonal x := by
      ext i j; rw [mul_diagonal,mul_diagonal]; dsimp [K]; field_simp [nz j]
    rw [missed,first]; simp_rw [row]; simp only [true_and]
    constructor <;> rintro ⟨r,b⟩ <;> refine ⟨?_,b⟩ <;>
      intro i <;> linarith only [r i]

end MathlibExt.Probability.FirstDetectionSandwichFibers
