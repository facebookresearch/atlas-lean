/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Statewise switching and the stationary reference law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, pp. 35–37. Vadhan models finite walks with transition matrices.
The two-kernel local selector and stationarity test are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.StatewiseKernelSelectorEnergy
open Finset
variable {I : Type*} [Fintype I]

/-- **State-dependent choice of a transition row.** At state $i$ the selector
chooses the first row with probability $a_i$ and the second with the remaining probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, pp. 35–37. Vadhan represents finite transitions by matrices.
The selector is defined here. -/
def switch (P Q : I → I → ℝ) (a : I → ℝ) (i j : I) := a i*P i j+(1-a i)*Q i j

/-- **Stationarity and energy of a local row selector.** For two stochastic tables
reversible under the same nonnegative weights, assume the first has at least as much flow
off the diagonal on every edge. The reference weights are stationary for the mixed rows
exactly when the selector is constant across each strictly increased edge. Twice the negative
pairing of the selector with its incoming mass defect equals a sum of squared differences.
The identities extend to signed row entries or selector values outside the probability range
provided the rows sum to one and the stated flow dominance holds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, pp. 35–37. Vadhan describes finite walk matrices. The dominance
test and exact selector energy are proved here. -/
theorem energy (P Q : I → I → ℝ) (w a : I → ℝ)
    (pr : ∀ i, (∑ j, P i j) = 1) (qr : ∀ i, (∑ j, Q i j) = 1)
    (rp : ∀ i j, w i * P i j = w j * P j i) (rq : ∀ i j, w i * Q i j = w j * Q j i)
    (dom : ∀ i j, i ≠ j → 0 ≤ w i * (P i j - Q i j)) :
    let d := fun i j ↦ w i*(P i j-Q i j)
    let err := fun j ↦ (∑ i,w i*switch P Q a i j)-w j
    (∀ j,err j=∑ i,d i j*(a i-a j)) ∧
      -2*(∑ j,a j*err j)=(∑ j,∑ i,d i j*(a i-a j)^2) ∧
      ((∀ j,err j=0) ↔ ∀ i j,0 < d i j → a i=a j) := by
  classical
  intro d err
  have sym i j : d i j=d j i := by dsimp [d]; linear_combination rp i j-rq i j
  have col (K : I → I → ℝ) (row : ∀ i,(∑ j,K i j)=1)
      (rev : ∀ i j,w i*K i j=w j*K j i) j : (∑ i,w i*K i j)=w j := by
    simp_rw [rev _ j]; rw [← mul_sum,row,mul_one]
  have diff j : (∑ i,d i j)=0 := by
    dsimp [d]; simp_rw [mul_sub]; rw [sum_sub_distrib,col P pr rp,col Q qr rq,sub_self]
  have defect j : err j=∑ i,d i j*(a i-a j) := by
    have cell i : w i*switch P Q a i j=d i j*a i+w i*Q i j := by dsimp [switch,d]; ring
    dsimp [err]; simp_rw [cell,mul_sub]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,diff,col Q qr rq]; ring
  let K := fun i j ↦ a j*(d i j*(a i-a j))
  have dot : (∑ j,a j*err j)=∑ j,∑ i,K i j := by simp only [defect,mul_sum,K]
  have cell i j : d i j*(a i-a j)^2= -(K i j+K j i) := by dsimp [K]; rw [sym j i]; ring
  have en : -2*(∑ j,a j*err j)=∑ j,∑ i,d i j*(a i-a j)^2 := by
    simp_rw [cell,sum_neg_distrib,sum_add_distrib]; rw [sum_comm (f := fun j i ↦ K j i),dot]; ring
  have nn i j : 0 ≤ d i j*(a i-a j)^2 := by
    by_cases e : i=j; · simp [e]
    exact mul_nonneg (dom _ _ e) (sq_nonneg _)
  refine ⟨defect,en,⟨?_,?_⟩⟩
  · intro zero i j pos; simp only [zero,mul_zero,sum_const_zero] at en
    have row := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sum_nonneg (fun i _ ↦ nn i j))).mp en.symm
    have hit := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i j)).mp
      (row j (mem_univ j)) i (mem_univ i)
    have zz := (mul_eq_zero.mp hit).resolve_left pos.ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp zz)
  · intro equal j; rw [defect]; apply sum_eq_zero; intro i _; by_cases e : i=j
    · simp [e]
    · rcases (dom i j e).eq_or_lt with z|p
      · change 0=d i j at z; rw [← z,zero_mul]
      · simp [equal i j p]

end MathlibExt.Probability.StatewiseKernelSelectorEnergy
