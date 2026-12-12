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
# Invisible statewise stopping and jump-chain identification

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite directed walks and transition matrices, pp. 35–37. Vadhan uses transition matrices
for finite walks. The state-dependent terminal observation and the recovered jump proportions are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PrivateStopJumpChainRecovery
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Terminal-state balance as a matrix equation.** For positive odds $t$ and a stochastic $P$ it
has this reading: in state $i$ the ratio of stopping to continuing is $t_i$, on continuation use a
row of $P$, and the resulting terminal table $H$ has a direct stopping term on its diagonal and a
one-step continuation term.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite directed walks and transition matrices, pp. 35–37. Vadhan uses transition matrices
to model walks. The hidden statewise odds and terminal equation are defined here. -/
def balance (H P : Matrix I I ℝ) (t : I → ℝ) :=
  (1+diagonal t)*H=diagonal t+P*H

/-- **Terminal observations determine jump destinations, with holding generally undetermined for
unknown odds on rows with $B_{ii}>1$.** Assume an invertible finite terminal table with row sums
one. Write $B$ for its inverse. Positive local stopping odds $t_i$ fit a nonnegative stochastic
transition table exactly when every off-diagonal entry of $B$ is nonpositive and $t_i(B_{ii}-1) ≤ 1$
in each row. For any such odds the transition table is unique. Where $B_{ii}>1$, conditioning on a
move removes all odds dependence: its destination law has masses $-B_{ij}/(B_{ii}-1)$ for $j≠i$.
Forbidding a holding step in that row identifies its odds as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite directed walks and transition matrices, pp. 35–37. Vadhan describes finite walk
matrices. The local-odds feasibility interval and identification of the moving part from terminal
observations are proved here. -/
theorem jump (H : Matrix I I ℝ) (unit : IsUnit H.det) (row : ∀ i, (∑ j, H i j) = 1)
    (t : I → ℝ) (pos : ∀ i, 0 < t i) :
    let B := H⁻¹; let Q := 1+diagonal t*(1-B)
    let ok := fun P : Matrix I I ℝ ↦ balance H P t ∧ (∀ i j,0 ≤ P i j) ∧ ∀ i,(∑ j,P i j)=1
    (∀ P,balance H P t ↔ P=Q) ∧
      ((∃ P,ok P) ↔ (∀ i j,i≠j → B i j ≤ 0) ∧ ∀ i,t i*(B i i-1) ≤ 1) ∧
      ∀ P,ok P → ∀ i,1 < B i i → (P i i=0 ↔ t i=1/(B i i-1)) ∧
        ∀ j,i≠j → P i j/(1-P i i)= -B i j/(B i i-1) := by
  classical
  intro B Q ok; have left : B*H=1 := H.nonsing_inv_mul unit
  have right : H*B=1 := H.mul_nonsing_inv unit
  have id P : balance H P t ↔ P=Q := by
    constructor
    · intro eq; have m := congrArg (fun M : Matrix I I ℝ ↦ M*B) eq
      change ((1+diagonal t)*H)*B=(diagonal t+P*H)*B at m
      rw [Matrix.mul_assoc,right,Matrix.mul_one,Matrix.add_mul,
        Matrix.mul_assoc,right,Matrix.mul_one] at m
      dsimp [Q]; rw [Matrix.mul_sub,Matrix.mul_one]; calc P=diagonal t*B+P-diagonal t*B := by abel
           _ = _ := by rw [← m]; abel
    · rintro rfl; dsimp [balance,Q]
      rw [Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc,Matrix.sub_mul,left]
      simp only [Matrix.one_mul]; abel_nf; noncomm_ring
  let one : I → ℝ := fun _ ↦ 1
  have rows : H.mulVec one=one := by funext i; simpa [one,Matrix.mulVec,dotProduct] using row i
  have bsum i : (∑ j,B i j)=1 := by
    have e : B.mulVec one=one := by
      calc B.mulVec one=B.mulVec (H.mulVec one) := congrArg _ rows.symm
           _ = one := by rw [Matrix.mulVec_mulVec,left,Matrix.one_mulVec]
    simpa [one,Matrix.mulVec,dotProduct] using congrFun e i
  have formula i j : Q i j=(if i=j then 1 else 0)+t i*((if i=j then 1 else 0)-B i j) := by
    simp [Q,Matrix.diagonal_mul,Matrix.one_apply]
  have diag i : Q i i=1-t i*(B i i-1) := by rw [formula]; simp; ring
  have off i j (ne : i≠j) : Q i j= -t i*B i j := by rw [formula]; simp [ne]
  have norm i : (∑ j,Q i j)=1 := by
    simp_rw [formula,sum_add_distrib,← mul_sum,sum_sub_distrib,bsum]; simp
  refine ⟨id,⟨?_,?_⟩,?_⟩
  · rintro ⟨P,h,nn,_⟩; obtain rfl := (id _).mp h; constructor
    · intro i j ne; have v := nn i j; rw [off i j ne] at v
      by_contra! p; linarith only [mul_pos (pos i) p,v]
    · intro i; have v := nn i i; rw [diag] at v; linarith
  · rintro ⟨o,d⟩; refine ⟨Q,(id _).mpr rfl,?_,norm⟩; intro i j; by_cases e : i=j
    · subst j; rw [diag]; linarith only [d i]
    · rw [off _ _ e]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (pos i).le) (o _ _ e)
  · rintro P ⟨h,_,_⟩ i gt; obtain rfl := (id _).mp h; have den := (sub_pos.mpr gt).ne'
    rw [diag,eq_div_iff den]; constructor
    · constructor <;> intro eq <;> linarith only [eq]
    · intro j ne; rw [off i j ne]; field_simp [(pos i).ne',den]; ring

end MathlibExt.Probability.PrivateStopJumpChainRecovery
