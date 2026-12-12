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
# Identifying a walk from all ordered hitting times

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and walk transition matrices, pp. 35–37. Vadhan defines finite-walk
hitting times and transitions. The matrix inversion and recovery of the hidden stationary law from
the full first-step table are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AllTargetPassageTableInverse
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]

/-- **Inverse-passage weight vector.** Apply the inverse of the observed hitting-time table to the
constant-one vector. Under the hypotheses of `recover` the normalized weights are the stationary
law; the definition alone does not assert that the matrix is invertible or that the weights have a
nonzero sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and walk transition matrices, pp. 35–37. Vadhan's hitting time is the least
number of steps after which, for the worst pair of start and target, the target has been visited
with probability at least one half. This inverse-table statistic is defined here. -/
noncomputable def weights (H : Matrix I I ℝ) := H⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))

/-- **A full set of directed hitting times determines the walk.** On at least two
finite states assume a row-stochastic transition matrix and a positive normalized stationary
law. The observed real table has zero diagonal, strictly positive off-diagonal entries and
satisfies the off-target first-step balances. It is invertible. Normalizing its inverse-passage
weights recovers the stationary probabilities, and one explicit formula then recovers the
entire transition matrix. No reversibility or double stochasticity is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and walk transition matrices, pp. 35–37. Vadhan studies hitting times and
walk transition matrices. The reconstruction from the full first-step table is proved here. -/
theorem recover (P H : Matrix I I ℝ) (p : I → ℝ) (pos : ∀ i, 0 < p i)
    (unit : (∑ i, p i) = 1) (row : ∀ i, (∑ j, P i j) = 1) (stat : p ᵥ* P = p)
    (zero : ∀ i, H i i = 0) (strict : ∀ i j, i ≠ j → 0 < H i j)
    (first : ∀ i j, i ≠ j → H i j = 1 + (P * H) i j) :
    let w := weights H; let J : Matrix I I ℝ := fun _ _ ↦ 1
    IsUnit H ∧ (∑ i,w i)≠0 ∧ (∀ i,p i=w i/(∑ j,w j)) ∧
      P=1-(J-diagonal (fun i ↦ (∑ j,w j)/w i))*H⁻¹ := by
  classical
  intro w J; let A := (1-P)*H
  have off i j (ne : i≠j) : A i j=1 := by
    dsimp [A]; rw [sub_mul,one_mul]; change H i j-(P*H) i j=1
    linarith only [first i j ne]
  have stationary : p ᵥ* A=0 := by
    rw [← vecMul_vecMul,vecMul_sub,vecMul_one,stat,sub_self,zero_vecMul]
  have diag i : p i*(1-A i i)=1 := by
    have z := congrFun stationary i; change (∑ j,p j*A j i)=0 at z
    have s : (∑ j,p j*(1-A j i))=1 := by simp_rw [mul_sub,mul_one,sum_sub_distrib,unit,z,sub_zero]
    rw [Fintype.sum_eq_single i (fun j ne ↦ by simp [off j i ne])] at s; exact s
  have mat : A=J-diagonal (fun i ↦ (p i)⁻¹) := by
    ext i j; change A i j=1-(diagonal fun k ↦ (p k)⁻¹) i j
    by_cases eq : i=j
    · subst j; rw [diagonal_apply_eq]; field_simp [(pos i).ne']; linarith only [diag i]
    · simp [off i j eq,eq]
  have nullA (v : I → ℝ) (z : A *ᵥ v=0) i : v i=(∑ j,v j)*p i := by
    rw [mat,sub_mulVec] at z; have e := congrFun z i
    change (∑ j,(1:ℝ)*v j)-((diagonal fun i ↦ (p i)⁻¹) *ᵥ v) i=0 at e
    rw [mulVec_diagonal] at e; simp only [one_mul] at e; field_simp [(pos i).ne'] at e
    linarith only [e]
  have nullH (v : I → ℝ) (z : H *ᵥ v=0) : v=0 := by
    have av : A *ᵥ v=0 := by rw [← mulVec_mulVec,z,mulVec_zero]
    let c := ∑ i,v i; have e : v=c • p := funext (nullA v av)
    obtain ⟨i,j,ne⟩ := exists_pair_ne I
    have hp : 0<(H *ᵥ p) i := by
      apply sum_pos' _ ⟨j,mem_univ _,mul_pos (strict i j ne) (pos j)⟩
      intro k _; by_cases h : i=k; · subst k; simp [zero]
      exact mul_nonneg (strict i k h).le (pos k).le
    rw [e,mulVec_smul] at z; have g := congrFun z i; change c*(H *ᵥ p) i=0 at g
    rw [e,(mul_eq_zero.mp g).resolve_right hp.ne',zero_smul]
  have hu : IsUnit H := mulVec_injective_iff_isUnit.mp fun x y h ↦ sub_eq_zero.mp
    (nullH (x-y) (by rw [mulVec_sub,h,sub_self]))
  have inv := H.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det H).mp hu)
  have hw : H *ᵥ w=fun _ ↦ 1 := by dsimp [w,weights]; rw [mulVec_mulVec,inv,one_mulVec]
  have aw : A *ᵥ w=0 := by
    rw [← mulVec_mulVec,hw,sub_mulVec,one_mulVec]; funext i; dsimp [mulVec,dotProduct]; simp [row]
  have value := nullA w aw; have nz : (∑ i,w i)≠0 := by
    intro z; have nw : w=0 := funext fun i ↦ by simp [value i,z]
    rw [nw,mulVec_zero] at hw; have h := congrFun hw (Classical.arbitrary I); norm_num at h
  have probs i : p i=w i/(∑ j,w j) := (eq_div_iff nz).mpr (by rw [value i,mul_comm])
  have reciprocal i : (∑ j,w j)/w i=(p i)⁻¹ := by rw [value i]; field_simp [nz,(pos i).ne']
  refine ⟨hu,nz,probs,?_⟩; simp_rw [reciprocal]; rw [← mat]; dsimp [A]
  rw [Matrix.mul_assoc,inv,mul_one]; abel

end MathlibExt.Probability.AllTargetPassageTableInverse
