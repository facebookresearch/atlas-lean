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
# Auditing a shared latent bucket law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and collisions, pp. 64, 66–67; §6.1.1, Definition 6.2, p. 169.
Vadhan defines pairwise independent address functions and statistical difference. The
latent-environment model and collision audit are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.LatentAddressCollisionAudit
open Finset
variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]

/-- **Shared-environment address mass.** The value at an address vector $x$ is
$\sum_s p_s\prod_i q_s(x_i)$. When $p$ and every $q_s$ are nonnegative and sum to one, this is
the joint law of the addresses when one environment is drawn from $p$ and all addresses are
then drawn independently from its bucket law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and collisions, pp. 64, 66–67; §6.1.1, Definition 6.2, p. 169.
Vadhan defines independence of hash addresses under a random seed. The conditionally independent
shared-environment model is defined here. -/
noncomputable def batch (p : S → ℝ) (q : S → B → ℝ) (n : ℕ) (x : Fin n → B) :=
  ∑ s,p s*∏ i,q s (x i)

/-- **Two-key collisions audit independence at every batch size.** Under finite
normalized nonnegative environment and bucket laws, subtract the fresh-environment
collision rate from the shared-environment rate. The difference equals a sum of bucket
variances, and vanishes exactly when every finite shared batch has its fresh product law.
The full two-key variation equals this collision excess plus the positive off-diagonal
covariance mass. Thus testing just equality captures the full variation exactly when all
off-diagonal covariances are nonpositive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and collisions, pp. 64, 66–67; §6.1.1, Definition 6.2, p. 169.
Vadhan defines pairwise independence, collision probabilities and statistical difference. The
latent-law audit and equality-test comparison are proved here. -/
theorem audit (p : S → ℝ) (q : S → B → ℝ) (nn : ∀ s, 0 ≤ p s) (norm : ∑ s, p s = 1)
    (row : ∀ s, (∑ b, q s b) = 1) :
    let m := fun b ↦ ∑ s,p s*q s b
    let d := fun a b ↦ (∑ s,p s*(q s a*q s b))-m a*m b
    let excess := ∑ b,d b b; let rest := ∑ a,∑ b,if a=b then 0 else max (d a b) 0
    let tv := (∑ a,∑ b,|d a b|)/2
    excess=(∑ b,∑ s,p s*(q s b-m b)^2) ∧ 0≤excess ∧
      (excess=0 ↔ ∀ n (x : Fin n → B),batch p q n x=∏ i,m (x i)) ∧
      tv=excess+rest ∧ (tv=excess ↔ ∀ a b,a≠b → d a b≤0) := by
  classical
  intro m d excess rest tv
  have var b : d b b=∑ s,p s*(q s b-m b)^2 := by
    have cell s : p s*(q s b-m b)^2=p s*(q s b*q s b)-2*m b*(p s*q s b)+p s*(m b)^2 := by ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,norm]
    dsimp only [d]; change _= _-2*m b*m b+1*m b^2; ring
  have diag b : 0≤d b b := var b ▸ sum_nonneg (fun s _ ↦ mul_nonneg (nn s) (sq_nonneg _))
  have mean : ∑ b,m b=1 := by dsimp [m]; rw [sum_comm]; simp_rw [← mul_sum,row,mul_one,norm]
  have zero a : (∑ b,d a b)=0 := by
    dsimp only [d]; rw [sum_sub_distrib,sum_comm]; simp_rw [← mul_sum,row,mul_one,mean]
    change m a-m a*1=0; ring
  have id : tv=excess+rest := by
    have pt a b : |d a b|=
        2*((if a=b then d a a else 0)+(if a=b then 0 else max (d a b) 0))-d a b := by
      by_cases eq : a=b
      · subst b; simp [abs_of_nonneg (diag a)]; ring
      · simp only [eq,ite_false,zero_add]; by_cases h : 0≤d a b
        · rw [abs_of_nonneg h,max_eq_left h]; ring
        · rw [abs_of_nonpos (le_of_not_ge h),max_eq_right (le_of_not_ge h)]; ring
    have inner a : (∑ b,|d a b|)=2*(d a a+∑ b,if a=b then 0 else max (d a b) 0) := by
      simp_rw [pt,sum_sub_distrib,← mul_sum,sum_add_distrib]; rw [zero]; simp
    dsimp only [tv]; simp_rw [inner,← mul_sum,sum_add_distrib]; change 2*(excess+rest)/2=_; ring
  refine ⟨sum_congr rfl (fun b _ ↦ var b),sum_nonneg (fun b _ ↦ diag b),⟨?_,?_⟩,id,?_⟩
  · intro z n x; have flat b s (ps : 0<p s) : q s b=m b := by
      have v := (sum_eq_zero_iff_of_nonneg (fun b _ ↦ diag b)).mp z b (mem_univ _); rw [var] at v
      have w := (sum_eq_zero_iff_of_nonneg
        (fun s _ ↦ mul_nonneg (nn s) (sq_nonneg (q s b-m b)))).mp v s (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp w).resolve_left ps.ne'))
    dsimp [batch]; calc
      _ = ∑ s,p s*(∏ i,m (x i)) := sum_congr rfl (fun s _ ↦ by
        by_cases h : p s=0; · simp [h]
        simp_rw [flat _ s (lt_of_le_of_ne (nn s) (Ne.symm h))])
      _ = _ := by rw [← sum_mul,norm,one_mul]
  · intro prod; apply sum_eq_zero; intro b _; have pair := prod 2 (fun _ ↦ b)
    simp only [batch,prod_const,card_univ,Fintype.card_fin,sq] at pair; dsimp [d]; linarith
  · rw [id]; have ge a b : 0≤(if a=b then 0 else max (d a b) 0) := by split_ifs <;> simp
    constructor
    · intro eq a b ne; have z : rest=0 := by linarith
      have r := (sum_eq_zero_iff_of_nonneg
        (fun a _ ↦ sum_nonneg (fun b _ ↦ ge a b))).mp z a (mem_univ _)
      have u := (sum_eq_zero_iff_of_nonneg (fun b _ ↦ ge a b)).mp r b (mem_univ _)
      rw [ite_eq_right ne] at u; linarith [le_max_left (d a b) 0]
    · intro h; suffices rest=0 by linarith
      apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _; split_ifs with ne
      · rfl
      · exact max_eq_right (h a b ne)

end MathlibExt.Combinatorics.LatentAddressCollisionAudit
