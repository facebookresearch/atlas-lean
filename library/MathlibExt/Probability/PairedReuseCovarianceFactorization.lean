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
# Three covariance tables for calibrating reused samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, covariance expansion for sampling, pp. 68–69. Vadhan analyzes sample averages by expanding
their variance. The independently routed panel model, fit criterion and recovery are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedReuseCovarianceFactorization
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Covariance fit of two panels that can independently reuse banked scores.**
Bank scores are independent and centered with variance $v_i$. Reuse weights $U_{ij}$ and
$V_{ik}$ are marginal chances that panel sites choose source $i$. Routing choices are jointly
independent of all score values. Private replacements are centered and uncorrelated with bank
scores and with replacements across panels. Independent choices across panels multiply the reuse
weights when both sites select the same score. Only the three cross-covariance tables are modeled
here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, covariance expansion for sampling, pp. 68–69. Vadhan expands covariances of sampled sums.
The independently routed reuse model is defined here. -/
def fits (A B C : Matrix I I ℝ) (v : I → ℝ) (U V : Matrix I I ℝ) :=
  A=diagonal v*U ∧ B=diagonal v*V ∧ C=U.transpose*diagonal v*V

/-- **Three cross-covariances separate source variance from reuse probabilities.**
For finite square panels assume both bank-to-panel tables are nonsingular. A probabilistic
fit requires strictly positive variances, nonnegative site weights and at most unit weight
in each column. After whitening by the two measured tables the remaining cross-covariance
must be diagonal with positive diagonal entries. Their reciprocals give the variances and
row scaling gives both reuse tables; the column conditions are the only remaining tests.
Without the panel-to-panel measurement even one site need not determine the variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, covariance expansion for sampling, pp. 68–69. Vadhan treats covariance in finite
sampling. This diagonal test for latent reuse weights and its two-table obstruction are proved
here. -/
theorem identify (A B C : Matrix I I ℝ) [Invertible A] [Invertible B] :
    let W := A⁻¹.transpose*C*B⁻¹; let d := fun i ↦ W i i
    let good := fun (U : Matrix I I ℝ) ↦ (∀ i j,0 ≤ U i j) ∧ ∀ j,(∑ i,U i j) ≤ 1
    (∀ v U V,(∀ i,0 < v i) → fits A B C v U V →
      W=diagonal (fun i ↦ (v i)⁻¹) ∧ U=diagonal d*A ∧ V=diagonal d*B) ∧
      ((∃ v U V,(∀ i,0 < v i) ∧ good U ∧ good V ∧ fits A B C v U V) ↔
        (∀ i,0 < d i) ∧ W=diagonal d ∧ good (diagonal d*A) ∧ good (diagonal d*B)) ∧
      ((1:ℝ)*(1/2)=2*(1/4) ∧ (1:ℝ)*(1/2)^2≠2*(1/4)^2) := by
  classical
  intro W d good
  have cancel (v : I → ℝ) (nz : ∀ i,v i≠0) : diagonal (fun i ↦ (v i)⁻¹)*diagonal v=1 := by
    rw [diagonal_mul_diagonal]; apply congrArg diagonal; funext i; exact inv_mul_cancel₀ (nz i)
  have core v U V (pos : ∀ i,0 < v i) (fit : fits A B C v U V) :
      W=diagonal (fun i ↦ (v i)⁻¹) ∧ U=diagonal d*A ∧ V=diagonal d*B := by
    obtain ⟨a,b,c⟩ := fit; let D : Matrix I I ℝ := diagonal (fun i ↦ (v i)⁻¹)
    have z := cancel v (fun i ↦ (pos i).ne'); change D*diagonal v=1 at z
    have u : U=D*A := by rw [a,← mul_assoc,z,one_mul]
    have y : V=D*B := by rw [b,← mul_assoc,z,one_mul]
    have ct : C=A.transpose*D*B := by
      rw [c,mul_assoc,← b,u,transpose_mul]; simp [D]
    have left : A⁻¹.transpose*A.transpose=1 := by
      rw [← transpose_mul,mul_inv_of_invertible,transpose_one]
    have w : W=D := by
      dsimp only [W]; rw [ct,← mul_assoc,← mul_assoc,left,one_mul,
        mul_assoc,mul_inv_of_invertible,mul_one]
    have di : diagonal d=D := by ext i j; dsimp [d]; rw [w]; simp [D,diagonal_apply]
    exact ⟨w,by rwa [di],by rwa [di]⟩
  refine ⟨core,⟨?_,?_⟩,by norm_num⟩
  · rintro ⟨v,U,V,p,gu,gv,f⟩; obtain ⟨w,u,y⟩ := core v U V p f
    have de : ∀ i,d i=(v i)⁻¹ := fun i ↦ by dsimp only [d]; rw [w,diagonal_apply_eq]
    have wd : W=diagonal d := by rw [show d=(fun i ↦ (v i)⁻¹) from funext de]; exact w
    exact ⟨fun i ↦ de i ▸ inv_pos.mpr (p i),wd,u ▸ gu,y ▸ gv⟩
  · rintro ⟨p,w,gu,gv⟩; let E := diagonal d
    have z : diagonal (fun i ↦ (d i)⁻¹)*E=1 := cancel d (fun i ↦ (p i).ne')
    have c : A.transpose*W*B=C := by
      dsimp only [W]; rw [← mul_assoc,← mul_assoc,← transpose_mul,inv_mul_of_invertible,
        transpose_one,one_mul,mul_assoc,inv_mul_of_invertible,mul_one]
    refine ⟨fun i ↦ (d i)⁻¹,E*A,E*B,fun i ↦ inv_pos.mpr (p i),gu,gv,?_,?_,?_⟩
    · rw [← mul_assoc,z,one_mul]
    · rw [← mul_assoc,z,one_mul]
    · rw [← c,w,transpose_mul]; change A.transpose*E*B=(A.transpose*E.transpose)*_*(_*_)
      have tr : E.transpose=E := diagonal_transpose _
      rw [tr,mul_assoc (A.transpose*E),← mul_assoc (diagonal _) E B,z,one_mul]

end MathlibExt.Probability.PairedReuseCovarianceFactorization
