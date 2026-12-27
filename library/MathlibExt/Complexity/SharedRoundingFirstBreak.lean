/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The first excess-covariance break locates an unknown shared rounding jump.**
Two independent readings have a common nonnegative integer law with positive mass at zero.
Round each upward by either zero or an unknown positive integer $k$, with unknown jump
probability $w$ strictly between zero and one. With unknown probability $r$ in $(0,1]$
the two readings reuse the same rounding decision; otherwise the decisions are independent.
At each integer threshold read the single rounded CDF $S$ and the CDF of their maximum.
Writing $M$ for the maximum CDF, set $B(i)=\sqrt{M(i)-S(i)^2}$.
The first index with $B(0)S(i)-S(0)B(i)>0$ is exactly $k$. There the contrast divided by
$B(0)$ gives the latent mass at zero. These readings then determine both probabilities
and the unrounded CDF at every threshold, with no need to bound its support. Algebraically
it suffices that the input table is nondecreasing and strictly positive at zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The first-break rounding reconstruction is derived here. -/
theorem shared_rounding_first_break (k : ℕ) (hk : 0 < k) (F : ℕ → ℝ) (inc : Monotone F)
    (mass : 0 < F 0) (w r : ℝ) (pw : w ∈ Ioo (0 : ℝ) 1) (pr : r ∈ Ioc (0 : ℝ) 1) :
    let prev := fun i => if k ≤ i then F (i-k) else 0
    let S := fun i => (1-w)*F i+w*prev i
    let M := fun i => r*((1-w)*(F i)^2+w*(prev i)^2)+(1-r)*(S i)^2
    let B := fun i => Real.sqrt (M i-(S i)^2)
    let D := fun i => B 0*S i-S 0*B i
    let u := D k / B 0
    let b := 1-S 0/u
    let g := B 0/u
    (∀ i,0<D i ↔ k ≤ i) ∧ u=F 0 ∧ b=w ∧ 0<g ∧ g^2/(b*(1-b))=r ∧
      ∀ i,F i=S i+(b/g)*B i := by
  intro prev S M B D u b g
  let gain := Real.sqrt (r*w*(1-w))
  have z := mul_pos (mul_pos pr.1 pw.1) (sub_pos.mpr pw.2)
  have gp : 0<gain := Real.sqrt_pos.mpr z
  have gg : gain^2=r*w*(1-w) := Real.sq_sqrt z.le
  have base : prev 0=0 := by simp [prev,Nat.not_le.mpr hk]
  have root i : B i=gain*(F i-prev i) := by
    have non : prev i≤F i := by
      dsimp only [prev]; split
      · exact inc (Nat.sub_le ..)
      · exact mass.le.trans (inc (Nat.zero_le _))
    have e : M i-(S i)^2=(gain*(F i-prev i))^2 := by
      dsimp only [M,S]; rw [mul_pow,gg]; ring
    dsimp only [B]; rw [e,Real.sqrt_sq (mul_nonneg gp.le (sub_nonneg.mpr non))]
  have d i : D i=gain*F 0*prev i := by
    dsimp only [D]; rw [root,root]; dsimp only [S]; rw [base]; ring
  have d0 : B 0=gain*F 0 := by rw [root,base,sub_zero]
  have bp := mul_pos gp mass
  have uk : u=F 0 := by
    dsimp only [u]; rw [d,d0,show prev k=F 0 by simp [prev]]; field_simp [bp.ne']
  have bw : b=w := by
    dsimp only [b]; rw [uk]; dsimp only [S]; rw [base]; field_simp [mass.ne']; ring
  have gs : g=gain := by dsimp only [g]; rw [uk,d0,mul_div_cancel_right₀ _ mass.ne']
  refine ⟨?_,uk,bw,gs.symm ▸ gp,?_,?_⟩
  · intro i; rw [d]; by_cases h : k ≤ i
    · have e : 0<prev i := by simpa [prev,h] using mass.trans_le (inc (Nat.zero_le (i-k)))
      exact ⟨fun _ => h,fun _ => mul_pos bp e⟩
    · have e : prev i=0 := by simp [prev,h]
      simp [e,h]
  · rw [gs,bw,gg]; field_simp [pw.1.ne',(sub_pos.mpr pw.2).ne']
  · intro i; rw [gs,bw,root]; dsimp only [S]; field_simp [gp.ne']; ring

end MathlibExt.Probability
