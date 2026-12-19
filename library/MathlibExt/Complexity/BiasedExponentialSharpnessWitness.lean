/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real

/-- **An exponential two-point function is an equality case and fails for every larger $r$.**
Let $u>0$ and $1<p<2$. Give the rarer atom mass $a=1/(1+e^u)$ and value $h=e^{u/p}$, and give
the other atom mass $1-a$ and value $l=e^{-u/p}$. Then $ah^p+(1-a)l^p=1$. Set $M=ah+(1-a)l$,
$V=a(1-a)(h-l)^2$ and $R=\sinh(u-u/p)/\sinh(u/p)$. Then $0<V$ and $0<R<1$, and for every real
$r$, $M^2+rV=1$ if and only if $r=R$, and $M^2+rV>1$ if and only if $r>R$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.20(b,h), pp. 318–319, which asks to check the nonconstant
exponential equality witness for the biased two-point inequality and rule out larger noise
coefficients. In the source's notation, $M^2+rV$ is $\mu^2+\delta^2 r$. Its unit p-moment
normalization, the two-point evaluation of both sides, and exact failure for all larger squared
coefficients are proved here. Sufficiency of the coefficient on every input is not claimed. -/
theorem biased_exponential_sharpness_witness {u p : ℝ} (hu : 0 < u) (hp : p ∈ Set.Ioo (1 : ℝ) 2) :
    let a := 1/(1+exp u)
    let h := exp (u/p)
    let l := exp (-(u/p))
    let M := a*h+(1-a)*l
    let V := a*(1-a)*(h-l)^2
    let R := sinh (u-u/p)/sinh (u/p)
    a*h^p+(1-a)*l^p=1 ∧ 0<V ∧ 0<R ∧ R<1 ∧ ∀ r : ℝ,
      (M^2+r*V=1 ↔ r=R) ∧ (1<M^2+r*V ↔ R<r) := by
  intro a h l M V R; have pp : 0<p := by linarith [hp.1]
  let z := exp u; have zp : 0<z := exp_pos _; have hp' : 1<h := one_lt_exp_iff.mpr (div_pos hu pp)
  have h0 : 0<h := exp_pos _; have lval : l=h⁻¹ := exp_neg _
  have av : a=1/(1+z) := rfl; have bv : 1-a=z/(1+z) := by rw [av]; field_simp; ring
  have moments : h^p=z ∧ l^p=z⁻¹ := by
    dsimp only [h,l,z]
    rw [← exp_mul,← exp_mul,div_mul_cancel₀ _ pp.ne',neg_mul,div_mul_cancel₀ _ pp.ne',exp_neg]
    simp
  have vp : 0<V := by
    dsimp only [V]; rw [av,bv,lval]; apply mul_pos (by positivity)
    apply sq_pos_of_ne_zero; exact sub_ne_zero.mpr (by linarith [inv_lt_one_of_one_lt₀ hp'])
  have uv := div_pos hu pp
  have pos : 0<u-u/p :=
    sub_pos.mpr ((div_lt_iff₀ pp).mpr (by nlinarith [mul_pos hu (sub_pos.mpr hp.1)]))
  have less : u-u/p<u/p := by
    apply sub_lt_iff_lt_add.mpr; rw [← two_mul,← mul_div_assoc,lt_div_iff₀ pp]
    nlinarith [mul_pos hu (sub_pos.mpr hp.2)]
  have rform : R=(z^2-h^2)/(z*(h^2-1)) := by
    dsimp only [R]; rw [sinh_eq,sinh_eq,exp_sub,show -(u-u/p)=u/p-u by ring,exp_sub,exp_neg]
    change (z/h-h/z)/2/((h-h⁻¹)/2)=_
    field_simp [h0.ne',zp.ne',show h^2-1≠0 by nlinarith only [hp',sq_nonneg (h-1)]]
  have hit : M^2+R*V=1 := by
    dsimp only [M,V]; rw [av,bv,lval,rform]
    field_simp [h0.ne',zp.ne',show h^2-1≠0 by nlinarith only [hp',sq_nonneg (h-1)]]; ring
  refine ⟨?_,vp,div_pos (sinh_pos_iff.mpr pos) (sinh_pos_iff.mpr uv),
    (div_lt_one (sinh_pos_iff.mpr uv)).mpr (sinh_lt_sinh.mpr less),?_⟩
  · rw [moments.1,moments.2,av,bv]; field_simp; ring
  · intro r; constructor
    · rw [← hit,add_right_inj,mul_left_inj' vp.ne']
    · rw [← hit,add_lt_add_iff_left,mul_lt_mul_iff_left₀ vp]

end MathlibExt.Complexity
