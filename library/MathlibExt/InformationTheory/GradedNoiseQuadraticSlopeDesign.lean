/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **A movable quadratic-regression probe and its replication budget have a joint optimum.**
Fit a quadratic through independent sample averages at zero, $x$ and one, and estimate its
slope at zero. At the two ends the per-sample noise standard deviations are $a,b>0$; at
$x$ the noise scale is $(1-x)c+x d$ for positive $c,d$. In the continuous allocation
model, let $N>0$ be the total sample count and $Np,Nq,Nr$ the site counts for positive
fractions $p,q,r$ summing to one. Assume the three independent site averages have variances
$a^2/(Np)$, $((1-x)c+xd)^2/(Nq)$ and $b^2/(Nr)$, respectively, as for independent replicates
within each site. The unique interior location is
$x_*=\sqrt{a+c}/(\sqrt{a+c}+\sqrt{b+d})$. There the fractions are proportional to the
absolute slope weights multiplied by the corresponding noise scales. These location and
allocation conditions together characterize attainment of the sharp bound
$[(\sqrt{a+c}+\sqrt{b+d})^2+a-b]^2$ on $N$ times the variance of the slope estimate.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses squared-error estimation in a fixed linear
design. Proved here: the movable-site, graded-noise optimum for an endpoint derivative.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem graded_noise_quadratic_slope_design (a b c d : ℝ) (ap : 0 < a) (bp : 0 < b)
    (cp : 0 < c) (dp : 0 < d) :
    let A := sqrt (a+c); let B := sqrt (b+d); let t := A/(A+B); let K := (A+B)^2+a-b
    let L := fun x : ℝ => a*(1+x)/x
    let M := fun x : ℝ => ((1-x)*c+x*d)/(x*(1-x))
    let R := fun x : ℝ => b*x/(1-x)
    let V := fun x p q r : ℝ => (L x)^2/p+(M x)^2/q+(R x)^2/r
    let P := L t/K; let Q := M t/K; let U := R t/K
    t∈Ioo (0:ℝ) 1 ∧ 0<P ∧ 0<Q ∧ 0<U ∧ P+Q+U=1 ∧ V t P Q U=K^2 ∧
      ∀ x∈Ioo (0:ℝ) 1,∀ p q r : ℝ,0<p → 0<q → 0<r → p+q+r=1 →
        K^2≤V x p q r ∧ (V x p q r=K^2 ↔ x=t ∧ p=P ∧ q=Q ∧ r=U) := by
  intro A B t K L M R V P Q U
  have al : 0<A := sqrt_pos.mpr (add_pos ap cp); have bl : 0<B := sqrt_pos.mpr (add_pos bp dp)
  have a2 : A^2=a+c := sq_sqrt (add_pos ap cp).le; have b2 : B^2=b+d := sq_sqrt (add_pos bp dp).le
  have ti : t∈Ioo (0:ℝ) 1 :=
    ⟨div_pos al (add_pos al bl),(div_lt_one (add_pos al bl)).mpr (by linarith)⟩
  let S := fun x => L x+M x+R x
  have sum x (xi : x∈Ioo (0:ℝ) 1) : (S x-K)*(x*(1-x))=((A+B)*x-A)^2 := by
    have xp := xi.1; have xu := sub_pos.mpr xi.2
    dsimp only [S,K,L,M,R]; field_simp; linear_combination (x-1)*a2-x*b2
  have atT : S t=K := by
    have h := sum t ti; have e : (A+B)*t=A := by dsimp only [t]; field_simp
    rw [e,sub_self,zero_pow (by decide : 2≠0),mul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_right (mul_pos ti.1 (sub_pos.mpr ti.2)).ne')
  have signs x (xi : x∈Ioo (0:ℝ) 1) : 0<L x ∧ 0<M x ∧ 0<R x := by
    have xp := xi.1
    have xu := sub_pos.mpr xi.2
    dsimp only [L,M,R]
    exact ⟨by positivity,by positivity,by positivity⟩
  obtain ⟨tl,tm,tr⟩ := signs t ti
  have kp : 0<K := atT ▸ add_pos (add_pos tl tm) tr
  have fit : V t P Q U=K^2 := by
    dsimp only [V,P,Q,U]; field_simp; change L t+M t+R t=K at atT
    exact atT
  refine ⟨ti,div_pos tl kp,div_pos tm kp,div_pos tr kp,?_,fit,?_⟩
  · dsimp only [P,Q,U]; rw [←add_div,←add_div,show L t+M t+R t=K from atT,div_self kp.ne']
  · intro x xi p q r pp qp rp mass; have pos := mul_pos xi.1 (sub_pos.mpr xi.2)
    have above := nonneg_of_mul_nonneg_left ((sum x xi) ▸ sq_nonneg _) pos
    have budgetGap : V x p q r-(S x)^2=(L x-p*S x)^2/p+(M x-q*S x)^2/q+(R x-r*S x)^2/r := by
      dsimp only [V]; field_simp; dsimp only [S]; linear_combination -p*q*r*(L x+M x+R x)^2*mass
    have l := div_nonneg (sq_nonneg (L x-p*S x)) pp.le
    have m := div_nonneg (sq_nonneg (M x-q*S x)) qp.le
    have u := div_nonneg (sq_nonneg (R x-r*S x)) rp.le
    have big : K^2≤(S x)^2 :=
      (sq_le_sq₀ kp.le (kp.le.trans (sub_nonneg.mp above))).mpr (sub_nonneg.mp above)
    refine ⟨by linarith only [budgetGap,l,m,u,big],?_⟩; constructor
    · intro e
      have eqS : S x=K := (sq_eq_sq₀ (kp.le.trans (sub_nonneg.mp above)) kp.le).mp
        (by linarith only [budgetGap,l,m,u,big,e])
      have eqx := sum x xi; rw [eqS,sub_self,zero_mul] at eqx
      have eqx' : x=t := (eq_div_iff (add_pos al bl).ne').mpr
        (by linarith only [sub_eq_zero.mp (sq_eq_zero_iff.mp eqx.symm)])
      have eqL := div_eq_zero_iff.mp
        (show (L x-p*S x)^2/p=0 by linarith only [budgetGap,e,big,l,m,u])
      have eqM := div_eq_zero_iff.mp
        (show (M x-q*S x)^2/q=0 by linarith only [budgetGap,e,big,l,m,u])
      have eqR := div_eq_zero_iff.mp
        (show (R x-r*S x)^2/r=0 by linarith only [budgetGap,e,big,l,m,u])
      have eq1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (eqL.resolve_right pp.ne'))
      have eq2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (eqM.resolve_right qp.ne'))
      have eq3 := sub_eq_zero.mp (sq_eq_zero_iff.mp (eqR.resolve_right rp.ne'))
      rw [eqS,eqx'] at eq1 eq2 eq3
      exact ⟨eqx',(eq_div_iff kp.ne').mpr eq1.symm,(eq_div_iff kp.ne').mpr eq2.symm,
        (eq_div_iff kp.ne').mpr eq3.symm⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact fit

end InformationTheory
