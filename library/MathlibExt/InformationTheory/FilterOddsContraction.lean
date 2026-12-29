/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Sharp single-step contraction of a binary filter in log odds.**
Four positive transition weights define the predicted odds $(a+bz)/(c+dz)$ from incoming
odds $z$. A positive observation likelihood ratio adds a constant to the outgoing log odds.
The largest absolute derivative in incoming log odds is
$|\sqrt{bc}-\sqrt{ad}|/(\sqrt{bc}+\sqrt{ad})$, strictly below one. It is attained at
$z=\sqrt{ac}/\sqrt{bd}$. The bound controls the separation of any two updates receiving
the same observation and does not depend on the observation multiplier.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Definition 6.4, p. 110 (hidden Markov models).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The bound and its sharp
constant are the two-state case of Birkhoff's contraction formula for the Hilbert projective
metric: G. Birkhoff, *Extensions of Jentzsch's theorem*, Trans. Amer. Math. Soc. 85 (1957),
219–227 (not read; unverified). The attaining odds are computed directly in the proof. -/
public theorem filter_odds_contraction (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (obs : ℝ) :
    let F := fun x : ℝ => obs+log (a+b*exp x)-log (c+d*exp x)
    let A := sqrt b*sqrt c
    let B := sqrt a*sqrt d
    let K := |A-B|/(A+B)
    let x₀ := log ((sqrt a*sqrt c)/(sqrt b*sqrt d))
    K < 1 ∧ |deriv F x₀|=K ∧ (∀ x, |deriv F x|≤K) ∧
      ∀ x y, |F x-F y| ≤ K*|x-y| := by
  intro F A B K x₀
  have a0 := sqrt_pos.mpr ha; have b0 := sqrt_pos.mpr hb
  have c0 := sqrt_pos.mpr hc; have d0 := sqrt_pos.mpr hd
  have ap : 0<A := mul_pos b0 c0; have bp : 0<B := mul_pos a0 d0
  have plus := add_pos ap bp
  have ker (x : ℝ) : HasDerivAt F (b*exp x/(a+b*exp x)-d*exp x/(c+d*exp x)) x := by
    have h (r s : ℝ) (hr : 0<r) (hs : 0<s) :=
      (((hasDerivAt_exp x).const_mul s).const_add r).log (show r+s*exp x≠0 by positivity)
    convert ((h a b ha hb).const_add obs).sub (h c d hc hd) using 1
  have sqA : A^2=b*c := by dsimp [A]; rw [mul_pow,sq_sqrt hb.le,sq_sqrt hc.le]
  have sqB : B^2=a*d := by dsimp [B]; rw [mul_pow,sq_sqrt ha.le,sq_sqrt hd.le]
  have id (z : ℝ) : (a+b*z)*(c+d*z)-z*(A+B)^2=(sqrt a*sqrt c-z*(sqrt b*sqrt d))^2 := by
    dsimp [A,B]; ring_nf; simp [sq_sqrt ha.le,sq_sqrt hb.le,sq_sqrt hc.le,sq_sqrt hd.le]; ring
  have form (x : ℝ) : |deriv F x|=exp x*(|A-B| *(A+B))/((a+b*exp x)*(c+d*exp x)) := by
    rw [(ker x).deriv]; have e : b*exp x/(a+b*exp x)-d*exp x/(c+d*exp x)=
        exp x*((A-B)*(A+B))/((a+b*exp x)*(c+d*exp x)) := by
      field_simp [(show a+b*exp x≠0 by positivity),(show c+d*exp x≠0 by positivity)]
      linear_combination sqA.symm-sqB.symm
    rw [e,abs_div,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos plus,
      abs_of_pos (show 0<(a+b*exp x)*(c+d*exp x) by positivity)]
  have exactK : |deriv F x₀|=K := by
    rw [form]; apply (div_eq_div_iff (by positivity) plus.ne').mpr
    have e : sqrt a*sqrt c-exp x₀*(sqrt b*sqrt d)=0 := by
      dsimp only [x₀]; rw [exp_log (by positivity),div_mul_cancel₀ _ (mul_pos b0 d0).ne',sub_self]
    have f := id (exp x₀); rw [e,zero_pow (by decide : 2≠0)] at f
    linear_combination -|A-B| *f
  have bound (x : ℝ) : |deriv F x|≤K := by
    rw [form]; apply (div_le_div_iff₀ (by positivity) plus).mpr
    have v := id (exp x)
    have h := mul_nonneg (abs_nonneg (A-B)) (sq_nonneg (sqrt a*sqrt c-exp x*(sqrt b*sqrt d)))
    nlinarith only [h,congrArg (fun r : ℝ => |A-B| *r) v]
  refine ⟨(div_lt_one plus).mpr ((abs_lt).mpr ⟨by linarith,by linarith⟩),exactK,bound,?_⟩
  intro x y
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Set.univ)
    (fun z _ => (ker z).hasDerivWithinAt) _ convex_univ (Set.mem_univ y) (Set.mem_univ x)
  intro z _; simpa only [←(ker z).deriv,Real.norm_eq_abs] using bound z

end InformationTheory
