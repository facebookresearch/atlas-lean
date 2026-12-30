/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Raising a cap separates exponential and uniform tails matched at the original cap.**
Measure amplitudes in units of the active exponential mean. Its tail mass is $p e^{-t}$,
where $p>0$. Compare a uniform-amplitude detector whose tail mass is $(q-kt)_+$, where
$x_+=\max(0,x)$. At a known cap $h>0$ suppose the linear tail still has positive mass and
agrees with the exponential tail there. Suppose also that the two restricted means agree:
$hq-kh^2/2=p(1-e^{-h})$. Then at every larger cap the uniform tail is strictly smaller,
including caps still inside its support. The masses can include an inactive fraction; the
comparison is homogeneous and does not require their initial values to be one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, asks about binary tests of exponential rates.
Proved here: strict separation after raising the cap on two matched tail models.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem capped_exponential_active_scale (p q k h : ℝ) (hp : 0 < p) (hh : 0 < h)
    (tail : q - k * h = p * exp (-h)) (mean : h * q - k * h ^ 2 / 2 = p * (1 - exp (-h))) :
    ∀ t > h, max 0 (q-k*t) < p*exp (-t) := by
  let G := fun x : ℝ => exp x-1-x-x^2/2
  have der x : HasDerivAt G (exp x-1-x) x := by
    have d := ((((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).sub
      (((hasDerivAt_id x).pow 2).div_const 2))
    convert d using 1 <;> first | rfl | simp
  have inc : StrictMonoOn G (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (der x).continuousAt.continuousWithinAt) (by
      rw [interior_Ici]; intro x hx; rw [(der x).deriv]
      linarith only [add_one_lt_exp (show x≠0 from (show 0<x from hx).ne')])
  have high := inc (show (0 : ℝ)∈Ici 0 from le_rfl) hh.le hh
  dsimp only [G] at high; rw [exp_zero] at high
  let a := p*exp (-h); have ap : 0<a := mul_pos hp (exp_pos _)
  have norm : a*exp h=p := by dsimp only [a]; rw [exp_neg]; field_simp
  change q-k*h=a at tail; rw [mul_sub,mul_one] at mean
  have m : h*q-k*h^2/2=p-a := mean
  have steeper : a<k := by
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos hh)).mp
    nlinarith only [mul_pos ap (sub_pos.mpr high),norm,m,congrArg (fun z : ℝ => h*z) tail]
  intro t ht; have late := sub_pos.mpr ht
  have curve : p*exp (-t)=a*exp (-(t-h)) := by
    dsimp only [a]; rw [mul_assoc,←exp_add]; congr 2; ring
  rw [curve,max_lt_iff]; refine ⟨mul_pos ap (exp_pos _),?_⟩
  have tan := mul_lt_mul_of_pos_left (add_one_lt_exp (neg_ne_zero.mpr late.ne')) ap
  nlinarith only [tail,tan,mul_pos (sub_pos.mpr steeper) late]

end InformationTheory
