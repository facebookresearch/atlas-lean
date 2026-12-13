/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A skewed optimal threshold puts a sharp ceiling on the value of a silent-bit meter.**
Cut a uniform unit interval once and estimate the hidden point at its conditional mean.
Conditional on the side, erasure is independent of the point's position. Write
the known left and right erasure probabilities as $1/(1+a)$ and $1/(1+a+e)$, where
$a\ge0$ and $e>0$. The value of cut $x$, measured as four times the reduction in squared
error relative to ignoring the bit, is
$x(1-x)(a+ex)/(1+a+ex)$. Prescribe an interior optimum $t>1/2$ and its value $V$. Such a
strictly optimal cut (against every other cut, endpoints included) can have value $V$ exactly
when $0<V\le t(2-3t)$. Thus no cut at or above two thirds can be strictly optimal.
For $1/2<t<2/3$ the ceiling and every smaller positive value are attainable without
negative reporting probabilities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.37, p. 471, considers an erasure channel.
Proved here: the achievable optimum-location and value region under asymmetric silence.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem skew_optimal_silence_value (t V : ℝ) (ti : t ∈ Ioo (1 / 2 : ℝ) 1) :
    let value := fun a e x : ℝ => x*(1-x)*(a+e*x)/(1+a+e*x)
    (∃ a≥0,∃ e>0,value a e t=V ∧ ∀ x∈Icc (0:ℝ) 1,x≠t → value a e x<V) ↔
      0<V ∧ V≤t*(2-3*t) := by
  intro value; obtain ⟨tl,tu⟩ := ti; have tp : 0<t := by linarith
  let z:=t*(1-t); have zp : 0<z := mul_pos tp (sub_pos.mpr tu)
  let P := fun a e x : ℝ => V*(1+a+e*x)-x*(1-x)*(a+e*x)
  have solve a e (root : P a e t=0)
      (station : V*e-((1-2*t)*(a+e*t)+z*e)=0) :
      (z-V)*(a+e*t)=V ∧ (z-V)^2*a=V*(t*(2-3*t)-V) := by
    have eq : (z-V)*(a+e*t)=V := by dsimp only [P,z] at *; linear_combination -root
    refine ⟨eq,?_⟩; dsimp only [z] at *
    linear_combination (t*(1-t)-V-t*(2*t-1))*eq+t*(t*(1-t)-V)*station
  constructor
  · rintro ⟨a,ap,e,ep,atT,win⟩; have w : 0<a+e*t := add_pos_of_nonneg_of_pos ap (mul_pos ep tp)
    have den : 0<1+a+e*t := by linarith
    have eq := (div_eq_iff den.ne').mp atT
    have root : P a e t=0 := by dsimp only [P]; linarith only [eq]
    have vp : 0<V := atT ▸ div_pos (mul_pos zp w) den
    have loc : IsMinOn (P a e) (Icc 0 1) t := by
      intro x hx; change P a e t≤P a e x; rw [root]; by_cases h : x=t; · rw [h,root]
      have pos : 0<1+a+e*x := by nlinarith only [ap,mul_nonneg ep.le hx.1]
      have lt := (div_lt_iff₀ pos).mp (win x hx h); dsimp only [P]; linarith only [lt]
    have f' : HasDerivAt (P a e) (V*e-((1-2*t)*(a+e*t)+z*e)) t := by
      let i := hasDerivAt_id t
      convert (((hasDerivAt_const t (1+a)).add (i.const_mul e)).const_mul V).sub
        ((i.mul ((hasDerivAt_const t 1).sub i)).mul ((hasDerivAt_const t a).add (i.const_mul e)))
        using 1
      · funext x; dsimp [P]
      · dsimp [z]; ring
    have st := (loc.isLocalMin (Icc_mem_nhds tp tu)).hasDerivAt_eq_zero f'
    have h := (solve a e root st).2
    refine ⟨vp,?_⟩; apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_right _ vp
    rw [←h]; exact mul_nonneg (sq_nonneg _) ap
  · rintro ⟨vp,cap⟩; let q:=z-V
    have qp : 0<q := by dsimp only [q,z]; nlinarith only [cap,mul_pos tp (by linarith : 0<2*t-1)]
    let e:=V*(2*t-1)/q^2; let a:=V*(t*(2-3*t)-V)/q^2
    have ap : 0≤a := div_nonneg (mul_nonneg vp.le (sub_nonneg.mpr cap)) (sq_nonneg _)
    have ep : 0<e := div_pos (mul_pos vp (by linarith)) (sq_pos_of_pos qp)
    have root : P a e t=0 := by dsimp only [P,a,e]; field_simp [qp.ne']; dsimp only [q,z]; ring
    have cert x : P a e x=(x-t)^2*(e*x+a+(2*t-1)*e) := by
      dsimp only [P,a,e]; field_simp [qp.ne']; dsimp only [q,z]; ring
    refine ⟨a,ap,e,ep,(div_eq_iff (by positivity : 0<1+a+e*t).ne').mpr ?_,?_⟩
    · dsimp only [P] at root; linarith only [root]
    · intro x hx ne
      apply (div_lt_iff₀ (show 0<1+a+e*x by nlinarith only [ap,mul_nonneg ep.le hx.1])).mpr
      have pos := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
        (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg ep.le hx.1) ap)
          (mul_pos (show 0<2*t-1 by linarith) ep))
      rw [←cert] at pos; dsimp only [P] at pos; linarith only [pos]

end InformationTheory
