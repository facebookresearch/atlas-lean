/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Noisy endpoint interpolation has an interior worst point and a unique minimax allocation.**
Linearly interpolate endpoint averages across a Wiener gap of variance length $L$. A fraction
$p$ of a unit measurement budget goes to the left endpoint, with $0<p<1$. The two
centred endpoint errors are independent of one another and of the bridge. Their variances
are $a^2/p$ and $b^2/(1-p)$, with $a,b>0$. At relative position $u$ the
bridge contributes $Lu(1-u)$. Suppose $L>2(a^2+b^2)$ and put $k=L-(b-a)^2$. The minimax
allocation is $p=a(1-t)/[a(1-t)+bt]$, where $t=[L+2a(b-a)]/(2k)$. This $t$ is its only
worst position. Any other fixed allocation exceeds that worst risk somewhere in the gap.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 418, displays the Wiener covariance $\min(s,t)$. Proved here:
the interior worst-point and allocation certificates for noisy endpoint interpolation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem worst_point_bridge_replication (L a b : ℝ) (ap : 0 < a) (bp : 0 < b)
    (large : 2 * (a ^ 2 + b ^ 2) < L) :
    let k := L-(b-a)^2; let t := (L+2*a*(b-a))/(2*k)
    let d := a*(1-t)+b*t; let p := a*(1-t)/d
    let R := fun f u : ℝ => L*u*(1-u)+(a*(1-u))^2/f+(b*u)^2/(1-f)
    t∈Ioo (0:ℝ) 1 ∧ p∈Ioo (0:ℝ) 1 ∧
      (∀ u∈Icc (0:ℝ) 1,R p u≤R p t ∧ (R p u=R p t ↔ u=t)) ∧
      ∀ f∈Ioo (0:ℝ) 1,(∀ u∈Icc (0:ℝ) 1,R f u≤R p t) ↔ f=p := by
  intro k t d p R
  have above : (a+b)^2<k := by dsimp only [k]; linarith only [large]
  have kp := (sq_nonneg _).trans_lt above
  have tp : 0<t := div_pos (by nlinarith only [large,mul_pos ap bp,sq_nonneg b]) (by positivity)
  have tl : t<1 := by
    apply (div_lt_one (by positivity : 0<2*k)).mpr; dsimp only [k]
    nlinarith only [large,mul_pos ap bp,sq_nonneg a]
  have tc := sub_pos.mpr tl; have dp : 0<d := add_pos (mul_pos ap tc) (mul_pos bp tp)
  have pp : 0<p := div_pos (mul_pos ap tc) dp
  have comp : 1-p=b*t/d := by dsimp only [p]; field_simp; dsimp only [d]; ring
  have pc : 0<1-p := comp ▸ div_pos (mul_pos bp tp) dp
  let F := fun u : ℝ => L*u*(1-u)+(a*(1-u)+b*u)^2
  have tg : t*(2*k)=L+2*a*(b-a) := div_mul_cancel₀ _ (by positivity)
  have lower u : F t-F u=k*(u-t)^2 := by
    dsimp only [F,k] at tg ⊢; linear_combination -(t-u)*tg
  have spread : 4*k*(k*t*(1-t)-a*b)=(k-(a+b)^2)*(k+(b-a)^2) := by
    dsimp only [t]; field_simp; dsimp only [k]; ring
  have strict : a*b/(t*(1-t))<k := by
    apply (div_lt_iff₀ (mul_pos tp tc)).mpr
    have s : 0<k*t*(1-t)-a*b := pos_of_mul_pos_right
      (spread ▸ mul_pos (sub_pos.mpr above) (by positivity)) (by positivity : 0≤4*k)
    linarith only [s]
  have form u : R p u=F u+a*b/(t*(1-t))*(u-t)^2 := by
    dsimp only [R,F]; rw [comp]; dsimp only [p]; field_simp; dsimp only [d]; ring
  have best u : R p t-R p u=(k-a*b/(t*(1-t)))*(u-t)^2 := by
    rw [form,form]; linear_combination lower u
  have mx u : R p u≤R p t :=
    sub_nonneg.mp ((best u) ▸ mul_nonneg (sub_pos.mpr strict).le (sq_nonneg _))
  refine ⟨⟨tp,tl⟩,⟨pp,by linarith only [pc]⟩,?_,?_⟩
  · intro u _; refine ⟨mx u,?_⟩; constructor
    · intro eq; have e := best u; rw [eq,sub_self] at e
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_left
        (sub_pos.mpr strict).ne'))
    · rintro rfl; rfl
  · intro f hf; constructor
    · intro h; have at₀ := h t ⟨tp.le,tl.le⟩; rw [form] at at₀
      simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero] at at₀
      have pos := mul_pos hf.1 (sub_pos.mpr hf.2)
      have gap : (R f t-F t)*(f*(1-f))=(f*d-a*(1-t))^2 := by
        dsimp only [R,F]; field_simp [hf.1.ne',(sub_pos.mpr hf.2).ne']; dsimp only [d]; ring
      have zero : f*d-a*(1-t)=0 := by
        nlinarith only [gap,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr at₀) pos.le,
          sq_nonneg (f*d-a*(1-t))]
      exact (eq_div_iff dp.ne').mpr (sub_eq_zero.mp zero)
    · rintro rfl u _; exact mx u

end InformationTheory
