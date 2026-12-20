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
open Set MeasureTheory

/-- **Shortest straddling prediction band for a future maximum with unknown uniform scale.**
For real $z$ let $F(z)=\int_0^1 \min(1,zx)^3\,dx$, and for real $l,u$ let
$\mathrm{err}(l,u)=F(l)+1-F(u)$. Then $F(z)=z^3/4$ for $0\le z\le 1$ and $F(z)=1-3/(4z)$ for
$z\ge 1$. Fix a real $b$ with $0<b<1$. Then $\mathrm{err}(b,1/b)=(b^3+3b)/4$, and every pair of
reals $l,u$ with $0\le l\le 1\le u$ and $\mathrm{err}(l,u)\le(b^3+3b)/4$ has $u-l\ge 1/b-b$,
with equality exactly when $l=b$ and $u=1/b$.

In the source's setting, take one reading $X$ and three further readings, all independent and
uniform on $[0,\theta]$ for an unknown $\theta>0$. For $0\le l\le 1\le u$, $\mathrm{err}(l,u)$ is
then the noncoverage probability of the band $[lX,uX]$ for the maximum of the three further
readings; that reduction is not formalised here.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178 (uniform sampling with unknown upper limit).
Proved here: the closed form of $F$ on $[0,1]$ and on $[1,\infty)$, and the unique shortest
band in terms of $\mathrm{err}$.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem future_maximum_ratio_band (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) :
    let F := fun z : ℝ => ∫ x in (0:ℝ)..1,(min 1 (z*x))^3
    let err := fun l u : ℝ => F l+1-F u
    (∀ z∈Icc (0:ℝ) 1,F z=z^3/4) ∧ (∀ z≥1,F z=1-3/(4*z)) ∧
      err b (1/b)=(b^3+3*b)/4 ∧ ∀ l∈Icc (0:ℝ) 1,∀ u≥1,
        err l u≤(b^3+3*b)/4 → 1/b-b≤u-l ∧ (1/b-b=u-l ↔ l=b ∧ u=1/b) := by
  intro F err; have bp := hb.1
  have poly z a : (∫ x in (0:ℝ)..a,(z*x)^3)=z^3*a^4/4 := by
    simp_rw [mul_pow,intervalIntegral.integral_const_mul,integral_pow]; norm_num; ring
  have low z (hz : z∈Icc (0:ℝ) 1) : F z=z^3/4 := by
    dsimp only [F]; rw [intervalIntegral.integral_congr (g:=fun x => (z*x)^3) ?_,poly]
    · norm_num
    · intro x hx; rw [uIcc_of_le zero_le_one] at hx
      simp only [min_eq_right ((mul_le_mul_of_nonneg_right hz.2 hx.1).trans (by simpa using hx.2))]
  have high z (hz : 1≤z) : F z=1-3/(4*z) := by
    have zp := lt_of_lt_of_le zero_lt_one hz; let k := 1/z
    have kp : 0≤k := (one_div_pos.mpr zp).le; have ku : k≤1 := (div_le_one zp).mpr hz
    let f := fun x : ℝ => (min 1 (z*x))^3; have cont : Continuous f := by dsimp only [f]; fun_prop
    have first : (∫ x in (0:ℝ)..k,f x)=z^3*k^4/4 := by
      rw [intervalIntegral.integral_congr (g:=fun x => (z*x)^3) ?_,poly]
      intro x hx; rw [uIcc_of_le kp] at hx; have e := (le_div_iff₀ zp).mp hx.2
      simp [f,min_eq_right (by linarith only [e] : z*x≤1)]
    have second : (∫ x in k..1,f x)=1-k := by
      rw [intervalIntegral.integral_congr (g:=fun _ => (1:ℝ)) ?_,intervalIntegral.integral_const]
      · simp
      · intro x hx; rw [uIcc_of_le ku] at hx; have e := (div_le_iff₀ zp).mp hx.1
        simp [f,min_eq_left (by linarith only [e] : 1≤z*x)]
    change (∫ x in (0:ℝ)..1,f x)=_; rw [←intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable 0 k) (cont.intervalIntegrable k 1),first,second]
    dsimp only [k]; field_simp; ring
  have law l (hl : l∈Icc (0:ℝ) 1) u (hu : 1≤u) : err l u=(l^3+3/u)/4 := by
    dsimp only [err]; rw [low _ hl,high _ hu]; ring
  have bu : 1≤1/b := (le_div_iff₀ bp).mpr (by linarith only [hb.2])
  refine ⟨low,high,by rw [law b ⟨bp.le,hb.2.le⟩ _ bu]; field_simp,?_⟩
  intro l hl u hu cover; have up : 0<u := lt_of_lt_of_le zero_lt_one hu
  rw [law _ hl _ hu] at cover
  have diff : l^3+3/u-(b^3+3*b)=3*b^2*((1/b-b)-(u-l))+
      (l-b)^2*(l+2*b)+3*(1-b*u)^2/u := by field_simp; ring
  have a := mul_nonneg (sq_nonneg (l-b)) (show 0≤l+2*b by linarith only [hl.1,bp])
  have c : 0≤3*(1-b*u)^2/u := by positivity
  have p : 0<3*b^2 := by positivity
  refine ⟨?_,⟨?_,?_⟩⟩
  · apply sub_nonpos.mp; apply nonpos_of_mul_nonpos_right (a:=3*b^2) _ p
    linarith only [diff,cover,a,c]
  · intro eq; rw [eq,sub_self,mul_zero,zero_add] at diff
    have zero : (l-b)^2*(l+2*b)=0 := by linarith only [diff,cover,a,c]
    have e := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_right
      (by linarith only [hl.1,bp] : l+2*b≠0)))
    exact ⟨e,by linarith only [eq,e]⟩
  · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
