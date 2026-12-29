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

private noncomputable def lagMeter (x y s : ℝ) :=
  let A := (1+s*x)/(1+s); let B := (1+s*y)/(1+s)
  let J := (1+s*x*y)/(1+s)
  (1-x)*(1-y)/(J/(A*B)-1)

private theorem lag_value {x y s : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (ps : 0 < s) : lagMeter x y s = 1 / s + x + y + s * (x * y) := by
  have xp := hx.1; have yp := hy.1
  have eqn : (1+s*x*y)/(1+s)/(((1+s*x)/(1+s))*((1+s*y)/(1+s)))-1 =
      s*(1-x)*(1-y)/((1+s*x)*(1+s*y)) := by field_simp; ring
  dsimp [lagMeter]; rw [eqn]; field_simp [(sub_pos.mpr hx.2).ne',(sub_pos.mpr hy.2).ne']; ring

private theorem extreme_radius {p q t : ℝ} (pq : p ≤ q) :
    max |p-t| |q-t| = (q-p)/2+|t-(p+q)/2| := by
  rcases le_total t ((p+q)/2) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (by linarith : 0≤q-t),
      max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (by linarith : p-t≤0),
      max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]; ring

/-- **The sharp odds resolution of a shared-lag meter.**
At a setting with known retentions $x,y\in(0,1)$, both channels take the same extra tick
with odds $s>0$. Relative to their ordinary signals an extra tick multiplies the two readings by
$x$ and $y$. Take the mean paired product divided by the product of means, subtract one, and
divide $(1-x)(1-y)$ by this excess. Separate positive channel gains cancel in the ratio.
For two settings with products $p<q$, compare the resulting meters at unknown odds $s$ and
$s+d$, $d>0$. The least possible maximum absolute change is $d(q-p)/2$; its unique baseline
satisfies $s(s+d)=2/(p+q)$. No setting whose product lies between $p$ and $q$ enlarges that
maximum, regardless of its individual retentions.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §2.4, p. 29, for the channel-kernel description of an observation.
Proved here: the exact reciprocal-lift resolution for a shared extra tick and its worst baseline.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reciprocal_lag_lift_resolution {a b c e d : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (he : e ∈ Set.Ioo (0 : ℝ) 1) (order : a * b < c * e) (pd : 0 < d) :
    let meter := fun x y s : ℝ =>
      let J := (1+s*x*y)/(1+s); let U := (1+s*x)/(1+s); let V := (1+s*y)/(1+s)
      (1-x)*(1-y)/(J/(U*V)-1)
    let cost := fun s : ℝ => max |meter a b (s+d)-meter a b s| |meter c e (s+d)-meter c e s|
    let p := a*b; let q := c*e; let k := (Real.sqrt (d^2+8/(p+q))-d)/2
    0<k ∧ cost k=d*(q-p)/2 ∧ ∀ s>0,
      cost s=d*((q-p)/2+|1/(s*(s+d))-(p+q)/2|) ∧ (cost s=d*(q-p)/2 ↔ s=k) ∧
      ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1, x*y∈Set.Icc p q →
        |meter x y (s+d)-meter x y s|≤cost s := by
  let p := a*b; let q := c*e; let z := Real.sqrt (d^2+8/(p+q)); let k := (z-d)/2
  let E := fun x y s => |lagMeter x y (s+d)-lagMeter x y s|
  let cost := fun s => max (E a b s) (E c e s)
  have pp : 0<p := mul_pos ha.1 hb.1; have qp : 0<q := mul_pos hc.1 he.1
  have h8 : 0<8/(p+q) := by positivity
  have z0 : 0≤z := Real.sqrt_nonneg _
  have zz : z^2=d^2+8/(p+q) := Real.sq_sqrt (by positivity)
  have kp : 0<k := by
    dsimp [k]; by_contra! small
    have le : z≤d := by linarith
    nlinarith only [zz,h8,mul_self_le_mul_self z0 le]
  have prod : k*(k+d)=2/(p+q) := by dsimp [k]; linear_combination zz/4
  have f {x y s : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) (ps : 0<s) :
      E x y s=d*|x*y-1/(s*(s+d))| := by
    dsimp [E]; rw [lag_value hx hy (add_pos ps pd),lag_value hx hy ps]
    rw [show 1/(s+d)+x+y+(s+d)*(x*y)-(1/s+x+y+s*(x*y)) = d*(x*y-1/(s*(s+d))) by
      field_simp; ring,abs_mul,abs_of_pos pd]
  have curve (s : ℝ) (ps : 0<s) : cost s=d*((q-p)/2+|1/(s*(s+d))-(p+q)/2|) := by
    dsimp [cost]; rw [f ha hb ps,f hc he ps,← mul_max_of_nonneg _ _ pd.le,extreme_radius order.le]
  have hit {s : ℝ} (ps : 0<s) : cost s=d*(q-p)/2 ↔ s=k := by
    rw [curve s ps,show d*(q-p)/2=d*((q-p)/2) by ring,mul_right_inj' pd.ne']
    constructor
    · intro eqn; have zero : |1/(s*(s+d))-(p+q)/2|=0 := by linarith only [eqn]
      have e := sub_eq_zero.mp (abs_eq_zero.mp zero)
      have ss : s*(s+d)=2/(p+q) := by
        field_simp at e ⊢; linarith only [e]
      have e0 : (s-k)*(s+k+d)=0 := by linear_combination ss-prod
      exact sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right (by positivity))
    · rintro rfl; rw [prod]; have t : 1/(2/(p+q))=(p+q)/2 := by field_simp
      rw [t,sub_self,abs_zero,add_zero]
  refine ⟨kp,(hit kp).mpr rfl,?_⟩
  intro s ps; refine ⟨curve s ps,hit ps,?_⟩; intro x hx y hy box
  change E x y s≤cost s; rw [f hx hy ps]; dsimp only [cost]
  rw [f ha hb ps,f hc he ps,← mul_max_of_nonneg _ _ pd.le]
  apply mul_le_mul_of_nonneg_left _ pd.le
  apply abs_le.mpr; refine ⟨?_,?_⟩
  · have m := le_max_left |a*b-1/(s*(s+d))| |c*e-1/(s*(s+d))|
    have l := neg_abs_le (a*b-1/(s*(s+d))); have lo : a*b≤x*y := box.1
    linarith only [m,l,lo]
  · have m := le_max_right |a*b-1/(s*(s+d))| |c*e-1/(s*(s+d))|
    have u := le_abs_self (c*e-1/(s*(s+d))); have hi : x*y≤c*e := box.2
    linarith only [m,u,hi]

end InformationTheory
