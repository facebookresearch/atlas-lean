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

/-- **Optimal three-site design for a quadratic curvature with an unknown affine trend.**
For a quadratic with leading coefficient $c$, take site means at $0,x,1$ with $0<x<1$
from independent observations with centred unit-variance errors.
The linear estimator of $c$ unbiased for every quadratic has unique site coefficients.
Use positive continuous design fractions $p,q,r$ summing to one and scale variance
by the total sample size. The least scaled
variance at fixed $0<x<1$ is $4/(x^2(1-x)^2)$, with allocation fractions
$((1-x)/2,1/2,x/2)$. Jointly the smallest possible variance is $64$ in these units, achieved
only at the midpoint with fractions $(1/4,1/2,1/4)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear design and quadratic risk).
Proved here: curvature-specific site coefficients, allocation and joint design optimum.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_site_curvature_allocation (x : ℝ) (hx : x ∈ Set.Ioo 0 1) :
    let A := 1/x; let B := -1/(x*(1-x)); let C := 1/(1-x)
    let V := fun (p q r : ℝ) => A^2/p+B^2/q+C^2/r
    (∀ a b c : ℝ,(a+b+c=0 ∧ b*x+c=0 ∧ b*x^2+c=1) ↔ a=A ∧ b=B ∧ c=C) ∧
      (∀ p q r : ℝ,0<p → 0<q → 0<r → p+q+r=1 →
        4/(x^2*(1-x)^2)≤V p q r ∧
        (V p q r=4/(x^2*(1-x)^2) ↔ p=(1-x)/2 ∧ q=1/2 ∧ r=x/2) ∧
        (V p q r=64 ↔ x=1/2 ∧ p=1/4 ∧ q=1/2 ∧ r=1/4)) ∧
      V ((1-x)/2) (1/2) (x/2)=4/(x^2*(1-x)^2) ∧ 64≤4/(x^2*(1-x)^2) := by
  intro A B C V; have xp := hx.1; have yp := sub_pos.mpr hx.2
  have coef (a b c : ℝ) : (a+b+c=0 ∧ b*x+c=0 ∧ b*x^2+c=1) ↔ a=A ∧ b=B ∧ c=C := by
    dsimp only [A,B,C]; constructor
    · rintro ⟨s,t,u⟩; constructor
      · apply (eq_div_iff xp.ne').mpr; linear_combination x*s+(-1-x)*t+u
      constructor
      · apply (eq_div_iff (mul_pos xp yp).ne').mpr; linear_combination t-u
      · apply (eq_div_iff yp.ne').mpr; linear_combination u-x*t
    · rintro ⟨rfl,rfl,rfl⟩; field_simp; ring_nf; simp
  let T := 2/(x*(1-x)); have tp : 0<T := by dsimp only [T]; positivity
  have total : A-B+C=T := by dsimp only [A,B,C,T]; field_simp; ring
  have value : T^2=4/(x^2*(1-x)^2) := by dsimp only [T]; rw [div_pow,mul_pow]; norm_num
  have calib p q r : A=p*T ∧ -B=q*T ∧ C=r*T ↔ p=(1-x)/2 ∧ q=1/2 ∧ r=x/2 := by
    dsimp only [A,B,C,T]; constructor
    · rintro ⟨h,j,k⟩; field_simp at h j k; refine ⟨?_,?_,?_⟩ <;> linarith only [h,j,k]
    · rintro ⟨rfl,rfl,rfl⟩; field_simp; trivial
  have lower : 8≤T := by
    dsimp only [T]; rw [le_div_iff₀ (mul_pos xp yp)]; nlinarith only [sq_nonneg (x-1/2)]
  have lower2 : 64≤T^2 := by nlinarith only [lower,sq_nonneg (T-8)]
  have optimum p q r (pp : 0<p) (qp : 0<q) (rp : 0<r) (sum : p+q+r=1) :
      T^2≤V p q r ∧ (V p q r=T^2 ↔ p=(1-x)/2 ∧ q=1/2 ∧ r=x/2) := by
    have gap : V p q r-T^2=(A-p*T)^2/p+(-B-q*T)^2/q+(C-r*T)^2/r := by
      dsimp only [V]; field_simp; linear_combination p*q*r*(2*T*total-T^2*sum)
    have l := div_nonneg (sq_nonneg (A-p*T)) pp.le
    have m := div_nonneg (sq_nonneg (-B-q*T)) qp.le
    have n := div_nonneg (sq_nonneg (C-r*T)) rp.le
    refine ⟨by linarith only [gap,l,m,n],⟨?_,?_⟩⟩
    · intro e; apply (calib p q r).1
      have z {u v : ℝ} (vp : 0<v) (nz : u^2/v=0) := sub_eq_zero.mp (show u-0=0 by
        rw [sub_zero]; exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp nz).resolve_right vp.ne'))
      exact ⟨sub_eq_zero.mp (z pp (by linarith only [gap,e,l,m,n])),
        sub_eq_zero.mp (z qp (by linarith only [gap,e,l,m,n])),
        sub_eq_zero.mp (z rp (by linarith only [gap,e,l,m,n]))⟩
    · intro eq
      obtain ⟨e,f,g⟩ := (calib p q r).2 eq; rw [e,f,g] at gap
      apply sub_eq_zero.mp; simpa using gap
  have att := (optimum ((1-x)/2) (1/2) (x/2) (by positivity) (by norm_num) (by positivity)
    (by ring)).2.mpr ⟨rfl,rfl,rfl⟩
  refine ⟨coef,?_,att.trans value,value ▸ lower2⟩; intro p q r pp qp rp sum
  obtain ⟨bound,eq⟩ := optimum p q r pp qp rp sum; rw [←value]
  refine ⟨bound,eq,⟨?_,?_⟩⟩
  · intro h; have z : T=8 := by nlinarith only [h,bound,lower,sq_nonneg (T-8)]
    have mid : x=1/2 := by
      dsimp only [T] at z; field_simp at z; nlinarith only [z,sq_nonneg (x-1/2)]
    have e := eq.mp (by rw [z,h]; norm_num); rw [mid] at e; norm_num at e; exact ⟨mid,e⟩
  · rintro ⟨mid,rfl,rfl,rfl⟩; dsimp only [V,A,B,C]; rw [mid]; norm_num

end InformationTheory
