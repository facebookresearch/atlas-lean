/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **Fitting a line when horizontal and vertical adjustments have different prices.**
For centered paired readings fit a line through the origin, allowing each horizontal
coordinate to be adjusted at cost $\lambda>0$ times its squared change, with unit cost
per squared vertical change. Both the slope and
the adjusted coordinates are free. For positive cross-product $C$, horizontal square sum
$A$ and vertical square sum $B$, the unique optimal slope is the positive root of
$Cs^2+(\lambda A-B)s-\lambda C=0$. The exact excess loss separates into a slope penalty
and a sum of coordinate-adjustment penalties, including for negative competing slopes.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear fitting with quadratic loss).
Proved here: the scaled two-axis projection, its global minimum and exact penalties.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem scaled_axis_projection_slope {I : Type*} [Fintype I] (x y : I → ℝ) (L : ℝ)
    (lp : 0 < L) (pos : 0 < ∑ i, x i * y i) :
    let A := ∑ i,(x i)^2; let B := ∑ i,(y i)^2; let C := ∑ i,x i*y i
    let H := B-L*A; let s := (H+sqrt (H^2+4*L*C^2))/(2*C)
    let fit := fun (t : ℝ) i => (L*x i+t*y i)/(L+t^2)
    let R := fun (t : ℝ) (z : I → ℝ) => ∑ i,(L*(x i-z i)^2+(y i-t*z i)^2)
    0<s ∧ C*s^2+(L*A-B)*s=L*C ∧
      ∀ t z,R t z-R s (fit s)=L*C/s*(t-s)^2/(L+t^2)+
        (L+t^2)*∑ i,(z i-fit t i)^2 ∧ R s (fit s)≤R t z ∧
        (R t z=R s (fit s) ↔ t=s ∧ z=fit s) := by
  intro A B C H s fit R
  have cp : 0<C := pos
  have d : 0<H^2+4*L*C^2 := by positivity
  have sq := sq_sqrt d.le
  have lt : |H|<sqrt (H^2+4*L*C^2) := (sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp (by
    rw [sq,sq_abs]; linarith only [mul_pos lp (sq_pos_of_pos cp)])
  have sp : 0<s := div_pos (by linarith only [neg_abs_le H,lt]) (by positivity)
  have root : C*s^2+(L*A-B)*s=L*C := by
    have neg : L*A-B= -H := by dsimp only [H]; ring
    rw [neg]; dsimp only [s]; generalize hz : sqrt (H^2+4*L*C^2)=z at sq ⊢
    field_simp; nlinarith only [sq]
  let V := fun t : ℝ => L*(B-2*t*C+t^2*A)/(L+t^2)
  have den (t : ℝ) : 0<L+t^2 := by linarith only [lp,sq_nonneg t]
  have decomp t z : R t z=V t+(L+t^2)*∑ i,(z i-fit t i)^2 := by
    have row i : L*(x i-z i)^2+(y i-t*z i)^2=
        L/(L+t^2)*((y i)^2-2*t*(x i*y i)+t^2*(x i)^2)+(L+t^2)*(z i-fit t i)^2 := by
      dsimp only [fit]; field_simp [(den t).ne']; ring
    dsimp only [R,V]; simp only [row,sum_add_distrib,sum_sub_distrib,←mul_sum]; ring
  have attained : R s (fit s)=V s := by rw [decomp]; simp
  have value (u : ℝ) (up : 0<u) (rt : C*u^2+(L*A-B)*u=L*C) : V u=L*(A-C/u) := by
    dsimp only [V]; field_simp [(den u).ne',up.ne']; linear_combination -rt
  have excess (u t : ℝ) (up : 0<u) (rt : C*u^2+(L*A-B)*u=L*C) :
      V t-V u=L*C/u*(t-u)^2/(L+t^2) := by
    rw [value u up rt]; dsimp only [V]; field_simp [(den t).ne',up.ne']; linear_combination -rt
  have shape t := excess s t sp root
  refine ⟨sp,root,?_⟩; intro t z
  have split : R t z-R s (fit s)=L*C/s*(t-s)^2/(L+t^2)+(L+t^2)*∑ i,(z i-fit t i)^2 := by
    rw [attained,decomp]; linarith only [shape t]
  have cost : 0<L*C/s := div_pos (mul_pos lp cp) sp
  have p := div_nonneg (mul_nonneg cost.le (sq_nonneg (t-s))) (den t).le
  have e := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (z i-fit t i))
  have q := mul_nonneg (den t).le e
  refine ⟨split,by linarith only [split,p,q],⟨?_,?_⟩⟩
  · intro eq; have zero : (t-s)^2=0 := by
      have zz : L*C/s*(t-s)^2/(L+t^2)=0 := by linarith only [split,p,q,eq]
      have zprod := (div_eq_zero_iff.mp zz).resolve_right (den t).ne'
      exact (mul_eq_zero.mp zprod).resolve_left cost.ne'
    have te := sub_eq_zero.mp (sq_eq_zero_iff.mp zero); refine ⟨te,?_⟩; rw [←te]; funext i
    have zsum : (∑ i,(z i-fit t i)^2)=0 := by
      have zp : (L+t^2)*(∑ i,(z i-fit t i)^2)=0 := by linarith only [split,p,q,eq]
      exact (mul_eq_zero.mp zp).resolve_left (den t).ne'
    have uniform := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j-fit t j))).mp zsum
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (uniform i (mem_univ i)))
  · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
