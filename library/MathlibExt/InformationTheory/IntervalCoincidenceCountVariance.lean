/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory Set

private theorem window_moment (d : ℝ) (hd : 0 ≤ d) (hh : d ≤ 1 / 2) (j : ℕ) :
    let L := fun x : ℝ => min 1 (x+d)-max 0 (x-d)
    (∫ x in (0:ℝ)..1,(L x)^j)=2*((2*d)^(j+1)-d^(j+1))/(j+1:ℝ)+(1-2*d)*(2*d)^j := by
  intro L
  have cn : Continuous (fun x => (L x)^j) := by dsimp [L]; fun_prop
  have mid : d≤1-d := by linarith
  have left (x : ℝ) (hx : x∈uIcc 0 d) : L x=x+d := by
    rw [uIcc_of_le hd] at hx; dsimp only [L]
    rw [min_eq_right (by linarith only [hx.2,hh]),max_eq_left (by linarith only [hx.2]),sub_zero]
  have center (x : ℝ) (hx : x∈uIcc d (1-d)) : L x=2*d := by
    rw [uIcc_of_le mid] at hx; dsimp only [L]
    rw [min_eq_right (by linarith only [hx.2]),max_eq_right (by linarith only [hx.1])]; ring
  have right (x : ℝ) (hx : x∈uIcc (1-d) 1) : L x=1-x+d := by
    rw [uIcc_of_le (by linarith only [hd])] at hx; dsimp only [L]
    rw [min_eq_left (by linarith only [hx.1]),max_eq_right (by linarith only [hx.1,mid])]; ring
  have nz : (j:ℝ)+1≠0 := by positivity
  have l : (∫ x in (0:ℝ)..d,(L x)^j)=((2*d)^(j+1)-d^(j+1))/(j+1:ℝ) := by
    rw [intervalIntegral.integral_congr (fun x hx => congrArg (·^j) (left x hx))]
    have deriv x : HasDerivAt (fun y : ℝ => (y+d)^(j+1)/(j+1:ℝ)) ((x+d)^j) x := by
      convert ((((hasDerivAt_id x).add_const d).pow (j+1)).div_const (j+1:ℝ)) using 1 <;>
        simp; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x)
      (by apply Continuous.intervalIntegrable; fun_prop)]; simp only [zero_add,←two_mul]; ring
  have r : (∫ x in (1-d)..1,(L x)^j)=((2*d)^(j+1)-d^(j+1))/(j+1:ℝ) := by
    rw [intervalIntegral.integral_congr (fun x hx => congrArg (·^j) (right x hx))]
    have deriv x : HasDerivAt (fun y : ℝ => -((1-y+d)^(j+1))/(j+1:ℝ)) ((1-x+d)^j) x := by
      convert ((((((hasDerivAt_id x).const_sub 1).add_const d).pow (j+1)).neg).div_const
        (j+1:ℝ)) using 1 <;> simp; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [show (1:ℝ)-1+d=d by ring,show 1-(1-d)+d=2*d by ring]; ring
  have c : (∫ x in d..(1-d),(L x)^j)=(1-2*d)*(2*d)^j := by
    rw [intervalIntegral.integral_congr (fun x hx => congrArg (·^j) (center x hx)),
      intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  rw [←intervalIntegral.integral_add_adjacent_intervals (cn.intervalIntegrable 0 (1-d))
    (cn.intervalIntegrable (1-d) 1),←intervalIntegral.integral_add_adjacent_intervals
    (cn.intervalIntegrable 0 d) (cn.intervalIntegrable d (1-d)),l,c,r]; ring

/-- **Variance of the coincidence count around a uniformly timed observation.**
Draw a uniform centre on $[0,1]$ independently of $n$ mutually independent uniform timestamps on the
unit interval, and count how many of the timestamps lie within distance $d$ of it, where
$0\le d\le 1/2$. The conditional count has a binomial law with probability equal to the clipped
window length. Its unconditional mean is $nq$, for $q=2d-d^2$. Its variance exceeds the binomial
variance $nq(1-q)$ by $n(n-1)(2d^3/3-d^4)$. This boundary contribution is strictly positive for
$n\ge2$ and $d>0$; the shared center makes the individual coincidence indicators positively
correlated.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent uniform draws on the unit interval).
Proved here: the exact boundary correction for a tagged timestamp’s coincidence count.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem interval_coincidence_count_variance (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hh : d ≤ 1 / 2) :
    let L := fun x : ℝ => min 1 (x+d)-max 0 (x-d)
    let q : ℝ := 2*d-d^2
    let E : ℝ → (ℕ → ℝ) → ℝ := fun x => Nat.rec (fun g : ℕ → ℝ => g 0)
      (fun _ s g => (1-L x)*s g+L x*s (fun k => g (k+1))) n
    (∫ x in (0:ℝ)..1,E x (fun k => (k:ℝ)))=n*q ∧
      (∫ x in (0:ℝ)..1,E x (fun k => (k:ℝ)^2))-(n*q)^2=
        n*q*(1-q)+n*(n-1:ℝ)*(2*d^3/3-d^4) ∧
      (1<n → 0<d → 0<n*(n-1:ℝ)*(2*d^3/3-d^4)) := by
  intro L q E
  have calcMom (x : ℝ) (j : ℕ) (a : ℝ) :
      let B : (ℕ → ℝ) → ℝ := Nat.rec (fun g : ℕ → ℝ => g 0)
        (fun _ s g => (1-L x)*s g+L x*s (fun k => g (k+1))) j
      B (fun k => k+a)=j*L x+a ∧ B (fun k => (k+a)^2)=
        j*(j-1:ℝ)*(L x)^2+(1+2*a)*j*L x+a^2 := by
    induction j generalizing a with
    | zero => simp
    | succ j ih =>
      dsimp only [Nat.rec]; simp only [Nat.cast_succ]
      have s₁ := ih a; have s₂ := ih (1+a)
      simp only [add_assoc] at *
      constructor <;> first | rw [s₁.1,s₂.1]; ring | rw [s₁.2,s₂.2]; ring
  have first (x : ℝ) : E x (fun k => (k:ℝ))=n*L x := by simpa [E] using (calcMom x n 0).1
  have sec (x : ℝ) : E x (fun k => (k:ℝ)^2)=n*(n-1:ℝ)*(L x)^2+n*L x := by
    simpa [E] using (calcMom x n 0).2
  have cn : Continuous L := by dsimp [L]; fun_prop
  have l : (∫ x in (0:ℝ)..1,L x)=q := by
    have h := window_moment d hd hh 1; norm_num [L,q] at h ⊢; linarith only [h]
  have v : (∫ x in (0:ℝ)..1,(L x)^2)=4*d^2-10*d^3/3 := by
    have h := window_moment d hd hh 2; norm_num [L] at h ⊢; linarith only [h]
  simp_rw [first,sec]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,l,v]
  refine ⟨rfl,by dsimp only [q]; ring,?_⟩; intro two pos
  have nn : 1<(n:ℝ) := by exact_mod_cast two
  have cubic : 2*d^3/3-d^4=d^3*(2/3-d) := by ring
  rw [cubic]; exact mul_pos (mul_pos (by linarith) (sub_pos.mpr nn))
    (mul_pos (pow_pos pos _) (by linarith only [hh]))

end InformationTheory
