/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory

/-- **Placing two event-time inspections when either report may be lost.**
A single event time is uniform on the unit interval. At two fixed times inspect whether
it has occurred. The two delivery indicators are independent Bernoulli($r$) variables with
$r>0$, jointly independent of the event time, and missingness is observed. The fitted
value is the midpoint of the surviving bracket. Its expected squared
error is uniquely minimized by inspections at $k$ and $1-k$, where
$k=1/(1+r+\sqrt{1-r+r^2})$. Full delivery gives thirds. With possible loss each inspection
moves toward the center, but the optimal times remain distinct for every $r>0$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (unit-uniform observations).
Proved here: the erasure-averaged midpoint loss and its unique optimal two-inspection design.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erased_inspection_time_design (r : ℝ) (rp : 0 < r) (ru : r ≤ 1) :
    let k := 1/(1+r+sqrt (1-r+r^2))
    let R := fun (x z : ℝ) => ((1-r)^2+r*(1-r)*(x^3+(1-x)^3+z^3+(1-z)^3)+
      r^2*(x^3+(1-x-z)^3+z^3))/12
    (∀ a b : ℝ,(∫ t in a..b,(t-(a+b)/2)^2)=(b-a)^3/12) ∧
      1/3≤k ∧ k<1/2 ∧ (k=1/3 ↔ r=1) ∧
      ∀ x z : ℝ,0≤x → 0≤z → x+z≤1 → R k k≤R x z ∧ (R x z=R k k ↔ x=k ∧ z=k) := by
  intro k R
  let h := sqrt (1-r+r^2); have rad : 0≤1-r+r^2 := by linarith only [ru,sq_nonneg r]
  have sq : h^2=1-r+r^2 := sq_sqrt rad; have hn : 0≤h := sqrt_nonneg _
  have hp : 1-r<h := (sq_lt_sq₀ (sub_nonneg.mpr ru) hn).mp (by nlinarith only [sq,rp])
  have up : h≤2-r := (sq_le_sq₀ hn (by linarith only [ru])).mp (by nlinarith only [sq,ru])
  have den : 0<1+r+h := by linarith only [hn,rp]
  have kp : 0<k := one_div_pos.mpr den
  have low : 1/3≤k := by change 1/3≤1/(1+r+h); apply (le_div_iff₀ den).mpr; linarith only [up]
  have high : k<1/2 := by change 1/(1+r+h)<1/2; apply (div_lt_iff₀ den).mpr; linarith only [hp]
  have root : 1-2*(1+r)*k+3*r*k^2=0 := by
    change 1-2*(1+r)*(1/(1+r+h))+3*r*(1/(1+r+h))^2=0; field_simp [den.ne']; nlinarith only [sq]
  refine ⟨?_,low,high,⟨?_,?_⟩,?_⟩
  · intro a b; have row t : (t-(a+b)/2)^2=t^2+(-(a+b))*t+((a+b)/2)^2 := by ring
    simp_rw [row]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul,integral_id,integral_pow,intervalIntegral.integral_const]
    simp; ring
  · intro e; rw [e] at root; linarith only [root]
  · rintro rfl; norm_num [k]
  · intro x z xp zp feas; let j := 1-2*k; let y := 1-x-z
    have jp : 0<j := by dsimp only [j]; linarith only [high]
    have yp : 0≤y := by dsimp only [y]; linarith only [feas]
    have id : 12*(R x z-R k k)=3*r*(1-r)*((x-k)^2+(z-k)^2)+
        r^2*((x-k)^2*(x+2*k)+(z-k)^2*(z+2*k)+(y-j)^2*(y+2*j)) := by
      dsimp only [R,y,j]; linear_combination (-3*r*(x+z-2*k))*root
    have a := mul_nonneg (sq_nonneg (x-k)) (show 0≤x+2*k by linarith only [xp,kp])
    have b := mul_nonneg (sq_nonneg (z-k)) (show 0≤z+2*k by linarith only [zp,kp])
    have c := mul_nonneg (sq_nonneg (y-j)) (show 0≤y+2*j by linarith only [yp,jp])
    have n := mul_nonneg (mul_nonneg (show 0≤3*r by positivity) (sub_nonneg.mpr ru))
      (add_nonneg (sq_nonneg (x-k)) (sq_nonneg (z-k)))
    have aa := mul_nonneg (sq_nonneg r) a; have bb := mul_nonneg (sq_nonneg r) b
    have cc := mul_nonneg (sq_nonneg r) c
    refine ⟨by nlinarith only [id,n,aa,bb,cc],⟨?_,?_⟩⟩
    · intro eq; have strict (v : ℝ) (vp : 0≤v) (nv : v≠k) : 0<r^2*((v-k)^2*(v+2*k)) := by
        exact mul_pos (sq_pos_of_pos rp) (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr nv))
          (by linarith only [vp,kp]))
      constructor <;> by_contra ne
      · nlinarith only [eq,id,n,bb,cc,strict x xp ne]
      · nlinarith only [eq,id,n,aa,cc,strict z zp ne]
    · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
