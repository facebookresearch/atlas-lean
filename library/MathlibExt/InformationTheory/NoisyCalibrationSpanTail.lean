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
open Real MeasureTheory Set

/-- **Inverse calibration has different overload tails at an interior pole and a support edge.**
Two timing anchors have real separation $s \in \mathbb{R}$ in units of the jitter width (for
$s \le 0$ the three regime preconditions are vacuous; the physical model takes $s > 0$). Independent
unit-uniform errors give the signed span triangular noise on $[-1,1]$. A reciprocal-gain
readout overloads at threshold $k$ when the observed span magnitude is below $1/k$.
For $s<1$ and large enough $k$ the overload probability is exactly $2(1-s)/k$. At $s=1$
and $k\ge 1$ it is $1/(2k^2)$; for $s>1$ it vanishes beyond a finite threshold. Consequently
doubling the clipping level adds a constant to the mean clipped absolute gain in the interior
regime, but only $1/(4k)$ at the edge for $k\ge 1$. Outside, the increment is zero beyond
the cutoff.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent uniform readings).
Proved here: the reciprocal-span overload probabilities and exact clipping increments.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem noisy_calibration_span_tail (s : ℝ) :
    let lo := fun e => max (-1) (-s-e); let hi := fun e => max (-1) (min 1 (-s+e))
    let T := fun k : ℝ => ∫ u in lo (1/k)..hi (1/k),1-|u|
    let inc := fun k : ℝ => ∫ t in k..2*k,T t
    (∀ k>0, s<1 → 1/k≤min s (1-s) → T k=2*(1-s)/k ∧ inc k=2*(1-s)*log 2) ∧
      (s=1 → ∀ k≥1,T k=1/(2*k^2) ∧ inc k=1/(4*k)) ∧
      (1<s → ∀ k>0,1/k≤s-1 → T k=0 ∧ inc k=0) := by
  intro lo hi T inc
  have lin a b (hab : a≤b) (bn : b≤0) : (∫ x in a..b,(1:ℝ)-|x|)=(b-a)+(b^2-a^2)/2 := by
    rw [intervalIntegral.integral_congr (g:=fun x => (1:ℝ)+x) ?_,intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_id]
    · simp
    · intro x hx; rw [uIcc_of_le hab] at hx; change 1-|x|=1+x
      rw [abs_of_nonpos (hx.2.trans bn)]; ring
  have interior k (kp : 0<k) (h : 1/k≤min s (1-s)) : T k=2*(1-s)/k := by
    obtain ⟨a,b⟩ := le_min_iff.mp h; have ep : 0<1/k := one_div_pos.mpr kp
    dsimp only [T,lo,hi]
    rw [max_eq_right (by linarith only [b]),min_eq_right (by linarith only [a]),
      max_eq_right (by linarith only [b,ep]),lin _ _ (by linarith only [ep])
        (by linarith only [a])]; ring
  have edge (eq : s=1) k (hk : 1≤k) : T k=1/(2*k^2) := by
    have kp := lt_of_lt_of_le zero_lt_one hk; have ep := one_div_pos.mpr kp
    have eu : 1/k≤1 := (div_le_one kp).mpr hk
    dsimp only [T,lo,hi]
    rw [eq,max_eq_left (by linarith only [ep]),min_eq_right (by linarith only [eu]),
      max_eq_right (by linarith only [ep]),lin _ _ (by linarith only [ep])
        (by linarith only [eu])]; ring
  have outside k (hk : 0<k) (h : 1/k≤s-1) : T k=0 := by
    have ep := one_div_pos.mpr hk; dsimp only [T,lo,hi]
    rw [min_eq_right (by linarith only [h]),
      max_eq_left (by linarith only [h,ep]),max_eq_left (by linarith only [h]),
      intervalIntegral.integral_same]
  have within (k : ℝ) (kp : 0<k) x (hx : x∈uIcc k (2*k)) : 0<x ∧ 1/x≤1/k := by
    rw [uIcc_of_le (by linarith only [kp])] at hx
    exact ⟨kp.trans_le hx.1,one_div_le_one_div_of_le kp hx.1⟩
  refine ⟨?_,?_,?_⟩
  · intro k kp _ h; refine ⟨interior k kp h,?_⟩; dsimp only [inc]
    rw [intervalIntegral.integral_congr (g:=fun x => 2*(1-s)*x⁻¹) ?_,
      intervalIntegral.integral_const_mul,
      integral_inv (by rw [uIcc_of_le (by linarith only [kp])]; intro z; linarith only [z.1,kp])]
    · rw [show 2*k/k=2 by field_simp]
    · intro x hx; obtain ⟨xp,e⟩ := within _ kp x hx; rw [interior _ xp (e.trans h),div_eq_mul_inv]
  · intro eq k hk; have kp := lt_of_lt_of_le zero_lt_one hk; refine ⟨edge eq k hk,?_⟩
    have der x (hx : x∈uIcc k (2*k)) : HasDerivAt (fun u : ℝ => -(1/2)*u⁻¹) (1/(2*x^2)) x := by
      have z := (within _ kp x hx).1
      convert (hasDerivAt_inv z.ne').const_mul (-(1/2:ℝ)) using 1; ring
    have nz x (hx : x∈uIcc k (2*k)) : (2:ℝ)*x^2≠0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (within _ kp x hx).1.ne')
    dsimp only [inc]; rw [intervalIntegral.integral_congr (g:=fun x => 1/(2*x^2)) ?_,
      intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
        apply ContinuousOn.intervalIntegrable
        fun_prop (disch:=exact nz))]
    · field_simp; ring
    · intro x hx; rw [uIcc_of_le (by linarith only [kp])] at hx; exact edge eq _ (hk.trans hx.1)
  · intro _ k kp h; refine ⟨outside k kp h,?_⟩; dsimp only [inc]
    rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_]
    · simp
    · intro x hx; obtain ⟨xp,e⟩ := within _ kp x hx; exact outside _ xp (e.trans h)

end InformationTheory
