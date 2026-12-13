/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneMissEntryHazardCurvature
import Mathlib.Tactic

-- Trials are independent conditional on a fixed, initially uniform miss propensity.
-- Its moments before and after conditioning on one miss are 1/(n+1) and 2/(n+2),
-- respectively. Mix equal weights before observing the next n trials.
example (n : ℕ) :
    let S := fun j : ℕ => (1/2 : ℝ)*(1/(j+1:ℝ)+2/(j+2:ℝ))
    let F := fun j => S j/(S j-S (j+1))
    S (n+1)/S n=((n:ℝ)+1)*((n:ℝ)+4/3+1)/(((n:ℝ)+3)*((n:ℝ)+4/3)) ∧
      (F 2-2*F 1+F 0)/(F 3-2*F 2+F 1)=14/5 := by
  intro S F; constructor
  · dsimp only [S]; push_cast
    have p : 0<1/((n:ℝ)+1)+2/((n:ℝ)+2) := by positivity
    field_simp [p.ne']; ring
  · norm_num [F,S]

-- Here the fixed propensity has baseline law Beta(b,c−b), and trials are independent
-- conditional on it. Conditioning on a preliminary miss multiplies the probability that
-- the next n trials are all misses by (n+b)c/((n+c)b). A genuine mixture makes the effective
-- shift interior.
example (b c w t : ℝ) (pb : 0<b) (bc : b<c) (pw : 0<w) (wu : w<1) (pt : 0≤t) :
    let gain := fun x => w+(1-w)*(x+b)*c/((x+c)*b)
    let a := w*b+(1-w)*c
    let e := b*c/a
    b<e ∧ e<c ∧ (t+b)/(t+c)*gain (t+1)/gain t=
      (t+b)*(t+e+1)/((t+c+1)*(t+e)) := by
  intro gain a e; have pc := pb.trans bc; have sw := sub_pos.mpr wu
  have pa : 0<a := add_pos (mul_pos pw pb) (mul_pos sw pc)
  have lo : b<a := by dsimp only [a]; nlinarith only [mul_pos sw (sub_pos.mpr bc)]
  have hi : a<c := by dsimp only [a]; nlinarith only [mul_pos pw (sub_pos.mpr bc)]
  have pe : 0<e := div_pos (mul_pos pb pc) pa
  have eA : e*a=b*c := div_mul_cancel₀ _ pa.ne'
  have eq x (px : 0≤x) : gain x=a*(x+e)/((x+c)*b) := by
    dsimp only [gain]; apply (eq_div_iff (mul_pos (add_pos_of_nonneg_of_pos px pc) pb).ne').mpr
    rw [add_mul,div_mul_cancel₀ _ (mul_pos (add_pos_of_nonneg_of_pos px pc) pb).ne']
    dsimp only [a] at eA ⊢; linear_combination -eA
  refine ⟨(lt_div_iff₀ pa).mpr (mul_lt_mul_of_pos_left hi pb),
    (div_lt_iff₀ pa).mpr (by nlinarith only [mul_lt_mul_of_pos_right lo pc]),?_⟩
  rw [eq t pt,eq (t+1) (by positivity)]; field_simp [pa.ne',pb.ne',
    (add_pos_of_nonneg_of_pos pt pe).ne',(add_pos_of_nonneg_of_pos pt pc).ne']; ring
