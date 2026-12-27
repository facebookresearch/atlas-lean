/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real
private lemma negLog {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    p/(1-p/2) ≤ -log (1-p) ∧ -log (1-p) ≤ p/(1-p) := by
  have h : ∀ t ∈ Set.Icc 0 p, 0<1-t ∧ 0<1-t/2 := fun t ht => ⟨by linarith [ht.2],by linarith [ht.2]⟩
  let F (t : ℝ) := -log (1-t)-t/(1-t/2)
  have der t (ht : t ∈ Set.Icc 0 p) : HasDerivAt F ((1-t)⁻¹-1/(1-t/2)^2) t := by
    have nz := h t ht
    convert ((((hasDerivAt_id t).const_sub 1).log nz.1.ne').neg).sub ((hasDerivAt_id t).div
      (((hasDerivAt_id t).div_const 2).const_sub 1) nz.2.ne') using 1
    · rfl
    · dsimp; field_simp; ring
  have mono : MonotoneOn F (Set.Icc 0 p) := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => (der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have m : t ∈ Set.Icc 0 p := interior_subset ht; rw [(der t m).deriv]; apply sub_nonneg.mpr
      rw [← one_div]; apply one_div_le_one_div_of_le (h t m).1; nlinarith [sq_nonneg t])
  have low := mono (Set.left_mem_Icc.mpr hp.le) (Set.right_mem_Icc.mpr hp.le) hp.le
  have high := log_le_sub_one_of_pos (inv_pos.mpr (h p (Set.right_mem_Icc.mpr hp.le)).1)
  rw [log_inv] at high; refine ⟨by simpa [F,sub_nonneg] using low,high.trans_eq ?_⟩
  field_simp; ring

/-- **The largest count $s$ with $(1-p)^s\ge1/2$ for $p=2^{-w}$, and its finite errors.**
Let $w\ge1$, $p=2^{-w}$ and $s=\lfloor\log(2)/(-\log(1-p))\rfloor$, with the natural
logarithm. For every natural number $a$, $(1-p)^a\ge1/2$ holds exactly when $a\le s$, so
$s$ is the largest such count. Moreover $\log(2)/p-s$ is at least $\log(2)/2$ and less than
$1+\log(2)$, and $(1-p)^s-1/2<p/(2(1-p))$. By Fact 4.10 of the source, $(1-p)^a$ is the
probability that the width-$w$ tribes function with $a$ blocks is false.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Fact 4.10, §4.2 (not read; unverified), gives the probability that the tribes
function is true. Definition 4.11, p. 96, chooses the largest tribe count giving acceptance at
most one half. Proposition 4.12, p. 97, states asymptotic size and imbalance estimates. The
exact floor formula and the finite deficit and imbalance inequalities are proved here. -/
theorem balanced_tribes_calibration (w : ℕ) (hw : 0 < w) :
    let p := 1/(2:ℝ)^w
    let s := ⌊log 2 / (-log (1-p))⌋₊
    (∀ a : ℕ, 1/2 ≤ (1-p)^a ↔ a≤s) ∧
      log 2/2 ≤ log 2/p-s ∧ log 2/p-s < 1+log 2 ∧ (1-p)^s-1/2 < p/(2*(1-p)) := by
  intro p s
  have pp : 0<p := by dsimp [p]; positivity
  have pl : p<1 := by
    dsimp [p]; apply (div_lt_one (by positivity)).mpr; exact one_lt_pow₀ (by norm_num) hw.ne'
  have qp : 0<1-p := by linarith
  let L := -log (1-p); have lp : 0<L := neg_pos.mpr (log_neg qp (by linarith))
  have wp := log_pos (by norm_num : (1:ℝ)<2)
  have nn := (div_pos wp lp).le
  have test a : 1/2 ≤ (1-p)^a ↔ a≤s := by
    change 1/2 ≤ (1-p)^a ↔ a≤⌊log 2/L⌋₊
    rw [← Real.log_le_log_iff (by norm_num) (pow_pos qp _),Real.log_div (by norm_num) (by norm_num),
      Real.log_one,Real.log_pow,Nat.le_floor_iff nn,le_div_iff₀ lp]; dsimp only [L]
    constructor <;> intro H <;> nlinarith only [H]
  have l : (s:ℝ) ≤ log 2/L := Nat.floor_le nn
  have u : log 2/L < (s:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨d1,d2⟩ := negLog pp pl
  have ph : 0 < 1-p/2 := by linarith
  have low : log 2/L ≤ log 2/p-log 2/2 := by
    rw [div_le_iff₀ lp]; have diff : log 2/p-log 2/2=log 2*(1-p/2)/p := by field_simp
    rw [diff]
    apply (le_trans _ (mul_le_mul_of_nonneg_left d1 (div_nonneg (mul_nonneg wp.le ph.le) pp.le)))
    exact le_of_eq (by field_simp [show (2:ℝ)-p≠0 by linarith])
  have high : log 2/p-log 2 ≤ log 2/L := by
    rw [le_div_iff₀ lp]; have diff : log 2/p-log 2=log 2*(1-p)/p := by field_simp
    rw [diff]; apply (mul_le_mul_of_nonneg_left d2 (by positivity)).trans
    exact le_of_eq (by field_simp [show (2:ℝ)-p≠0 by linarith])
  have fail : (1-p)^(s+1)<1/2 := lt_of_not_ge fun h => Nat.not_succ_le_self _ ((test _).mp h)
  rw [pow_succ] at fail
  refine ⟨test,by linarith,by linarith,?_⟩
  apply (lt_div_iff₀ (by positivity)).mpr; nlinarith

end MathlibExt.Complexity
