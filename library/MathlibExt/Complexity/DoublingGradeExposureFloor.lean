/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Filter Topology Set

/-- **A sharp floor for the doubling increments and a forced tail.** For a real sequence
$F_j$, put $X_j=F_j^{2^j}$ and $P_j=F_{j+1}^{2^{j+1}}-F_j^{2^{j+1}}$. Over all sequences that
are strictly increasing in $(0,1)$ and tend to one, the greatest $r$ with $r≤P_j$ for every
$j$ is one quarter, and some such sequence attains it. If every $F_j$ lies in $(0,1]$ and
$P_j≥1/4$ for every $j$, then $X_j$ increases weakly, stays at most one half and tends to one
half, and $-2^j\log F_j$ tends to $\log 2$. If $F_0,\dots,F_n$ lie in $[0,1]$ and
$P_j≥1/4+d$ for every $j<n$, then $nd≤1$.

Source: the doubling-increment problem is stated here, and the sharp floor and the forced
logarithmic tail are proved here. -/
theorem doubling_grade_exposure_floor :
    let X := fun (F : ℕ → ℝ) (j : ℕ) => F j^(2^j:ℕ)
    let P := fun (F : ℕ → ℝ) (j : ℕ) => X F (j+1)-F j^(2^(j+1):ℕ)
    let law := fun F : ℕ → ℝ => (∀ j,F j∈Ioo (0:ℝ) 1) ∧ StrictMono F ∧ Tendsto F atTop (𝓝 1)
    IsGreatest {r : ℝ | ∃ F,law F ∧ ∀ j,r≤P F j} (1/4) ∧
      (∀ F : ℕ → ℝ,(∀ j,F j∈Ioc (0:ℝ) 1) → (∀ j,1/4≤P F j) →
        Monotone (X F) ∧ (∀ j,X F j≤1/2) ∧ Tendsto (X F) atTop (𝓝 (1/2)) ∧
          Tendsto (fun j : ℕ => -(2:ℝ)^j*log (F j)) atTop (𝓝 (log 2))) ∧
      ∀ (F : ℕ → ℝ) (n : ℕ) (d : ℝ),(∀ j≤n,F j∈Icc (0:ℝ) 1) →
        (∀ j<n,1/4+d≤P F j) → (n:ℝ)*d≤1 := by
  intro X P law
  have expr F j : P F j=X F (j+1)-(X F j)^2 := by
    dsimp only [P,X]; simp only [pow_succ (2:ℕ) j,pow_mul]
  have finite (F : ℕ → ℝ) (n : ℕ) (d : ℝ) (ok : ∀ j≤n,F j∈Icc (0:ℝ) 1)
      (guar : ∀ j<n,1/4+d≤P F j) : (n:ℝ)*d≤1 := by
    have grow j (hj : j≤n) : (j:ℝ)*d≤X F j := by
      induction j with
      | zero => simpa [X] using (ok 0 (by omega)).1
      | succ j ih =>
        have h := guar j (by omega); rw [expr] at h; push_cast
        nlinarith only [ih (by omega),h,sq_nonneg (X F j-1/2)]
    exact (grow n le_rfl).trans (pow_le_one₀ (ok n le_rfl).1 (ok n le_rfl).2)
  refine ⟨⟨?_,?_⟩,?_,finite⟩
  · let F := fun j : ℕ => exp (-(log 2)*(1/2:ℝ)^j)
    have lg := log_pos (show (1:ℝ)<2 by norm_num)
    have eq j : X F j=1/2 := by
      dsimp only [X,F]; rw [←exp_nat_mul]; push_cast
      have z : (2:ℝ)^j*(1/2:ℝ)^j=1 := by rw [←mul_pow]; norm_num
      rw [show (2:ℝ)^j*(-log 2*(1/2:ℝ)^j)= -log 2 by linear_combination -log 2*z]
      rw [exp_neg,exp_log (by norm_num)]; norm_num
    refine ⟨F,⟨?_,?_,?_⟩,?_⟩
    · intro j; exact ⟨exp_pos _,exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (by linarith) (by positivity))⟩
    · intro i j ij; apply exp_lt_exp.mpr; apply mul_lt_mul_of_neg_left _ (neg_neg_of_pos lg)
      exact pow_right_strictAnti₀ (by norm_num) (by norm_num) ij
    · apply tendsto_exp_nhds_zero_nhds_one.comp
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).const_mul (-log 2)
    · intro j; rw [expr,eq,eq]; norm_num
  · rintro r ⟨F,ok,guar⟩; by_contra! above
    obtain ⟨N,hN⟩ := exists_nat_gt (1/(r-1/4))
    have h := finite F N (r-1/4) (fun j _ => ⟨(ok.1 j).1.le,(ok.1 j).2.le⟩)
      (fun j _ => by linarith only [guar j])
    exact ((div_lt_iff₀ (by linarith : 0<r-1/4)).mp hN).not_ge h
  · intro F box guar
    have g j : 1/4+(X F j)^2≤X F (j+1) := by have h := guar j; rw [expr] at h; linarith
    have mon : Monotone (X F) := monotone_nat_of_le_succ
      (fun j => by nlinarith only [g j,sq_nonneg (X F j-1/2)])
    have bound : BddAbove (range (X F)) := ⟨1,by
      rintro _ ⟨j,rfl⟩; exact pow_le_one₀ (box j).1.le (box j).2⟩
    let L := ⨆ j,X F j; have conv : Tendsto (X F) atTop (𝓝 L) := tendsto_atTop_ciSup mon bound
    have left := tendsto_const_nhds (x:=(1/4:ℝ)) (f:=atTop (α:=ℕ))
    have le : 1/4+L^2≤L := le_of_tendsto_of_tendsto' (left.add (conv.pow 2))
      (conv.comp (tendsto_add_atTop_nat 1)) g
    have eq : L=1/2 := by nlinarith only [le,sq_nonneg (L-1/2)]
    rw [eq] at conv; refine ⟨mon,mon.ge_of_tendsto conv,conv,?_⟩
    have h := ((continuousAt_log (by norm_num : (1/2:ℝ)≠0)).tendsto.comp conv).neg
    have id j : -log (X F j)= -(2:ℝ)^j*log (F j) := by dsimp only [X]; rw [log_pow]; push_cast; ring
    have v : -log (1/2:ℝ)=log 2 := by rw [one_div,log_inv,neg_neg]
    simpa only [Function.comp_def,id,v] using h

end MathlibExt.Probability
