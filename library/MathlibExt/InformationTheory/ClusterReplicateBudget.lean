/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **Cluster replication under a setup cost.** Assume $b,w,h,c>0$. Within a cluster, observations
have variance $b+w$ and distinct pairs have covariance $b$. Reading $m$ observations from a
cluster costs $h+cm$. For independent equal-size clusters, the variance of the grand mean times
the actual spend, an exact number of cluster costs, is $F(m)=(h+cm)(b+w/m)$. Minimize $F$ over all
$x>0$ or over all positive integers, ignoring whether a budget is divisible by the cluster cost.
The optimal continuous cluster size is $\sqrt{hw/(cb)}$. For integer sizes, $m$ is optimal exactly
when $m(m-1)\le hw/(cb)\le m(m+1)$, with the lower endpoint irrelevant for $m=1$. The cost of any
departure from the continuous optimum is given explicitly.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (variance in a linear observation model).
Proved here: the cluster mean variance, setup-cost optimum and exact integer ties.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cluster_replicate_budget (b w h c : ℝ) (hb : 0 < b) (hw : 0 < w)
    (hh : 0 < h) (hc : 0 < c) :
    let F := fun x : ℝ => (h+c*x)*(b+w/x)
    let R := h*w/(c*b)
    let u := sqrt R
    (∀ n : ℕ,let N := n+1; (∑ i : Fin N,∑ j : Fin N,if i=j then b+w else b)/(N:ℝ)^2=
      b+w/N) ∧ (∀ x>0,F x-F u=c*b*(x-u)^2/x) ∧
      ∀ k : ℕ,let m := (k:ℝ)+1
        (∀ j : ℕ,F m≤F (j+1:ℕ)) ↔ m*(m-1)≤R ∧ R≤m*(m+1) := by
  classical
  intro F R u
  have cp := mul_pos hc hb; have rp : 0<R := div_pos (mul_pos hh hw) cp
  have up : 0<u := sqrt_pos.mpr rp
  have eq : c*b*u^2=h*w := by rw [show u^2=R from sq_sqrt rp.le]; dsimp [R]; field_simp
  have e : c*b*R=h*w := by dsimp [R]; field_simp
  have dif (x y : ℝ) (xp : 0<x) (yp : 0<y) :
      F y-F x=c*b*(y-x)*(x*y-R)/(x*y) := by
    dsimp only [F]; field_simp [xp.ne',yp.ne']; linear_combination (y-x)*e
  refine ⟨?_,?_,?_⟩
  · intro n N; have pt (i j : Fin N) : (if i=j then b+w else b)=b+(if j=i then w else 0) := by
      split_ifs <;> simp_all
    have nz : (N:ℝ) ≠ 0 := by dsimp [N]; positivity
    simp_rw [pt,sum_add_distrib]; simp; field_simp [nz]
  · intro x xp; dsimp only [F]; field_simp [xp.ne',up.ne']; linear_combination (x-u)*eq
  · intro k m; have mp : 0<m := by dsimp [m]; positivity
    constructor
    · intro best; constructor
      · cases k with
        | zero => simpa [m] using rp.le
        | succ k =>
          have kp : 0<((k:ℝ)+1) := by positivity
          have z := best k; push_cast at z
          have id := dif (k+1) m kp mp
          have non : c*b*(m-(k+1))*((k+1)*m-R)≤0 := by
            have d := sub_nonpos.mpr z; rw [id] at d
            have aux := (div_le_iff₀ (mul_pos kp mp)).mp d; simpa using aux
          have one : m-(k+1)=1 := by dsimp [m]; push_cast; ring
          rw [one,mul_one] at non
          have res := nonpos_of_mul_nonpos_right non cp
          dsimp [m] at res ⊢; push_cast at res ⊢; linarith only [res]
      · have z := best (k+1); have yp : 0<m+1 := by positivity
        have eqn : (((k+1)+1:ℕ):ℝ)=m+1 := by dsimp [m]; push_cast; ring
        rw [eqn] at z; have id := dif m (m+1) mp yp
        have non := sub_nonneg.mpr z; rw [id] at non
        have e := (le_div_iff₀ (mul_pos mp yp)).mp non
        rw [zero_mul] at e
        rw [add_sub_cancel_left,mul_one] at e
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right e cp)
    · rintro ⟨lo,hi⟩ j; let y := (j:ℝ)+1; have yp : 0<y := by dsimp [y]; positivity
      change F m≤F ((j+1:ℕ):ℝ); push_cast; change F m≤F y; rw [←sub_nonneg,dif m y mp yp]
      apply div_nonneg _ (mul_pos mp yp).le; rw [mul_assoc]; apply mul_nonneg cp.le
      rcases lt_trichotomy j k with lt|same|gt
      · have step : y≤m-1 := by
          have z : (j:ℝ)+1≤k := by exact_mod_cast (by omega : j+1≤k)
          dsimp only [y,m]; linarith only [z]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by nlinarith only [lo,mul_le_mul_of_nonneg_left step mp.le])
      · subst j; dsimp [y,m]; simp
      · have step : m+1≤y := by dsimp [y,m]; exact_mod_cast (by omega : k+1+1≤j+1)
        exact mul_nonneg (by linarith) (by nlinarith only [hi,mul_le_mul_of_nonneg_left step mp.le])

end InformationTheory
