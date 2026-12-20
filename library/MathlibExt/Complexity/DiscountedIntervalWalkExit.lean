/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Filter
open scoped Topology

/-- **Discounted fair-walk exit values on an interval have a geometric error bound.**
Take $0<u<1$, $s=2u/(1+u^2)$, and barriers $0,N$. Assign payoff one at each barrier and
zero initially in the interior. Each update replaces an interior payoff by $s$ times the
mean at its two neighbors. After $k$ updates, at any $0\le j\le N$ the error from
$(u^j+u^{N-j})/(1+u^N)$ is at most $s^k$. In particular the iterates converge to that value.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.22, p. 374, asks for the mean exit time of a fair walk
started at zero between two integer barriers. The discounted boundary-value iteration on a
translated interval, its closed limit and geometric finite-horizon error are proved here, not a
new derivation of the mean. -/
theorem discounted_interval_walk_exit (N : ℕ) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let s := 2*u/(1+u^2)
    let V := fun j : ℕ => (u^j+u^(N-j))/(1+u^N)
    let F := fun k : ℕ => Nat.rec (motive := fun _ => ℕ → ℝ)
      (fun j : ℕ => if j=0 ∨ j=N then (1:ℝ) else 0)
      (fun _ g j => if j=0 ∨ j=N then 1 else s*(g (j-1)+g (j+1))/2) k
    (∀ k j : ℕ, j ≤ N → |F k j-V j| ≤ s^k) ∧
      ∀ j : ℕ, j ≤ N → Tendsto (fun k => F k j) atTop (𝓝 (V j)) := by
  intro s V F
  have up := hu.1; have ul := hu.2
  have sp : 0 < s := div_pos (by positivity) (by positivity)
  have sl : s < 1 := (div_lt_one (by positivity)).mpr
    (by nlinarith [sq_pos_of_pos (sub_pos.mpr ul)])
  have ends (j : ℕ) (h : j=0 ∨ j=N) : V j=1 := by
    rcases h with e|e <;> rw [e] <;> simp [V,add_comm,show u^N+1 ≠ 0 by positivity]
  have val j (hj : j ≤ N) : V j ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have eq : u^N=u^j*u^(N-j) := by rw [←pow_add,Nat.add_sub_of_le hj]
    rw [eq]; have h1 : 0 ≤ 1-u^j := sub_nonneg.mpr (pow_le_one₀ up.le ul.le)
    have h2 : 0 ≤ 1-u^(N-j) := sub_nonneg.mpr (pow_le_one₀ up.le ul.le)
    nlinarith only [mul_nonneg h1 h2]
  have stepEq j (hj : j < N) (hj0 : 0 < j) : V j=s*(V (j-1)+V (j+1))/2 := by
    have left : u^j=u^(j-1)*u := by rw [←pow_succ]; congr 1; omega
    have right : u^(N-j)=u^(N-(j+1))*u := by rw [←pow_succ]; congr 1; omega
    have other : u^(N-(j-1))=u^(N-(j+1))*u^2 := by rw [←pow_add]; congr 1; omega
    dsimp [V,s]; rw [pow_succ u j,left,right,other]; field_simp; ring
  have err k j (hj : j ≤ N) : |F k j-V j| ≤ s^k := by
    induction k generalizing j with
    | zero =>
      dsimp only [F,Nat.rec_zero]; split_ifs with h
      · simp [ends j h]
      · have zero : 0 ≤ V j := by dsimp [V]; positivity
        simp [abs_of_nonneg zero,val j hj]
    | succ k ih =>
      change |(if j=0 ∨ j=N then 1 else s*(F k (j-1)+F k (j+1))/2)-V j| ≤ s^(k+1)
      split_ifs with h
      · rw [ends j h,sub_self,abs_zero]; positivity
      · have lo : 0 < j := by omega
        have hi : j < N := by omega
        rw [stepEq j hi lo,show s*(F k (j-1)+F k (j+1))/2-s*(V (j-1)+V (j+1))/2 =
          s/2*((F k (j-1)-V (j-1))+(F k (j+1)-V (j+1))) by ring,abs_mul,
          abs_of_pos (by positivity : 0 < s/2)]
        have h1 := ih (j-1) (by omega); have h2 := ih (j+1) (by omega)
        have h3 := abs_add_le (F k (j-1)-V (j-1)) (F k (j+1)-V (j+1))
        rw [pow_succ]; nlinarith only [mul_nonneg sp.le (by linarith only [h1,h2,h3] :
          0 ≤ 2*s^k-|(F k (j-1)-V (j-1))+(F k (j+1)-V (j+1))|)]
  refine ⟨err,fun j hj => ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one sp.le sl)
  simpa only [Real.dist_eq] using err k j hj

end MathlibExt.Probability
