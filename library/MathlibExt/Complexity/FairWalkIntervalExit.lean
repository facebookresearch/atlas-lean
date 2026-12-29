/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AdditiveDrift
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Filter Matrix
open scoped ENNReal Topology

/-- **The mean exit time of a fair integer walk is the product of its distances to the barriers.**
Start at $j$ in $\{0,\dots,N\}$ and stop at $0$ or $N$. In the interior the two adjacent
states have probability one half each. The expected hitting time, defined by summing all
survival probabilities, is $j(N-j)$, including starts on a barrier. Translation sends
barriers $-d_1,d_2$ and start zero to $N=d_1+d_2$, $j=d_1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.22, p. 374, for the walk from the origin with barriers
−d₁ and d₂, d₁, d₂ ∈ ℕ, which is this statement for d₁ = j, d₂ = N − j after translation.
Derived here: the encoding on {0,…,N} (the expected hitting time as a sum of survival
probabilities) and the tail-sum proof. -/
theorem fair_walk_interval_exit (N : ℕ) :
    let X := Fin (N + 1)
    let left := fun j : X => (⟨j.val - 1, by omega⟩ : X)
    let right := fun j : X => (⟨min N (j.val + 1), by omega⟩ : X)
    let P : Matrix X X ℝ := fun j y =>
      (if y = left j then 1/2 else 0) + (if y = right j then 1/2 else 0)
    let A : Set X := {j | j.val = 0 ∨ j.val = N}
    ∀ j : X, expectedHittingTime P A j = ENNReal.ofReal ((j.val : ℝ) * (N - (j.val : ℝ))) := by
  intro X left right P A j
  let g (x : X) := (x.val:ℝ)*(N-(x.val:ℝ))
  have xmax (x : X) : (x.val:ℝ)≤N := by exact_mod_cast Nat.le_of_lt_succ x.isLt
  have g0 x : 0≤g x := mul_nonneg (by positivity) (sub_nonneg.mpr (xmax x))
  have nn x y : 0≤P x y := by dsimp [P]; split_ifs <;> norm_num
  have mean (x : X) (h : x∉A) : (∑ y,P x y*g y)=g x-1 := by
    have h0 : x.val≠0 := fun z => h (Or.inl z); have hN : x.val≠N := fun z => h (Or.inr z)
    have a : ((left x).val:ℝ)=x.val-1 := by dsimp [left]; rw [Nat.cast_sub (by omega),Nat.cast_one]
    have b : ((right x).val:ℝ)=x.val+1 := by
      dsimp [right]; rw [min_eq_right (by have := x.isLt; omega)]; push_cast; rfl
    simp only [P,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    dsimp only [g]; rw [a,b]; ring
  let S := hittingSurvival P A
  let F (t : ℕ) (x : X) := ∑ u ∈ range t,S u x
  have bound n x : F n x ≤ g x := by
    have k := sum_range_hittingSurvival_le_of_drift (P := P) (A := A) nn g0 zero_lt_one
      (fun x hx => (mean x hx).le) n x
    simpa only [div_one] using k
  have sm x : Summable (fun t => S t x) := summable_of_sum_range_le
    (fun t => hittingSurvival_nonneg nn t x) (fun n => bound n x)
  have dif (n : ℕ) (x : X) : g x-F n x≤(N:ℝ)^2*S n x := by
    induction n generalizing x with
    | zero =>
      by_cases hx : x∈A
      · have gz : g x=0 := by rcases hx with h|h <;> simp [g,h]
        simp [F,S,gz,hittingSurvival_of_mem hx]
      · rw [show S 0 x=1 from hittingSurvival_zero_of_notMem hx]
        simp only [F,range_zero,sum_empty,sub_zero,mul_one]
        dsimp only [g]; have := xmax x
        nlinarith only [sq_nonneg ((N:ℝ)-x.val),
          mul_nonneg (sub_nonneg.mpr this) (show 0≤(x.val:ℝ) by positivity),sq_nonneg (x.val:ℝ)]
    | succ n ih =>
      by_cases hx : x∈A
      · have gz : g x=0 := by rcases hx with hx|hx <;> simp [g,hx]
        simp [gz,F,S,hittingSurvival_of_mem hx]
      · have step :=  sum_range_succ_hittingSurvival (P := P) (A := A) hx n
        change g x-(∑ t ∈ range (n+1), hittingSurvival P A t x) ≤ _
        rw [step,show S (n+1) x=_ from hittingSurvival_succ_of_notMem hx n,
          show g x=(∑ y,P x y*g y)+1 by linarith [mean x hx]]
        have s := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (ih y) (nn x y)
        simp only [mul_sub,sum_sub_distrib] at s
        simp_rw [mul_left_comm (P x _) ((N:ℝ)^2), ← mul_sum] at s
        dsimp only [F,S] at s ⊢; linarith only [s]
  have fLim := (sm j).hasSum.tendsto_sum_nat
  have zLim := (sm j).tendsto_atTop_zero.const_mul ((N:ℝ)^2)
  have eq : (∑' t,S t j)=g j := by
    apply le_antisymm (le_of_tendsto fLim (Eventually.of_forall fun n => bound n j))
    have h := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub fLim) zLim (fun n => dif n j)
    linarith
  rw [expectedHittingTime,
    ← ENNReal.ofReal_tsum_of_nonneg (fun t => hittingSurvival_nonneg nn t j) (sm j)]
  exact congrArg ENNReal.ofReal eq

end MathlibExt.Complexity
